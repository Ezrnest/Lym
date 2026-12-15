package lymc.core

import java.lang.ref.Reference
import java.lang.ref.ReferenceQueue
import java.lang.ref.WeakReference
import java.math.BigInteger
import java.util.IdentityHashMap
import kotlinx.collections.immutable.PersistentSet
import kotlinx.collections.immutable.persistentMapOf
import kotlinx.collections.immutable.persistentSetOf
import lymc.intrinsic.BuiltinIntrinsic
import lymc.intrinsic.FixedWidthInteger
import lymc.intrinsic.IntrinsicOperation

private object LymKernelSuccessBrand

private data class CoreRecordEtaTarget(
    val record: LRecordClass,
    val levels: List<CoreLevel>,
    val parameters: List<LymTerm>,
    val fieldCount: Int,
)

enum class LymKernelCheckKind {
    TERM,
    DECLARATION,
    INDUCTIVE,
    MODULE,
    IMPORT,
}

/**
 * Trusted evidence that the kernel accepted one core typing judgment.
 */
sealed class CheckSuccess protected constructor(
    val kind: LymKernelCheckKind,
    val environment: LymEnvironment,
    val inferredType: LymTerm? = null,
    trustedAxioms: List<String> = emptyList(),
    @Suppress("unused") private val brand: LymKernelSuccessBrand,
) {
    val trustedAxioms: List<String> = java.util.List.copyOf(trustedAxioms)
}

private class KernelCheckSuccess(
    kind: LymKernelCheckKind,
    environment: LymEnvironment,
    inferredType: LymTerm? = null,
    trustedAxioms: List<String> = emptyList(),
) : CheckSuccess(kind, environment, inferredType, trustedAxioms, LymKernelSuccessBrand)

data class LymCoreModule(
    val items: List<LymCoreItem>,
)

sealed interface LymCoreItem {
    data class Declaration(val declaration: UncheckedDeclaration) : LymCoreItem
    data class Inductive(val inductive: UncheckedInductive) : LymCoreItem
    data class InductiveBlock(val block: UncheckedInductiveBlock) : LymCoreItem
}

class LymKernel private constructor(
    initialEnvironment: LymEnvironment,
) {
    var environment: LymEnvironment = initialEnvironment
        private set

    // Query results contain terms, never their local context. A binder context
    // manufactured during checking can be collected once that query lets it go.
    private val contextCaches = mutableMapOf<ContextLookupKey, ContextQueries>()
    private val reclaimedContexts = ReferenceQueue<CoreContext>()
    private val contextProbe = ContextLookup()
    private var recentQueries: ContextQueries? = null
    private class CompletedHead(val term: LymTerm, val scope: Any?)
    private val completedHeads = RecentTerms<CompletedHead>(4096)
    private val reducedApplications = ReducedApplicationCache()
    private var conversionScope = Any()
    private var headConsultedVisibility = false
    private val completedNormalForms = RecentTerms<LymTerm>(4096)
    private val completedNormalizationRoots = RecentTerms<LymTerm>(64)
    private val completedClosedApplicationTypes = RecentTerms<LymTerm>(512)
    private class ShiftedBinding(val distance: Int, val type: LymTerm)
    private val shiftedBindingTypes = RecentTerms<ShiftedBinding>(256)
    private val checkedStructuralConstants = RecentTerms<Unit>(4096)
    private val instantiatedTypes = UniverseInstantiationCache()
    private val instantiatedValues = UniverseInstantiationCache()
    private var spareConstantScan: ConstantScan? = null
    private var aligningApplications = false
    private var provisionalDeclarations: Map<LName, LDeclaration> = emptyMap()
    private var speculativeTransforms: SpeculativeTransforms? = null
    private var sealedDefinitions = persistentSetOf<LName>()
    private var exportedEquations = persistentSetOf<LName>()
    private var theoremScopes = persistentMapOf<LName, PersistentSet<LName>>()
    private class UnfoldingTrace(var record: ((LName) -> Unit)?, val allDefinitions: Boolean, val parent: UnfoldingTrace?) {
        fun active(): UnfoldingTrace? {
            var trace: UnfoldingTrace? = this
            while (trace != null && trace.record == null) trace = trace.parent
            return trace
        }
    }
    private var unfoldingTrace: UnfoldingTrace? = null
    // Equations installed only in a compile-time implementation are not source reads.
    private var implementationEquations: Set<LName> = emptySet()

    private fun unfoldableDefinition(name: LName): LDeclaration? {
        if (name in sealedDefinitions) return null
        val declaration = lookupDeclaration(name) ?: return null
        if (declaration.value == null || declaration.transparency != CoreTransparency.TRANSPARENT) return null
        return declaration
    }

    /** Whether the source proof builder may inspect this checked definition in the active module. */
    internal fun visibleDefinition(name: LName): LDeclaration? = unfoldableDefinition(name)?.also { recordEquation(name) }

    /** Restrict conversion at a module boundary. The checked implementations retain their identities for execution. */
    fun finishModule(names: Collection<LName>, equations: Collection<LName>, theorems: Sequence<LName>) {
        for (name in theorems) theoremScopes = theoremScopes.put(name, sealedDefinitions)
        installPublishedScope(environment, names, equations)
    }

    /** Reopen this file's definitions on the installation fork used to check its next declarations. */
    fun resumeFileDefinitions(names: Collection<LName>) {
        val remaining = sealedDefinitions.removeAll(names)
        if (remaining !== sealedDefinitions) {
            sealedDefinitions = remaining
            clearConversionCaches()
        }
    }

    private fun installPublishedScope(
        published: LymEnvironment, names: Collection<LName>, equations: Collection<LName>,
        onlyAddsCheckedTheorems: Boolean = false,
    ) {
        val exported = exportedEquations.addAll(equations)
        val sealed = sealedDefinitions.addAll(names)
        if (published !== environment) {
            environment = published
            if (onlyAddsCheckedTheorems && sealed === sealedDefinitions && exported === exportedEquations &&
                canReuseCheckedTheoremQueries()) {
                resetAfterCheckedTheorem()
            } else clearKernelCaches()
        } else if (sealed !== sealedDefinitions || exported !== exportedEquations && unfoldingTrace?.active() != null) {
            clearConversionCaches()
        }
        exportedEquations = exported
        sealedDefinitions = sealed
    }

    /** Execution has the checked implementations. Logical clients use the restricted conversion scope. */
    fun implementationKernel(): LymKernel = copy().also {
        it.sealedDefinitions = persistentSetOf()
        it.unfoldingTrace = null
    }

    /** Observe conversion reads in the current source scope, optionally including file-local equations. */
    fun <T> observeSourceEquations(record: ((LName) -> Unit)?, includeLocal: Boolean, action: () -> T): T =
        observeUnfoldings(record, allDefinitions = includeLocal, action = action)

    /** Inspect visibility without recording an unfolding or making any definition available. */
    fun hasVisibleEquation(name: LName): Boolean = unfoldableDefinition(name) != null

    /** The currently visible equation of a published declaration, in the logical checking scope. */
    fun exportedEquation(name: LName): LymTerm? =
        if (name in exportedEquations && name !in sealedDefinitions) environment.lookup(name)?.value else null

    fun selectedInterfaceEquations(ownedNames: Set<LName>): Set<LName> =
        ownedNames.filterTo(linkedSetOf()) { exportedEquation(it) != null }

    internal fun <T> observeUnfoldings(record: ((LName) -> Unit)?, allDefinitions: Boolean = false, action: () -> T): T {
        if (record == null) return action()
        clearConversionCaches()
        val previous = unfoldingTrace?.active()
        val trace = UnfoldingTrace(record, allDefinitions, previous)
        unfoldingTrace = trace
        return try {
            action()
        } finally {
            // Transactions fork the kernel, so all forks share this observation lifetime.
            trace.record = null
            unfoldingTrace = previous
        }
    }

    private fun recordEquation(name: LName) {
        var trace = unfoldingTrace?.active()
        if (trace != null && name in implementationEquations) return
        while (trace != null) {
            if (trace.allDefinitions || name in exportedEquations) trace.record?.invoke(name)
            trace = trace.parent?.active()
        }
    }

    private class SpeculativeTransforms(
        val parent: SpeculativeTransforms?, val limit: Int, val steps: CoreTransformBudget?,
    ) {
        var open = true
        fun active(): SpeculativeTransforms? = if (open) this else parent?.active()

        fun visitStep() = chargeSteps(1)

        fun chargeSteps(work: Int) {
            requireSteps(work)
            spendSteps(work)
        }

        private fun requireSteps(work: Int) {
            parent?.active()?.requireSteps(work)
            steps?.requireAvailable(work)
        }

        private fun spendSteps(work: Int) {
            parent?.active()?.spendSteps(work)
            steps?.spend(work)
        }

        fun transformBudget(): CoreTransformBudget = CoreTransformBudget(limit, parent?.active()?.transformBudget(), steps)
    }

    /** Limit any one substitution in an optional check, including in its verifier's kernel copies. */
    internal fun <T> withSpeculativeTransformLimit(limit: Int, check: () -> T): T =
        withSpeculativeLimits(limit, null, check)

    /** Also limit reduction and conversion steps during an optional attempt. */
    internal fun <T> withSpeculativeNormalizationLimit(limit: Int, steps: Int, check: () -> T): T {
        require(steps > 0)
        return withSpeculativeNormalizationBudget(limit, CoreTransformBudget(steps), check)
    }

    internal fun <T> withSpeculativeNormalizationBudget(limit: Int, steps: CoreTransformBudget, check: () -> T): T =
        withSpeculativeLimits(limit, steps, check)

    private fun <T> withSpeculativeLimits(limit: Int, steps: CoreTransformBudget?, check: () -> T): T {
        require(limit > 0)
        val prior = speculativeTransforms?.active()
        val attempt = SpeculativeTransforms(prior, limit, steps)
        speculativeTransforms = attempt
        return try {
            check()
        } finally {
            attempt.open = false
            speculativeTransforms = prior
        }
    }

    internal fun chargeSpeculativeNormalization(work: Int) = checkNotNull(speculativeTransforms?.active()).chargeSteps(work)

    private fun transformBudget(): CoreTransformBudget? = speculativeTransforms?.active()?.transformBudget()

    private fun instantiate(body: LymTerm, argument: LymTerm): LymTerm =
        lymc.core.instantiate(body, argument, transformBudget())

    fun copy(): LymKernel =
        LymKernel(environment).also {
            it.speculativeTransforms = speculativeTransforms?.active()
            it.sealedDefinitions = sealedDefinitions
            it.exportedEquations = exportedEquations
            it.theoremScopes = theoremScopes
            it.unfoldingTrace = unfoldingTrace?.active()
            it.implementationEquations = implementationEquations
        }

    fun typeQueries(): CoreTypeQueries = CoreTypeQueries(this)

    /** A well-formed family signature is available for queries before its constructors are checked. */
    fun constructorTypeQueries(name: LName, type: LymTerm, universes: List<Int>): CoreTypeQueries =
        constructorTypeQueries(UncheckedInductiveBlock(listOf(UncheckedInductive(name, type, emptyList(), universes))))

    fun constructorTypeQueries(families: UncheckedInductiveBlock): CoreTypeQueries {
        val signatures = families.familyDeclarations(LDeclarationOrigin.KERNEL_GENERATED)
        if (signatures.size != families.inductives.size) throw CoreKernelException("duplicate constructor family signature")
        for ((name, signature) in signatures) {
            if (environment.lookup(name) != null) throw CoreKernelException("declaration '$name' already exists")
            backcheckGeneratedDeclarationType(signature)
        }
        val queries = copy()
        queries.provisionalDeclarations = signatures
        return queries.typeQueries()
    }

    fun infer(context: CoreContext, term: LymTerm): LymTerm {
        validateContext(context)
        return inferCore(context, term)
    }

    fun checkTerm(context: CoreContext, term: LymTerm, expected: LymTerm): CheckSuccess =
        checkTermWithInference(context, expected) { inferCore(context, term) }

    /** Reuse the exact scope in which the caller reconstructed the lambda body. */
    internal fun checkLambda(
        context: CoreContext, term: LymTerm.Lam, expected: LymTerm, bodyContext: CoreContext,
    ): CheckSuccess {
        val binding = bodyContext.lookup(0)
        if (bodyContext.parent !== context || binding == null || binding.type !== term.domain ||
            binding.nameHint != term.nameHint?.takeIf { it.isNotEmpty() }) {
            throw CoreKernelException("lambda body scope must extend its context with its exact binder")
        }
        return checkTermWithInference(context, expected) {
            inferCached(context, term) { inferLam(context, term, bodyContext) }
        }
    }

    private inline fun checkTermWithInference(
        context: CoreContext, expected: LymTerm, inferType: () -> LymTerm,
    ): CheckSuccess {
        validateContext(context)
        validateExpectedType(context, expected, "check expected type")
        val actual = requireAssignableCore(context, inferType(), expected)
        return KernelCheckSuccess(
            kind = LymKernelCheckKind.TERM,
            environment = environment,
            inferredType = actual,
        )
    }

    fun isDefEq(context: CoreContext, expectedType: LymTerm, left: LymTerm, right: LymTerm): Boolean {
        validateContext(context)
        validateExpectedType(context, expectedType, "typed definitional equality expected type")
        checkCore(context, left, expectedType)
        checkCore(context, right, expectedType)
        return isDefEqTypedCore(context, expectedType, left, right)
    }

    fun isDefEq(context: CoreContext, left: LymTerm, right: LymTerm): Boolean {
        validateContext(context)
        val leftType = inferCore(context, left)
        val rightType = inferCore(context, right)
        if (!isTypeDefEqCore(context, leftType, rightType, checked = true)) return false
        return isDefEqTypedCore(context, leftType, left, right)
    }

    fun normalize(context: CoreContext, expectedType: LymTerm, term: LymTerm): LymTerm {
        validateContext(context)
        validateExpectedType(context, expectedType, "typed normalization expected type")
        checkCore(context, term, expectedType)
        return normalizeTypedCore(context, expectedType, term)
    }

    fun isTypeDefEq(context: CoreContext, leftType: LymTerm, rightType: LymTerm): Boolean {
        validateContext(context)
        validateExpectedType(context, leftType, "left type")
        validateExpectedType(context, rightType, "right type")
        return isTypeDefEqCore(context, leftType, rightType, checked = true)
    }

    fun normalizeType(context: CoreContext, typeTerm: LymTerm): LymTerm {
        validateContext(context)
        validateExpectedType(context, typeTerm, "type normalization input")
        return normalizeCore(typeTerm)
    }

    fun whnf(context: CoreContext, term: LymTerm): LymTerm {
        validateContext(context)
        return whnfCore(term)
    }

    /** Shape queries on terms obtained from checked declarations and their instantiations. */
    internal fun whnfChecked(term: LymTerm): LymTerm = whnfCore(term)

    fun checkDeclaration(declaration: UncheckedDeclaration): CheckSuccess {
        val checked = declaration.toCheckedDeclaration(LDeclarationOrigin.USER_CHECKED)
        validateDeclarationShape(checked)
        appendCheckedDeclaration(checked)
        return KernelCheckSuccess(LymKernelCheckKind.DECLARATION, environment)
    }

    fun checkTheorem(
        name: LName,
        proposition: LymTerm,
        proof: LymTerm,
        universeParameters: List<Int> = emptyList(),
    ): CheckSuccess {
        validateTheorem(name, proposition, proof, universeParameters)
        val declaration = checkedDeclaration(
            name, proposition, transparency = CoreTransparency.OPAQUE, universeParameters = universeParameters,
            origin = LDeclarationOrigin.USER_CHECKED, kind = LDeclarationKind.CHECKED_THEOREM,
            proofDependencies = termDependencies(proposition, proof),
        )
        appendCheckedDeclaration(declaration)
        return KernelCheckSuccess(LymKernelCheckKind.DECLARATION, environment)
    }

    private fun appendCheckedDeclaration(declaration: LDeclaration) {
        // A fresh, individually checked name cannot change any previous declaration, registered
        // reduction rule or inductive projection. Successful name scans and declaration-level
        // universe substitutions therefore still refer to exactly the same objects.
        environment = environment.appendDeclaration(declaration)
        if (provisionalDeclarations.isNotEmpty() || speculativeTransforms?.active() != null) {
            clearKernelCaches()
            return
        }
        if (declaration.isOpaqueCheckedTheorem && canReuseCheckedTheoremQueries()) {
            resetAfterCheckedTheorem()
            return
        }

        // Weakening preserves completed typing judgements in the empty context. Raw WHNF calls,
        // negative comparisons and local contexts have weaker input guarantees. Typing also has
        // to run again while observing equations, since a cached result carries no reads.
        val closed = if (unfoldingTrace?.active() == null) queriesFor(CoreContext.empty) else null
        clearConversionCaches()
        completedHeads.clear()
        if (closed != null) {
            closed.clearComparisons()
            contextCaches[closed.key] = closed
            recentQueries = closed
        }
    }

    fun replayTheorem(declaration: LDeclaration, proof: LymTerm) {
        if (environment.lookup(declaration.name) !== declaration ||
            declaration.kind != LDeclarationKind.CHECKED_THEOREM ||
            declaration.proofDependencies != termDependencies(declaration.type, proof)) {
            throw CoreKernelException("certificate does not match checked theorem '${declaration.name}'")
        }
        val previous = sealedDefinitions
        val publication = theoremScopes[declaration.name] ?: previous
        if (previous !== publication) {
            clearConversionCaches()
            sealedDefinitions = publication
        }
        try {
            validateTheorem(declaration.name, declaration.type, proof, declaration.universeParameters)
        } finally {
            sealedDefinitions = previous
            clearConversionCaches()
        }
    }

    private fun validateTheorem(name: LName, proposition: LymTerm, proof: LymTerm, universes: List<Int>) {
        requireDistinctUniverseParameters(universes, "theorem '$name'")
        validateUniverseParameterScope(proposition, universes, "theorem '$name' type")
        validateUniverseParameterScope(proof, universes, "theorem '$name' proof")
        if (whnfCore(inferCore(CoreContext.empty, proposition)) != prop()) {
            throw CoreKernelException("theorem '$name' must prove a proposition in Prop")
        }
        checkCore(CoreContext.empty, proof, proposition)
    }

    fun checkInductive(inductive: UncheckedInductive): CheckSuccess {
        checkInductiveBlock(UncheckedInductiveBlock(listOf(inductive)))
        return KernelCheckSuccess(LymKernelCheckKind.INDUCTIVE, environment)
    }

    /** Check the source signature of the Prelude quotient and return its generated bindings. */
    fun checkPreludeQuotient(signature: UncheckedDeclaration): List<LName> {
        if (signature.name != LName("lym.core.Quot")) {
            throw CoreKernelException("the Prelude quotient must be declared as 'lym.core.Quot'")
        }
        checkQuotient(signature)
        return checkNotNull(environment.quotientPrimitives).declarations.map { it.name }
    }

    internal fun checkQuotient(signature: UncheckedDeclaration): CheckSuccess {
        val quotient = CoreQuotientPrimitives.generate(signature)
        val installed = environment.appendQuotient(quotient)
        withProvisionalDeclarations(quotient.declarations.associateBy { it.name }) {
            for (declaration in quotient.declarations) backcheckGeneratedDeclarationType(declaration)
        }
        environment = installed
        clearKernelCaches()
        return KernelCheckSuccess(LymKernelCheckKind.DECLARATION, environment)
    }

    fun checkInductiveBlock(block: UncheckedInductiveBlock, checkpoint: () -> Unit = {}): CheckSuccess {
        validateInductiveBlockShape(block)
        val familyDeclarations = block.familyDeclarations(LDeclarationOrigin.KERNEL_GENERATED)
        withProvisionalDeclarations(familyDeclarations) {
            validateInductiveBlockTypes(block)
        }
        checkStrictPositivity(block)
        val constructorDeclarations = block.constructorDeclarations(LDeclarationOrigin.KERNEL_GENERATED)
        checkpoint()
        val motivePolicy = withProvisionalDeclarations(familyDeclarations) {
            recursorMotivePolicy(block)
        }
        val checkedRecursors = LymInductionRecursion.generatedRecursors(
            block,
            motivePolicy,
            LDeclarationOrigin.KERNEL_GENERATED,
        )
        val nestedRecursor = LymInductionRecursion.generatedNestedRecursor(
            block, motivePolicy, LDeclarationOrigin.KERNEL_GENERATED, environment::lookupInductive,
        )
        val projectionDeclarations = mutableMapOf<LName, LDeclaration>()
        val checkedInductives = block.toCheckedInductives(
            origin = LDeclarationOrigin.KERNEL_GENERATED,
            constructorDeclarations = constructorDeclarations,
            recursors = checkedRecursors,
            projectionDeclarations = projectionDeclarations,
            nestedRecursor = nestedRecursor,
        )
        if (nestedRecursor != null) {
            val name = nestedRecursor.recursorName
            if (name in constructorDeclarations || name in projectionDeclarations || environment.lookup(name) != null) {
                throw CoreKernelException("nested recursor '$name' conflicts with another declaration")
            }
        }
        backcheckGeneratedInductiveDeclarations(
            checkedInductives,
            constructorDeclarations,
            projectionDeclarations,
        )
        environment = environment.appendInductives(
            checkedInductives,
            constructorDeclarations,
            projectionDeclarations,
        )
        clearKernelCaches()
        return KernelCheckSuccess(LymKernelCheckKind.INDUCTIVE, environment)
    }

    fun checkModule(module: LymCoreModule): CheckSuccess {
        val workingKernel = copy()
        val trustedAxioms = mutableListOf<String>()
        for (item in java.util.List.copyOf(module.items)) {
            when (item) {
                is LymCoreItem.Declaration -> {
                    workingKernel.checkDeclaration(item.declaration)
                    if (item.declaration.effectiveKind == LDeclarationKind.TRUSTED_AXIOM) {
                        trustedAxioms += item.declaration.name.value
                    }
                }
                is LymCoreItem.Inductive -> workingKernel.checkInductive(item.inductive)
                is LymCoreItem.InductiveBlock -> workingKernel.checkInductiveBlock(item.block)
            }
        }
        environment = workingKernel.environment
        clearKernelCaches()
        return KernelCheckSuccess(
            kind = LymKernelCheckKind.MODULE,
            environment = environment,
            trustedAxioms = trustedAxioms,
        )
    }

    /** Install a public interface after its containing publication has been pinned by the consumer. */
    fun installPinnedCoreInterface(
        entries: List<CoreInterfaceEntry>, regenerate: ((LName, LymKernel) -> Set<LName>)? = null,
    ): Set<LName> {
        val staged = copy()
        val equations = mutableSetOf<LName>()
        for (entry in entries) when (entry) {
            is CoreInterfaceEntry.Signature -> staged.installImportedSignature(entry)
            is CoreInterfaceEntry.Inductives -> staged.checkInductiveBlock(entry.block)
            is CoreInterfaceEntry.Regenerate -> equations.addAll(regenerate?.invoke(entry.name, staged)
                ?: throw CoreKernelException("missing Core interface recipe '${entry.name}'"))
            is CoreInterfaceEntry.Definition -> {
                val declaration = entry.declaration
                if (!declaration.trusted) {
                    if (declaration.value == null || declaration.transparency != CoreTransparency.TRANSPARENT) {
                        throw CoreKernelException("invalid exposed equation '${declaration.name}'")
                    }
                    equations.add(declaration.name)
                }
                staged.checkDeclaration(declaration)
            }
        }
        val installed = staged.environment.declarationsByName.keys - environment.declarationsByName.keys
        installPublishedScope(staged.environment, emptyList(), equations)
        return installed
    }

    /** Validate executable support on a fork. The admitted logical interface stays opaque. */
    fun checkCoreImplementation(entries: List<CoreInterfaceEntry>, ownedNames: Set<LName>): CheckedCoreImplementation {
        val signatures = buildMap {
            for (entry in entries) {
                val declaration = (entry as? CoreInterfaceEntry.Definition)?.declaration ?: continue
                if (declaration.trusted) throw CoreKernelException("implementation declares axiom '${declaration.name}'")
                val signature = environment.lookup(declaration.name) ?: continue
                if (declaration.name !in ownedNames || signature.kind != LDeclarationKind.IMPORTED_DEFINITION ||
                    signature.universeParameters != declaration.universeParameters || !signature.type.sameStructure(declaration.type)) {
                    throw CoreKernelException("implementation of '${declaration.name}' differs from its logical interface")
                }
                put(declaration.name, signature)
            }
        }
        val staged = copy()
        staged.environment = checkNotNull(environment.withoutOpaqueDefinitions(signatures))
        staged.sealedDefinitions = signatures.keys.fold(staged.sealedDefinitions) { sealed, name -> sealed.remove(name) }
        val installed = staged.installPinnedCoreInterface(entries)
        val delta = CheckedEnvironmentDelta.capture(staged.environment, installed)
            ?: throw CoreKernelException("cannot retain the checked implementation dependencies")
        return CheckedCoreImplementation.Published(delta, signatures)
    }

    internal fun implementationQueries(implementation: CheckedCoreImplementation): CoreTypeQueries {
        val local = implementation.declarations.keys
        speculativeTransforms?.active()?.chargeSteps(local.size)
        val staged = copy()
        when (implementation) {
            is CheckedCoreImplementation.Published -> {
                val base = environment.withoutOpaqueDefinitions(implementation.signatures)
                staged.environment = base?.let { implementation.delta.installIn(it) }
                    ?: throw CoreKernelException("compile-time implementation does not match the selected declarations")
            }
            is CheckedCoreImplementation.Source -> {
                for ((name, checked) in implementation.declarations) {
                    if (environment.lookup(name) !== checked) {
                        throw CoreKernelException("source implementation does not match '$name' in this scope")
                    }
                }
            }
        }
        // The fork starts with empty conversion caches.
        staged.sealedDefinitions = local.fold(staged.sealedDefinitions) { sealed, name -> sealed.remove(name) }
        // Keep the caller's trace for public helpers and closed configuration arguments.
        // The entire private implementation is pinned separately by its consumer.
        if (staged.unfoldingTrace != null) {
            staged.implementationEquations = if (implementationEquations.isEmpty()) local else implementationEquations + local
        }
        return staged.typeQueries()
    }

    /** Admit a signature from a pinned publication, checking its type and explicit axiom dependencies. */
    fun installImportedSignature(signature: CoreInterfaceEntry.Signature) {
        val (name, type, universes, theorem, axioms) = signature
        requireDistinctUniverseParameters(universes, "imported declaration '$name'")
        validateUniverseParameterScope(type, universes, "imported declaration '$name' type")
        val sort = whnfCore(inferCore(CoreContext.empty, type))
        if (sort !is LymTerm.Sort || theorem && sort != prop()) {
            throw CoreKernelException("invalid imported ${if (theorem) "theorem proposition" else "declaration type"} '$name'")
        }
        if (axioms.any { environment.lookup(it)?.trusted != true }) {
            throw CoreKernelException("invalid axiom dependency of imported declaration '$name'")
        }
        appendCheckedDeclaration(checkedDeclaration(name, type, transparency = CoreTransparency.OPAQUE, universeParameters = universes,
            origin = LDeclarationOrigin.USER_CHECKED,
            kind = if (theorem) LDeclarationKind.IMPORTED_THEOREM else LDeclarationKind.IMPORTED_DEFINITION,
            proofDependencies = axioms))
    }

    internal fun installCheckedDelta(delta: CheckedEnvironmentDelta, prefix: Set<LName>? = null): Boolean {
        val next = delta.installIn(environment, prefix) ?: return false
        if (next !== environment) {
            environment = next
            clearKernelCaches()
        }
        return true
    }

    /** Enable compact literals after validating the exact installed inductive bundle. */
    fun registerNatPrimitives(family: LInductiveClass, zero: LConstructor, successor: LConstructor) {
        val registered = environment.registerNatPrimitives(family, zero, successor)
        if (registered !== environment) {
            environment = registered
            clearKernelCaches()
        }
    }

    /** Enable compact literals for the installed Prelude's signed integer family. */
    fun registerIntPrimitives() {
        val name = CorePrelude.INT
        val family = environment.lookupInductive(name)
            ?: throw CoreKernelException("integer-literal bootstrap has no checked '$name' family")
        fun constructor(spelling: String): LConstructor {
            val constructorName = name.child(spelling)
            return family.constructors.singleOrNull { it.name == constructorName }
                ?: throw CoreKernelException("integer-literal bootstrap has no checked '$constructorName' constructor")
        }
        registerIntPrimitives(family, constructor("NonNeg"), constructor("NegSucc"))
    }

    internal fun registerIntPrimitives(
        family: LInductiveClass, nonNegative: LConstructor, negativeSuccessor: LConstructor,
    ) {
        if (environment.intPrimitives != null) throw CoreKernelException("integers are already registered")
        environment = CoreIntPrimitives.checkedEnvironment(this, family, nonNegative, negativeSuccessor)
        clearKernelCaches()
    }

    internal fun registerTextPrimitives(roles: CoreTextLayoutRoles): Boolean {
        val registered = environment.registerTextPrimitives(roles) ?: return false
        if (registered !== environment) {
            environment = registered
            clearKernelCaches()
        }
        return true
    }

    /** Bind the fixed-width constructor after the authorized Prelude producer installs its checked range. */
    fun bindPreludeFixedWidthLiterals(kind: FixedWidthInteger, signedRange: LName) {
        val scalar = CoreScalarType.forFixedWidth(kind)
        if (scalar in environment.scalars.byType) return
        val layout = if (kind == FixedWidthInteger.UINT16) {
            val order = environment.nativeOperations.values.singleOrNull { it.operation.intrinsic == BuiltinIntrinsic.NAT_LE }
                ?: throw CoreKernelException("Prelude UInt16 literals require the registered natural ordering")
            CoreScalarPrimitives.bindPrelude(environment, scalar, naturalOrder = order.declaration.name)
        } else {
            CoreScalarPrimitives.bindPrelude(environment, scalar, signedRange = signedRange)
        } ?: throw CoreKernelException("invalid checked Prelude ${scalar.nameInCore} literal layout")
        environment = environment.installScalarPrimitives(listOf(layout))
            ?: throw CoreKernelException("conflicting checked Prelude ${scalar.nameInCore} literal layout")
        clearKernelCaches()
    }

    /** Bind the checked binary64 constructors, including canonical NaN and proof-backed raw bits. */
    fun bindPreludeFloat64Literals(nanPredicate: LName) {
        val scalar = CoreScalarType.FLOAT64
        if (scalar in environment.scalars.byType) return
        val order = environment.nativeOperations.values.singleOrNull { it.operation.intrinsic == BuiltinIntrinsic.NAT_LE }
            ?: throw CoreKernelException("Prelude Float64 literals require the registered natural ordering")
        val layout = CoreScalarPrimitives.bindPrelude(environment, scalar, naturalOrder = order.declaration.name,
            floatNaNPredicate = nanPredicate)
            ?: throw CoreKernelException("invalid checked Prelude ${scalar.nameInCore} literal layout")
        environment = environment.installScalarPrimitives(listOf(layout))
            ?: throw CoreKernelException("conflicting checked Prelude ${scalar.nameInCore} literal layout")
        clearKernelCaches()
    }

    /** Bind the compiler's checked String, Char and List constructor views. */
    fun bindPreludeTextLiterals() {
        val roles = CoreTextLayoutRoles(CorePrelude.name("String"), CorePrelude.name("Char"), CorePrelude.name("List"))
        if (!registerTextPrimitives(roles)) throw CoreKernelException("invalid checked Prelude UTF-16 literal layout")
    }

    /** Bind a checked declaration supplied by the compiler's authorized Prelude producer. */
    fun bindPreludeIntrinsic(intrinsic: IntrinsicOperation, declaration: LDeclaration) {
        val operation = CoreNativeOperation.forIntrinsic(intrinsic)
        val existing = environment.nativeOperations[declaration.name]
        if (existing != null && existing.operation == operation && existing.declaration === declaration) return
        val rule = CoreNativeRule.bindPrelude(environment, operation, declaration)
            ?: throw CoreKernelException("invalid Prelude rule '${operation.ruleId}' for '${declaration.name}'")
        requireNativeProofParameters(rule)
        environment = environment.installNativeOperations(mapOf(declaration.name to rule))
            ?: throw CoreKernelException("conflicting Prelude rule '${operation.ruleId}' for '${declaration.name}'")
        clearKernelCaches()
    }

    private fun requireNativeProofParameters(rule: CoreNativeRule) {
        if (rule.arity == rule.operandCount) return
        var context = CoreContext.empty
        for ((index, parameter) in rule.declaration.type.telescope().parameters.withIndex()) {
            if (index >= rule.operandCount && whnf(context, infer(context, parameter.type)) != prop()) {
                throw CoreKernelException("bundled Prelude rule '${rule.operation.ruleId}' erases a data parameter")
            }
            context = context.extend(parameter.nameHint, parameter.type)
        }
    }

    fun importFrom(source: LymKernel): CheckSuccess {
        if (source !== this) {
            val imported = environment.mergeImport(source.environment)
            for ((name, scope) in source.theoremScopes) if (name !in theoremScopes) theoremScopes = theoremScopes.put(name, scope)
            installPublishedScope(imported.environment, source.sealedDefinitions, source.exportedEquations,
                imported.onlyAddsCheckedTheorems)
        }
        return KernelCheckSuccess(LymKernelCheckKind.IMPORT, environment)
    }

    companion object {
        private const val APPLICATION_ALIGNMENT_LIMIT = 32_768

        fun create(): LymKernel = LymKernel(LymEnvironment.empty)

        /** Check a bound in a trusted Prelude layout using the installed arithmetic rules. */
        internal fun matchesComputedNaturalBound(
            environment: LymEnvironment,
            bound: LymTerm,
            maximum: BigInteger,
        ): Boolean {
            if (bound.maxLooseBVarIndex >= 0) return false
            val naturals = environment.natPrimitives ?: return false
            val operations = environment.nativeOperations.values.mapTo(mutableSetOf()) { it.operation }
            if (CoreNativeOperation.NAT_ADD !in operations || CoreNativeOperation.NAT_SUBTRACT !in operations) return false
            val kernel = LymKernel(initialEnvironment = environment)
            val limit = 4096
            return try {
                kernel.withSpeculativeNormalizationLimit(limit, limit) {
                    kernel.isDefEq(CoreContext.empty, naturals.type, bound, CorePrelude.natLiteral(maximum))
                }
            } catch (_: CoreTransformBudgetExceeded) {
                false
            }
        }
    }

    private fun lookupDeclaration(name: LName): LDeclaration? =
        provisionalDeclarations[name] ?: environment.lookup(name)

    private fun natPrimitives(): CoreNatPrimitives? {
        val primitives = environment.natPrimitives ?: return null
        return if (provisionalDeclarations.isEmpty() || !primitives.overlaps(provisionalDeclarations)) primitives else null
    }

    private fun requireNatPrimitives(): CoreNatPrimitives = natPrimitives()
        ?: throw CoreKernelException("natural literal requires a registered checked natural-number family")

    private fun intPrimitives(): CoreIntPrimitives? {
        val primitives = environment.intPrimitives ?: return null
        return if (provisionalDeclarations.isEmpty() || !primitives.overlaps(provisionalDeclarations)) primitives else null
    }

    private fun requireIntPrimitives(): CoreIntPrimitives = intPrimitives()
        ?: throw CoreKernelException("integer literal requires a registered checked integer family")

    private fun activeScalar(layout: CoreScalarPrimitives?): CoreScalarPrimitives? =
        layout?.takeIf { provisionalDeclarations.isEmpty() || it.requiredNames.none { name -> name in provisionalDeclarations } }

    private fun requireScalar(kind: CoreScalarType): CoreScalarPrimitives = activeScalar(environment.scalars.byType[kind])
        ?: throw CoreKernelException("scalar literal requires the checked ${kind.nameInCore} family")

    private fun textPrimitives(): CoreTextPrimitives? {
        val primitives = environment.textPrimitives ?: return null
        return primitives.takeIf { provisionalDeclarations.isEmpty() || it.requiredNames.none { name -> name in provisionalDeclarations } }
    }

    private fun requireTextPrimitives(): CoreTextPrimitives = textPrimitives()
        ?: throw CoreKernelException("text literal requires the checked UTF-16 family")

    private fun validateContext(context: CoreContext) {
        if (queriesFor(context).validated) return
        val unchecked = ArrayDeque<CoreContext>()
        var scope = context
        // Extension keeps the original prefix identity, so its validation and inference
        // belong to the same kernel cache as queries made before adding the binder.
        while (!queriesFor(scope).validated) {
            val parent = scope.parent ?: break
            unchecked.addLast(scope)
            scope = parent
        }
        queriesFor(scope).validated = true
        while (unchecked.isNotEmpty()) {
            val child = unchecked.removeLast()
            val binding = checkNotNull(child.lookup(0))
            val prior = checkNotNull(child.parent)
            val bindingKind = whnfCore(inferCore(prior, binding.type))
            if (bindingKind !is LymTerm.Sort) {
                throw CoreKernelException(
                    "context binding '${binding.nameHint}' type is not well-formed: ${binding.type.renderDiagnostic()}",
                )
            }
            queriesFor(child).validated = true
        }
    }

    private fun validateExpectedType(context: CoreContext, type: LymTerm, subject: String) {
        requireSort(inferCore(context, type), subject)
    }

    private fun validateDeclarationShape(declaration: LDeclaration) {
        requireDistinctUniverseParameters(declaration.universeParameters, "declaration '${declaration.name}'")
        validateUniverseParameterScope(
            declaration.type,
            declaration.universeParameters,
            "declaration '${declaration.name}' type",
        )
        declaration.value?.let {
            validateUniverseParameterScope(
                it,
                declaration.universeParameters,
                "declaration '${declaration.name}' value",
            )
        }

        val kind = declaration.kind
        if (declaration.trusted && kind != LDeclarationKind.TRUSTED_AXIOM) {
            throw CoreKernelException("trusted declaration '${declaration.name}' must be an explicit axiom")
        }
        when (kind) {
            LDeclarationKind.CHECKED_DEFINITION -> {
                if (declaration.value == null) {
                    throw CoreKernelException("checked definition '${declaration.name}' requires a value")
                }
                if (declaration.trusted) {
                    throw CoreKernelException("checked definition '${declaration.name}' cannot be trusted")
                }
            }
            LDeclarationKind.KERNEL_DECLARATION, LDeclarationKind.CHECKED_THEOREM,
            LDeclarationKind.IMPORTED_DEFINITION, LDeclarationKind.IMPORTED_THEOREM -> {
                throw CoreKernelException(
                    "opaque declaration '${declaration.name}' has no checked value; " +
                        "use an explicit trusted axiom/assumption or provide a checked value",
                )
            }
            LDeclarationKind.TRUSTED_AXIOM -> {
                if (declaration.value != null) {
                    throw CoreKernelException("trusted axiom '${declaration.name}' must not carry a value")
                }
            }
        }

        val typeKind = whnfCore(inferCore(CoreContext.empty, declaration.type))
        if (typeKind !is LymTerm.Sort) {
            throw CoreKernelException("declaration type is not well-formed: ${declaration.type.renderDiagnostic()}")
        }
        declaration.value?.let { value ->
            checkCore(CoreContext.empty, value, declaration.type)
        }
    }

    private fun validateInductiveBlockShape(block: UncheckedInductiveBlock) {
        block.validatePureShape()
    }

    private fun checkStrictPositivity(block: UncheckedInductiveBlock) {
        LymPositivityChecker(environment.inductivesByName).check(block)
    }

    private fun validateInductiveBlockTypes(block: UncheckedInductiveBlock) {
        for (inductive in block.inductives) {
            val inductiveKind = whnfCore(inferCore(CoreContext.empty, inductive.type))
            if (inductiveKind !is LymTerm.Sort) {
                throw CoreKernelException("inductive type is not well-formed: ${inductive.type.renderDiagnostic()}")
            }
            val familyTelescope = inductive.familyTelescope
            if (familyTelescope.result !is LymTerm.Sort) {
                throw CoreKernelException("inductive '${inductive.name}' family type must end in a sort")
            }
            for (constructor in inductive.constructors) {
                val constructorKind = whnfCore(inferCore(CoreContext.empty, constructor.type))
                if (constructorKind !is LymTerm.Sort) {
                    throw CoreKernelException("constructor '${constructor.name}' type is not well-formed")
                }
                validateConstructorFieldSorts(inductive, constructor, familyTelescope.result)
            }
        }
    }

    private fun validateConstructorFieldSorts(
        inductive: UncheckedInductive,
        constructor: UncheckedConstructor,
        familySort: LymTerm.Sort,
    ) {
        if (familySort.level.normalize() == PROP_SORT_LEVEL) return
        val telescope = constructor.telescope
        var context = CoreContext.empty
        for ((index, binder) in telescope.parameters.withIndex()) {
            val binderSort = whnfCore(inferCore(context, binder.type)) as? LymTerm.Sort
                ?: throw CoreKernelException("constructor '${constructor.name}' field '${binder.safeName("field$index")}' is not a type")
            if (index >= inductive.parameterCount && !binderSort.level.leq(familySort.level)) {
                throw CoreKernelException(
                    "constructor '${constructor.name}' field '${binder.safeName("field$index")}' " +
                        "of inductive '${inductive.name}' lives in " +
                        "${LymTerm.Sort(binderSort.level).renderDiagnostic()}, above family sort ${familySort.renderDiagnostic()}",
                )
            }
            context = context.extend(binder.safeName("field$index"), binder.type)
        }
    }

    private fun backcheckGeneratedInductiveDeclarations(
        checkedInductives: List<LInductiveClass>,
        constructorDeclarations: Map<LName, LDeclaration>,
        projectionDeclarations: Map<LName, LDeclaration> = emptyMap(),
    ) {
        val declarations = inductiveArtifactDeclarations(
            checkedInductives,
            constructorDeclarations,
            projectionDeclarations,
        )
        try {
            withProvisionalDeclarations(declarations) {
                declarations.values.forEach { declaration ->
                    backcheckGeneratedDeclarationType(declaration)
                }
            }
        } catch (error: CoreKernelException) {
            throw CoreKernelInternalException(
                "internal kernel error while backchecking generated inductive artifacts: ${error.message}",
                error,
            )
        }
    }

    private fun inductiveArtifactDeclarations(
        checkedInductives: List<LInductiveClass>,
        constructorDeclarations: Map<LName, LDeclaration>,
        projectionDeclarations: Map<LName, LDeclaration>,
    ): Map<LName, LDeclaration> {
        val result = mutableMapOf<LName, LDeclaration>()
        checkedInductives.forEach { inductive ->
            result[inductive.declaration.name] = inductive.declaration
            inductive.recursors.forEach { result[it.declaration.name] = it.declaration }
        }
        result += constructorDeclarations
        result += projectionDeclarations
        return result
    }

    private fun backcheckGeneratedDeclarationType(declaration: LDeclaration) {
        requireDistinctUniverseParameters(declaration.universeParameters, "generated declaration '${declaration.name}'")
        validateUniverseParameterScope(
            declaration.type,
            declaration.universeParameters,
            "generated declaration '${declaration.name}' type",
        )
        declaration.value?.let {
            validateUniverseParameterScope(
                it,
                declaration.universeParameters,
                "generated declaration '${declaration.name}' value",
            )
        }
        val typeKind = whnfCore(inferCore(CoreContext.empty, declaration.type))
        if (typeKind !is LymTerm.Sort) {
            throw CoreKernelException("generated declaration '${declaration.name}' type is not well-formed")
        }
        declaration.value?.let { value ->
            checkCore(CoreContext.empty, value, declaration.type)
        }
    }

    private fun recursorMotivePolicy(block: UncheckedInductiveBlock): CoreRecursorMotivePolicy =
        if (block.inductives.all { allowsLargeElimination(block, it) }) {
            CoreRecursorMotivePolicy.LARGE
        } else {
            CoreRecursorMotivePolicy.PROP_ONLY
    }

    private fun allowsLargeElimination(block: UncheckedInductiveBlock, inductive: UncheckedInductive): Boolean {
        val familySort = inductive.familyTelescope.result as? LymTerm.Sort
            ?: throw CoreKernelException("inductive '${inductive.name}' family type must end in a sort")
        // The same recursor must be safe at every instantiation, including Sort 0.
        val propParameters = familySort.level.parametersRequiredForZero() ?: return true
        return inductive.constructors.isEmpty() ||
            isIdentityLikeFamily(inductive) ||
            isSingletonAtProp(block, inductive, propParameters)
    }

    private fun isSingletonAtProp(
        block: UncheckedInductiveBlock,
        inductive: UncheckedInductive,
        propParameters: Set<Int>,
    ): Boolean {
        if (block.inductives.size != 1) return false
        if (inductive.constructors.size != 1) return false

        val constructor = inductive.constructors.single()
        val telescope = constructor.telescope
        if (telescope.parameters.size < inductive.parameterCount) return false
        var context = CoreContext.empty
        for ((index, binder) in telescope.parameters.withIndex()) {
            if (index >= inductive.parameterCount) {
                val fieldSort = whnfCore(inferCore(context, binder.type)) as? LymTerm.Sort ?: return false
                // Whenever the family is Prop, its non-parameter fields must also be proofs.
                val fieldParameters = fieldSort.level.parametersRequiredForZero() ?: return false
                if (!propParameters.containsAll(fieldParameters)) return false
            }
            context = context.extend(binder.safeName("field$index"), binder.type)
        }
        return true
    }

    private fun isIdentityLikeFamily(inductive: UncheckedInductive): Boolean {
        val info = inductive.familyTelescope
        if (inductive.parameterCount != 1 || info.parameters.size - inductive.parameterCount != 2) return false
        if (inductive.constructors.size != 1) return false
        val firstIndexDomain = info.parameters[inductive.parameterCount].type
        val secondIndexDomain = info.parameters[inductive.parameterCount + 1].type
        if (firstIndexDomain != LymTerm.BVar(0)) return false
        if (secondIndexDomain != LymTerm.BVar(1)) return false

        val constructorTelescope = inductive.constructors.single().telescope
        if (constructorTelescope.parameters.size != 2) return false
        if (constructorTelescope.parameters[1].type != LymTerm.BVar(0)) return false
        val resultSpine = constructorTelescope.result.applicationSpine()
        if (resultSpine.head.headConst() != inductive.name) return false
        if (resultSpine.arguments.size != 3) return false
        return resultSpine.arguments[0] == LymTerm.BVar(1) &&
            resultSpine.arguments[1] == LymTerm.BVar(0) &&
            resultSpine.arguments[2] == LymTerm.BVar(0)
    }

    private fun inferCore(context: CoreContext, term: LymTerm): LymTerm = inferCached(context, term) { cache ->
        when (term) {
            is LymTerm.BVar -> inferBVar(context, term)
            is LymTerm.Sort -> inferSort(term)
            is LymTerm.Const -> inferConst(term)
            is LymTerm.App -> inferApp(context, term, checkNotNull(cache))
            is LymTerm.Pi -> inferPi(context, term)
            is LymTerm.Lam -> inferLam(context, term)
            is LymTerm.Let -> inferLet(context, term)
            is LymTerm.Literal -> inferLit(term)
            is LymTerm.Proj -> inferProj(context, term)
        }
    }

    private inline fun inferCached(context: CoreContext, term: LymTerm, inferType: (ContextQueries?) -> LymTerm): LymTerm {
        // Shifted bindings and instantiated constants already have their own caches.
        val cache = if (term.childCount == 0) null else queriesFor(context)
        if (cache != null) cachedInference(cache, term)?.let { return it }
        val result = inferType(cache)
        if (cache != null) {
            cache.putInfer(term, result)
            // Inference already checked all child names in this declaration environment.
            checkedStructuralConstants.store(term, Unit)
        }
        return result
    }

    private fun cachedInference(cache: ContextQueries, term: LymTerm): LymTerm? =
        cache.infer(term) ?: if (term is LymTerm.App && canShareApplicationType(term)) {
            completedClosedApplicationTypes[term]
        } else null

    private fun bothInferred(context: CoreContext, left: LymTerm, right: LymTerm): Boolean {
        val cache = queriesFor(context)
        return cachedInference(cache, left) != null && cachedInference(cache, right) != null
    }

    // Provisional inductive declarations may still be undergoing their scope check.
    private fun canShareApplicationType(term: LymTerm.App): Boolean =
        term.maxLooseBVarIndex < 0 && provisionalDeclarations.isEmpty()

    private fun checkCore(context: CoreContext, term: LymTerm, expected: LymTerm) {
        var scope = context
        var value = term
        var type = expected
        // Check a lambda at the expected telescope directly. A copied annotation already has
        // the expected domain, and a convertible annotation needs only one domain comparison.
        while (value is LymTerm.Lam && type is LymTerm.Pi) {
            if (!value.domain.sameStructure(type.domain)) {
                requireSort(inferCore(scope, value.domain), "lambda domain")
                if (!isTypeDefEqCore(scope, value.domain, type.domain, checked = true)) break
            }
            scope = extendForConversion(scope, value.nameHint, type.domain)
            value = value.body
            type = type.codomain
        }
        requireAssignableCore(scope, inferCore(scope, value), type)
    }

    private fun requireAssignableCore(context: CoreContext, actual: LymTerm, expected: LymTerm): LymTerm {
        if (!isAssignableCore(context, actual, expected)) {
            throw CoreKernelException("type mismatch: inferred ${actual.renderDiagnostic()}, expected ${expected.renderDiagnostic()}")
        }
        return actual
    }

    private fun isAssignableCore(context: CoreContext, actual: LymTerm, expected: LymTerm): Boolean {
        if (isTypeDefEqCore(context, actual, expected, checked = true)) return true
        var scope = context
        var found = actual
        var required = expected
        while (true) {
            val left = whnfCore(found)
            val right = whnfCore(required)
            if (left is LymTerm.Sort && right is LymTerm.Sort) return left.level.leq(right.level)
            if (left !is LymTerm.Pi || right !is LymTerm.Pi || !isTypeDefEqCore(scope, left.domain, right.domain, checked = true)) return false
            // A type-valued function can return into a larger universe at the same arguments.
            scope = scope.extend(right.nameHint, right.domain)
            found = left.codomain
            required = right.codomain
        }
    }

    private fun inferSort(term: LymTerm.Sort): LymTerm =
        LymTerm.Sort(term.level.succ())

    private fun inferBVar(context: CoreContext, term: LymTerm.BVar): LymTerm {
        val binding = context.lookup(term.index)
            ?: throw CoreKernelException("unbound de Bruijn index ${term.index}")
        val type = binding.type
        if (type.maxLooseBVarIndex < 0) return type
        val distance = term.index + 1
        val previous = shiftedBindingTypes[type]
        if (previous != null && previous.distance == distance) return previous.type
        // All occurrences of this binding at the same distance have exactly the same weakened type.
        return type.shift(distance).also { shiftedBindingTypes.store(type, ShiftedBinding(distance, it)) }
    }

    private fun inferConst(term: LymTerm.Const): LymTerm {
        val declaration = lookupDeclaration(term.name)
            ?: throw CoreKernelException("unknown core declaration ${term.name}", missingDeclaration = term.name)
        val parameters = declaration.universeParameters
        if (term.levels.size != parameters.size) {
            throw universeArityMismatch(declaration, term.levels.size)
        }
        return instantiatedTypes.substitute(term, parameters, declaration.type)
    }

    /** A telescope and the actual arguments consumed since its last head reduction. */
    private inner class ApplicationTelescope(
        val spine: LymTermSpine, private var tail: LymTerm,
    ) {
        var position = 0
            private set
        private var batchStart = 0
        private lateinit var parameter: LymTerm
        private var substitution: CoreTelescopeSubstitution? = null

        var nonFunction: LymTerm? = null
            private set

        private fun specialize(term: LymTerm, end: Int): LymTerm {
            if (batchStart == end || term.maxLooseBVarIndex < 0) return term
            if (term is LymTerm.BVar && term.index < end - batchStart) return spine[end - 1 - term.index]
            val actuals = substitution ?: CoreTelescopeSubstitution(spine.arguments).also { substitution = it }
            return actuals.apply(term, batchStart, end, transformBudget())
        }

        fun result(): LymTerm = specialize(tail, position)

        fun advanceTo(index: Int): Boolean {
            if (index == position - 1) return true
            check(index >= position)
            while (position <= index) {
                val binder = tail as? LymTerm.Pi ?: run {
                    tail = whnfCore(result())
                    batchStart = position
                    tail as? LymTerm.Pi ?: run {
                        nonFunction = tail
                        return false
                    }
                }
                parameter = binder.domain
                tail = binder.codomain
                position++
            }
            return true
        }

        fun domain(): LymTerm = specialize(parameter, position - 1)

        fun requireArgumentType(context: CoreContext, actual: LymTerm) {
            // The declaration and every preceding argument have been checked.
            // Compare against the parameter in its original scope while its
            // substitutions are still shared. Cumulativity and eta use the ordinary checker.
            val end = position - 1
            if (batchStart < end && parameter.maxLooseBVarIndex >= 0 && parameter !is LymTerm.BVar &&
                !aligningApplications && checkedClosuresEqual(actual, parameter, spine.arguments, batchStart, end)) return
            requireAssignableCore(context, actual, domain())
        }
    }

    private class ApplicationInferenceFrame(
        val term: LymTerm.App,
        val telescope: ApplicationTelescope,
        val parent: ApplicationInferenceFrame?,
    )

    private fun inferApp(context: CoreContext, term: LymTerm.App, cache: ContextQueries): LymTerm {
        // Application arguments share this context. Suspend their parent checks instead
        // of consuming one JVM frame per nested constructor, preserving argument order.
        fun frame(application: LymTerm.App, parent: ApplicationInferenceFrame?): ApplicationInferenceFrame {
            var head = application.function
            var arity = 1
            var prefixType: LymTerm? = null
            // Stop at an already inferred prefix. Its operands have already been checked
            // and its result is specialized for those operands in this context.
            while (head is LymTerm.App) {
                prefixType = cachedInference(cache, head)
                if (prefixType != null) break
                head = head.function
                arity++
            }
            val spine = application.applicationSpine(head, arity)
            val type = prefixType ?: inferCore(context, head)
            return ApplicationInferenceFrame(application, ApplicationTelescope(spine, type), parent)
        }
        var current = frame(term, null)
        try {
            while (true) {
                val telescope = current.telescope
                val index = telescope.position
                if (index == telescope.spine.arity) {
                    val actual = telescope.result()
                    // Closed applications have the same type in every valid local scope.
                    if (canShareApplicationType(current.term) && actual.maxLooseBVarIndex < 0) {
                        completedClosedApplicationTypes.store(current.term, actual)
                    }
                    // inferCached records the root. Only nested applications bypass it.
                    val parent = current.parent ?: return actual
                    cache.putInfer(current.term, actual)
                    checkedStructuralConstants.store(current.term, Unit)
                    current = parent
                    try {
                        current.telescope.requireArgumentType(context, actual)
                    } catch (error: CoreKernelException) {
                        throw applicationArgumentFailure(error, current)
                    }
                    continue
                }
                if (!telescope.advanceTo(index)) throw CoreKernelException(
                    "application target is not a Pi type: ${checkNotNull(telescope.nonFunction).renderDiagnostic()}")
                val argument = telescope.spine[index]
                try {
                    val known = if (argument is LymTerm.App) cachedInference(cache, argument) else null
                    if (argument is LymTerm.App && known == null) {
                        current = frame(argument, current)
                        continue
                    }
                    if (argument is LymTerm.Lam) checkCore(context, argument, telescope.domain())
                    else telescope.requireArgumentType(context, known ?: inferCore(context, argument))
                } catch (error: CoreKernelException) {
                    throw applicationArgumentFailure(error, current)
                }
            }
        } catch (error: CoreKernelException) {
            var failure = error
            var parent = current.parent
            while (parent != null) {
                failure = applicationArgumentFailure(failure, parent)
                parent = parent.parent
            }
            throw failure
        }
    }

    private fun applicationArgumentFailure(error: CoreKernelException, frame: ApplicationInferenceFrame): CoreKernelException {
        var head = frame.telescope.spine.head
        var index = frame.telescope.position - 1
        while (head is LymTerm.App) {
            index++
            head = head.function
        }
        val recursor = (head as? LymTerm.Const)?.let { environment.lookupRecursorByName(it.name) }
        return recursorArgumentCheckFailure(error, recursor, index)
    }

    private fun inferPi(context: CoreContext, term: LymTerm.Pi): LymTerm {
        val domainSort = requireSort(inferCore(context, term.domain), "Pi domain")
        val bodyContext = extendForConversion(context, term.nameHint, term.domain)
        val codomainSort = requireSort(inferCore(bodyContext, term.codomain), "Pi codomain")
        return sort(domainSort.imax(codomainSort))
    }

    private fun inferLam(context: CoreContext, term: LymTerm.Lam, bodyContext: CoreContext? = null): LymTerm {
        requireSort(inferCore(context, term.domain), "lambda domain")
        val bodyType = inferCore(bodyContext ?: extendForConversion(context, term.nameHint, term.domain), term.body)
        return LymTerm.Pi(term.nameHint, term.domain, bodyType)
    }

    private fun inferLet(context: CoreContext, term: LymTerm.Let): LymTerm {
        requireSort(inferCore(context, term.type), "let type")
        checkCore(context, term.value, term.type)
        val bodyType = inferCore(extendForConversion(context, term.nameHint, term.type), term.body)
        return instantiate(bodyType, term.value)
    }

    private fun inferLit(term: LymTerm.Literal): LymTerm = when (val value = term.value) {
        is CoreLiteral.IntValue -> requireIntPrimitives().type
        is CoreLiteral.NatValue -> requireNatPrimitives().type
        is CoreLiteral.TextValue -> requireTextPrimitives().type
        is CoreLiteral.ScalarValue -> requireScalar(value.scalarType).type
    }

    private fun inferProj(context: CoreContext, term: LymTerm.Proj): LymTerm {
        return inferCore(context, projectionApplication(term))
    }

    private fun projectionApplication(term: LymTerm.Proj): LymTerm {
        val projectionName = term.structureName.child(term.fieldName)
        val projection = lookupDeclaration(projectionName)
            ?: throw CoreKernelException("unknown projection $projectionName")
        if (projection.universeParameters.isNotEmpty()) {
            throw CoreKernelException(
                "projection $projectionName expects ${projection.universeParameters.size} universe argument(s), " +
                    "but Proj carries none",
            )
        }
        return LymTerm.Const(projection.name).app(term.target)
    }

    private fun isTypeDefEqCore(context: CoreContext, leftType: LymTerm, rightType: LymTerm, checked: Boolean = false): Boolean {
        val equal = defEqCore(context, leftType, rightType, checked)
        // Checked types inhabit sorts. Proof irrelevance and eta do not add a case at a sort.
        if (equal || checked) return equal
        val leftKind = inferCore(context, leftType)
        val rightKind = inferCore(context, rightType)
        if (!defEqCore(context, leftKind, rightKind, checked = true)) return false
        return isDefEqTypedCore(context, leftKind, leftType, rightType)
    }

    private val activeRecordEta = ArrayList<RecordEtaComparison>()
    private var recordEtaCycles = 0L

    private data class RecordEtaComparison(
        val context: CoreContext, val type: LymTerm, val left: LymTerm, val right: LymTerm,
    ) {
        fun matches(scope: CoreContext, target: LymTerm, first: LymTerm, second: LymTerm): Boolean {
            val added = scope.size - context.size
            if (added < 0 || (context.size > 0 && context.lookup(0) !== scope.lookup(added))) return false
            if (!type.sameStructureAfterWeakening(target, added)) return false
            return left.sameStructureAfterWeakening(first, added) && right.sameStructureAfterWeakening(second, added) ||
                left.sameStructureAfterWeakening(second, added) && right.sameStructureAfterWeakening(first, added)
        }
    }

    // Both terms have been checked at the expected type. Projection preserves this
    // judgement (earlier dependent fields agree), as does application to a fresh binder.
    private fun isDefEqTypedCore(
        context: CoreContext, expectedType: LymTerm, left: LymTerm, right: LymTerm,
    ): Boolean {
        val typeWhnf = whnfCore(expectedType)
        // Comparing two stuck projections can lead back to their receivers. The
        // enclosing comparison already tried ordinary conversion before expanding them.
        if (activeRecordEta.any { it.matches(context, typeWhnf, left, right) }) {
            recordEtaCycles++
            return false
        }
        if (isProofTypeCore(context, typeWhnf)) return true
        if (defEqCore(context, left, right, checked = true)) return true

        val recordTarget = recordEtaTarget(typeWhnf)
        if (recordTarget != null) {
            activeRecordEta += RecordEtaComparison(context, typeWhnf, left, right)
            try {
                val leftFields = recordConstructorFields(recordTarget, left)
                val rightFields = recordConstructorFields(recordTarget, right)
                for (fieldIndex in 0 until recordTarget.fieldCount) {
                    val leftField = leftFields?.get(fieldIndex) ?: recordProjection(recordTarget, left, fieldIndex)
                    val rightField = rightFields?.get(fieldIndex) ?: recordProjection(recordTarget, right, fieldIndex)
                    if (leftField.sameStructure(rightField)) continue
                    val fieldType = inferCore(context, leftField)
                    if (!isDefEqTypedCore(context, fieldType, leftField, rightField)) return false
                }
                return true
            } finally {
                activeRecordEta.removeLast()
            }
        }

        if (typeWhnf is LymTerm.Pi) {
            val binderName = typeWhnf.nameHint ?: "x"
            val bound = LymTerm.BVar(0, binderName)
            val extended = context.extend(binderName, typeWhnf.domain)
            return isDefEqTypedCore(
                extended,
                typeWhnf.codomain,
                left.shift(1).app(bound),
                right.shift(1).app(bound),
            )
        }

        return false
    }

    private fun normalizeTypedCore(context: CoreContext, expectedType: LymTerm, term: LymTerm): LymTerm {
        val typeWhnf = whnfCore(expectedType)
        val recordTarget = recordEtaTarget(typeWhnf)
        if (recordTarget != null) {
            val head = whnfCore(term)
            if (head is LymTerm.Literal) return head
            val fields = ArrayList<LymTerm>(recordTarget.fieldCount)
            // The term has already been checked at this type. Convertible constructor parameters
            // still supply their actual fields, whereas eta projections on neutral terms are opaque.
            val constructorFields = recordConstructorFields(recordTarget, head, requireExactParameters = false)
            for (fieldIndex in 0 until recordTarget.fieldCount) {
                val fieldTerm = constructorFields?.get(fieldIndex) ?: recordProjection(recordTarget, head, fieldIndex)
                fields += normalizeTypedCore(context, inferCore(context, fieldTerm), fieldTerm)
            }
            val constructorArguments = ArrayList<LymTerm>(recordTarget.parameters.size + fields.size)
            constructorArguments += recordTarget.parameters
            constructorArguments += fields
            val constructor = LymTerm.Const(recordTarget.record.constructorName, recordTarget.levels)
            return compactConstructor(constructor, constructorArguments) ?: constructor.apps(constructorArguments)
        }

        if (typeWhnf is LymTerm.Pi) {
            val binderName = typeWhnf.nameHint ?: "x"
            val bound = LymTerm.BVar(0, binderName)
            val extended = context.extend(binderName, typeWhnf.domain)
            return LymTerm.Lam(
                binderName,
                normalizeCore(typeWhnf.domain),
                normalizeTypedCore(
                    extended,
                    typeWhnf.codomain,
                    term.shift(1).app(bound),
                ),
            )
        }

        return normalizeCore(term)
    }

    private fun isProofTypeCore(context: CoreContext, type: LymTerm): Boolean {
        val kind = whnfCore(inferCore(context, type))
        return kind is LymTerm.Sort && kind.level.isAlwaysZero
    }

    private fun recordEtaTarget(typeWhnf: LymTerm): CoreRecordEtaTarget? {
        val spine = typeWhnf.applicationSpine()
        val head = spine.head as? LymTerm.Const ?: return null
        val record = environment.lookupInductive(head.name) as? LRecordClass ?: return null
        if (head.levels.size != record.universeParameters.size) {
            throw CoreKernelException(
                "record-like ${record.name} expects ${record.universeParameters.size} universe argument(s), " +
                    "found ${head.levels.size}",
            )
        }
        if (spine.arguments.size != record.parameterCount) return null
        return CoreRecordEtaTarget(record, head.levels, spine.arguments, record.fieldCount)
    }

    private fun recordConstructorFields(
        target: CoreRecordEtaTarget,
        term: LymTerm,
        requireExactParameters: Boolean = true,
    ): List<LymTerm>? {
        if (target.fieldCount == 0) return emptyList()
        val whnf = whnfCore(term)
        val spine = whnf.applicationSpine()
        val constructor = spine.head as? LymTerm.Const ?: return null
        val record = target.record
        val parameterCount = record.parameterCount
        val fieldEnd = parameterCount + target.fieldCount
        if (
            constructor.name != record.constructorName ||
            constructor.levels != target.levels ||
            spine.arguments.size < fieldEnd
        ) {
            return null
        }
        if (requireExactParameters && (0 until parameterCount).any {
                !spine.arguments[it].sameStructure(target.parameters[it])
            }) {
            return null
        }
        return spine.arguments.subList(parameterCount, fieldEnd)
    }

    private fun recordProjection(target: CoreRecordEtaTarget, term: LymTerm, fieldIndex: Int): LymTerm {
        val projectionArguments = ArrayList<LymTerm>(target.parameters.size + 1)
        projectionArguments += target.parameters
        projectionArguments += term
        return LymTerm.Const(target.record.projectionNames[fieldIndex], target.levels)
            .apps(projectionArguments)
    }

    private fun requireSort(type: LymTerm, subject: String): CoreLevel {
        val sortTerm = whnfCore(type) as? LymTerm.Sort
            ?: throw CoreKernelException("$subject is not a sort: ${type.renderDiagnostic()}")
        return sortTerm.level
    }

    private fun normalizeCore(term: LymTerm): LymTerm {
        val cached = completedNormalizationRoots[term] ?: completedNormalForms[term]
        val result = cached ?: normalizeTerm(term)
        // Even results formerly known as subterms have a root lifetime after this query.
        completedNormalizationRoots.store(term, result)
        completedNormalizationRoots.store(result, result)
        return result
    }

    private class NormalizationFrame(
        val term: LymTerm,
        val head: LymTerm? = null,
        val spine: LymTermSpine? = null,
    )

    private fun normalizeTerm(term: LymTerm): LymTerm {
        val pending = ArrayDeque<NormalizationFrame>()
        val values = ArrayDeque<LymTerm>()
        val speculative = speculativeTransforms?.active()
        pending.addLast(NormalizationFrame(term))
        while (pending.isNotEmpty()) {
            speculative?.visitStep()
            val frame = pending.removeLast()
            if (frame.head != null) {
                val result = when (val head = frame.head) {
                    is LymTerm.App -> {
                        val spine = checkNotNull(frame.spine)
                        val arguments = ArrayList<LymTerm>(spine.arguments.size)
                        var unchanged = true
                        for (index in spine.arguments.indices.reversed()) {
                            val argument = values.removeLast()
                            unchanged = unchanged && argument === spine.arguments[index]
                            arguments.add(argument)
                        }
                        val function = values.removeLast()
                        val fields = if (unchanged) spine.arguments else arguments.apply { reverse() }
                        compactConstructor(function, fields)
                            ?: if (unchanged && function === spine.head) head else function.apps(fields)
                    }
                    is LymTerm.Pi -> {
                        val codomain = values.removeLast()
                        val domain = values.removeLast()
                        if (domain === head.domain && codomain === head.codomain) head
                        else LymTerm.Pi(head.nameHint, domain, codomain)
                    }
                    is LymTerm.Lam -> {
                        val body = values.removeLast()
                        val domain = values.removeLast()
                        if (domain === head.domain && body === head.body) head
                        else LymTerm.Lam(head.nameHint, domain, body)
                    }
                    is LymTerm.Let -> values.removeLast()
                    is LymTerm.Proj -> head.copy(target = values.removeLast())
                    else -> head
                }
                completedNormalForms.store(frame.term, result)
                completedNormalForms.store(result, result)
                values.addLast(result)
                continue
            }
            val cached = completedNormalForms[frame.term]
            if (cached != null) {
                values.addLast(cached)
                continue
            }
            val head = whnfCore(frame.term)
            when (head) {
                is LymTerm.App -> {
                    val spine = head.applicationSpine()
                    pending.addLast(NormalizationFrame(frame.term, head, spine))
                    for (argument in spine.arguments.asReversed()) pending.addLast(NormalizationFrame(argument))
                    pending.addLast(NormalizationFrame(spine.head))
                }
                is LymTerm.Pi -> {
                    pending.addLast(NormalizationFrame(frame.term, head))
                    pending.addLast(NormalizationFrame(head.codomain))
                    pending.addLast(NormalizationFrame(head.domain))
                }
                is LymTerm.Lam -> {
                    pending.addLast(NormalizationFrame(frame.term, head))
                    pending.addLast(NormalizationFrame(head.body))
                    pending.addLast(NormalizationFrame(head.domain))
                }
                is LymTerm.Let -> {
                    pending.addLast(NormalizationFrame(frame.term, head))
                    pending.addLast(NormalizationFrame(instantiate(head.body, head.value)))
                }
                is LymTerm.Proj -> {
                    pending.addLast(NormalizationFrame(frame.term, head))
                    pending.addLast(NormalizationFrame(head.target))
                }
                else -> {
                    val naturals = if (head is LymTerm.Const) natPrimitives() else null
                    val result = if (head is LymTerm.Const && naturals?.isZero(head) == true) naturals.zeroLiteral
                        else compactConstructor(head, emptyList()) ?: head
                    completedNormalForms.store(frame.term, result)
                    completedNormalForms.store(result, result)
                    values.addLast(result)
                }
            }
        }
        return values.single()
    }

    private fun whnfCore(term: LymTerm): LymTerm {
        if (term.isHeadNormal()) return term
        completedHeads[term]?.let { hit ->
            if (hit.scope == null) return hit.term
            if (hit.scope === conversionScope) {
                headConsultedVisibility = true
                return hit.term
            }
        }
        val application = (term as? LymTerm.App)?.takeIf { speculativeTransforms?.active() == null }
        if (application != null) {
            reducedApplications.lookup(application)?.let { head ->
                headConsultedVisibility = true
                completedHeads.store(term, CompletedHead(head, conversionScope))
                return head
            }
        }
        val callerConsulted = headConsultedVisibility
        val scope = conversionScope
        headConsultedVisibility = false
        try {
            val head = whnfLoop(term)
            if (scope === conversionScope) {
                if (application != null && headConsultedVisibility) reducedApplications.store(application, head)
                completedHeads.store(term, CompletedHead(head, if (headConsultedVisibility) scope else null))
            }
            return head
        } finally {
            headConsultedVisibility = callerConsulted || headConsultedVisibility
        }
    }

    /** A blocked lookup also depends on the scope, since theorem replay can reopen the definition. */
    private fun mayReduce(name: LName): Boolean {
        headConsultedVisibility = true
        return name !in sealedDefinitions
    }

    private fun compactConstructor(head: LymTerm, arguments: List<LymTerm>): LymTerm.Literal? {
        if (head !is LymTerm.Const) return null
        val scalar = activeScalar(environment.scalars.byConstructor[head.name])
        if (scalar != null) return scalar.fromConstructor(head, arguments) { it }?.let(LymTerm::Literal)
        if (arguments.size != 1) return null
        val field = arguments.single()
        val naturals = natPrimitives()
        if (naturals?.isSuccessor(head) == true) {
            val value = naturals.immediateValue(field) ?: return null
            return CorePrelude.natLiteral(value.add(BigInteger.ONE))
        }
        val text = textPrimitives()
        if (text?.isConstructor(head) == true) return text.packUnits(field)
        return intPrimitives()?.literalFromConstructor(head, field) { it }
    }

    private val singletonProofs = mutableMapOf<LName, CoreSingletonProof?>()

    /**
     * An inhabitant of the exact target proposition, obtained from its indices alone.
     * The existing proof-irrelevant application congruence validates its substitution
     * for the recursor target. This operation never unfolds the original proof.
     */
    internal fun singletonProof(
        head: LymTerm.Const,
        recursor: CoreRecursor,
        argumentCount: Int,
        argumentAt: (Int) -> LymTerm,
    ): LymTerm? {
        if (recursor.motivePolicy != CoreRecursorMotivePolicy.LARGE ||
            head.levels.size != recursor.universeParameters.size ||
            head.levels.last().isAlwaysZero ||
            recursor.constructorCases.size != 1 || argumentCount < recursor.fixedArgumentCount) return null
        val plan = if (recursor.inductiveName in singletonProofs) singletonProofs[recursor.inductiveName] else {
            environment.lookupInductive(recursor.inductiveName)?.let(CoreSingletonProof::from)
                .also { singletonProofs[recursor.inductiveName] = it }
        } ?: return null
        return plan.recover(head, recursor, argumentAt) { actual, expected ->
            actual.sameStructure(expected) || SingletonIndexAlignment().sameAfterHeadSteps(actual, expected)
        }
    }

    internal fun recursorTargetSpine(target: LymTerm, recursor: CoreRecursor): LymTermSpine {
        val view = when (val literal = (target as? LymTerm.Literal)?.value) {
            is CoreLiteral.NatValue -> natPrimitives()?.takeIf { it.owns(recursor) }?.constructorView(literal)
            is CoreLiteral.IntValue -> intPrimitives()?.takeIf { it.owns(recursor) }?.constructorView(literal)
            is CoreLiteral.TextValue -> textPrimitives()?.takeIf { it.owns(recursor) }?.constructorView(literal.value)
            is CoreLiteral.ScalarValue -> requireScalar(literal.scalarType).takeIf { it.owns(recursor) }?.constructorView(literal)
            null -> null
        }
        return view ?: target.applicationSpine()
    }

    private fun naturalArithmeticFrame(term: LymTerm.App, spine: LymTermSpine, unfolding: UnfoldingGuard): HeadFrame.NatArithmetic? {
        if (spine.arguments.size != 2) return null
        val head = spine.head as? LymTerm.Const ?: return null
        if (head.levels.isNotEmpty()) return null
        val binding = environment.naturalOperandRule(head.name) ?: return null
        if (!mayReduce(head.name)) return null
        if (lookupDeclaration(head.name) !== binding.declaration || spine.arguments.any { it is LymTerm.BVar }) return null
        if (provisionalDeclarations.isNotEmpty()) {
            if (binding.dependencies.keys.any { it in provisionalDeclarations }) return null
        }
        val naturals = natPrimitives() ?: return null
        if (unfoldingTrace?.active() != null) binding.dependencies.keys.forEach(::recordEquation)
        return HeadFrame.NatArithmetic(term, spine, binding, naturals, unfolding)
    }

    private fun nativeOperationFrame(term: LymTerm.App, spine: LymTermSpine, unfolding: UnfoldingGuard): HeadFrame.NativeOperation? {
        if (environment.nativeOperations.isEmpty()) return null
        val head = spine.head as? LymTerm.Const ?: return null
        val rule = environment.nativeOperations[head.name] ?: return null
        if (!rule.operation.reducesInKernel) return null
        if (!mayReduce(head.name)) return null
        if (head.levels.isNotEmpty() || spine.arguments.size != rule.arity || lookupDeclaration(head.name) !== rule.declaration) return null
        if (provisionalDeclarations.isNotEmpty() && rule.dependencies.keys.any { it in provisionalDeclarations }) return null
        for (index in 0 until rule.operandCount) if (spine.arguments[index] is LymTerm.BVar) return null
        if (unfoldingTrace?.active() != null) rule.dependencies.keys.forEach(::recordEquation)
        return HeadFrame.NativeOperation(term, spine, rule, unfolding)
    }

    private fun LymTerm.isHeadNormal(): Boolean = when (this) {
        is LymTerm.Sort, is LymTerm.BVar, is LymTerm.Lam, is LymTerm.Pi, is LymTerm.Literal -> true
        is LymTerm.Const, is LymTerm.Let, is LymTerm.App, is LymTerm.Proj -> false
    }

    private sealed interface HeadFrame {
        data class QuotientLift(
            override val original: LymTerm,
            val arguments: List<LymTerm>,
            val quotient: CoreQuotientPrimitives,
            override val unfolding: UnfoldingGuard,
        ) : HeadFrame
        val original: LymTerm
        val unfolding: UnfoldingGuard

        data class Memo(
            override val original: LymTerm,
            override val unfolding: UnfoldingGuard,
        ) : HeadFrame

        data class Application(
            override val original: LymTerm.App,
            val spine: LymTermSpine,
            override val unfolding: UnfoldingGuard,
            val consumed: Int = 0,
        ) : HeadFrame

        data class Recursor(
            override val original: LymTerm.App,
            val head: LymTerm.Const,
            val arguments: List<LymTerm>,
            val recursor: CoreRecursor,
            override val unfolding: UnfoldingGuard,
        ) : HeadFrame

        data class NatArithmetic(
            override val original: LymTerm.App,
            val spine: LymTermSpine,
            val rule: CoreNativeRule,
            val naturals: CoreNatPrimitives,
            override val unfolding: UnfoldingGuard,
            val left: BigInteger? = null,
            val deferredSuccessors: Long = 0,
        ) : HeadFrame

        data class NativeOperation(
            override val original: LymTerm.App,
            val spine: LymTermSpine,
            val rule: CoreNativeRule,
            override val unfolding: UnfoldingGuard,
            val operands: MutableList<CoreLiteral> = ArrayList(rule.operandCount),
        ) : HeadFrame

        data class Projection(
            override val original: LymTerm.Proj,
            override val unfolding: UnfoldingGuard,
        ) : HeadFrame
    }

    private fun whnfLoop(term: LymTerm): LymTerm {
        val pending = ArrayDeque<HeadFrame>()
        // One query has a fixed context and environment. Keep intermediate heads
        // local, distinguish unfolding guards, and publish only completed work.
        val completedHeads = GuardedHeads()
        var current = term
        var activeUnfolding = UnfoldingGuard.empty
        var completed: LymTerm? = null
        val speculative = speculativeTransforms?.active()
        while (true) {
            speculative?.visitStep()
            if (completed == null) {
                val cached = completedHeads.lookup(current, activeUnfolding)
                if (cached != null) {
                    completed = cached
                } else {
                    when (val value = current) {
                        is LymTerm.App -> {
                            val spine = value.applicationSpine()
                            val primitive = naturalArithmeticFrame(value, spine, activeUnfolding)
                                ?: nativeOperationFrame(value, spine, activeUnfolding)
                            if (primitive == null) {
                                pending.addLast(HeadFrame.Application(value, spine, activeUnfolding))
                                current = spine.head
                            } else {
                                pending.addLast(primitive)
                                current = spine.arguments[0]
                            }
                            continue
                        }
                        is LymTerm.Proj -> {
                            pending.addLast(HeadFrame.Projection(value, activeUnfolding))
                            current = value.target
                            continue
                        }
                        else -> {
                            val reduction = reduceAtomicHead(value, activeUnfolding)
                            if (reduction != null) {
                                if (pending.isNotEmpty()) pending.addLast(HeadFrame.Memo(current, activeUnfolding))
                                current = reduction.term
                                activeUnfolding = reduction.unfolding
                                continue
                            }
                            if (value is LymTerm.Const && pending.isNotEmpty()) {
                                completedHeads.store(value, activeUnfolding, value)
                            }
                            completed = value
                        }
                    }
                }
            }
            if (pending.isEmpty()) return completed
            val frame = pending.removeLast()
            val head = completed
            completed = null
            activeUnfolding = frame.unfolding
            val reduction = when (frame) {
                is HeadFrame.Memo -> {
                    completedHeads.store(frame.original, frame.unfolding, head)
                    completed = head
                    continue
                }
                is HeadFrame.Application -> {
                    val arguments = frame.spine.arguments
                    if (head is LymTerm.Lam && frame.consumed < arguments.size) {
                        // Application arguments are outside the entire lambda chain.
                        // Substitute together until the next body needs head reduction.
                        var body = head.body
                        var consumed = frame.consumed + 1
                        while (body is LymTerm.Lam && consumed < arguments.size) {
                            body = body.body
                            consumed++
                        }
                        pending.addLast(frame.copy(consumed = consumed))
                        current = instantiateHeadBody(body, arguments, frame.consumed, consumed)
                        continue
                    }
                    if (frame.consumed > 0) {
                        var applied: LymTerm = head
                        for (index in frame.consumed until arguments.size) applied = applied.app(arguments[index])
                        HeadReduction(applied, frame.unfolding)
                    } else if (!head.sameStructure(frame.spine.head)) {
                        HeadReduction(head.apps(frame.spine.arguments), frame.unfolding)
                    } else {
                        val quotient = environment.quotientPrimitives
                        if (quotient != null && head is LymTerm.Const && head.name == quotient.lift.name && head.levels.size == 2 &&
                            arguments.size >= CoreQuotientPrimitives.liftArity &&
                            lookupDeclaration(head.name) === quotient.lift &&
                            lookupDeclaration(quotient.make.name) === quotient.make
                        ) {
                            pending.addLast(HeadFrame.QuotientLift(frame.original, arguments, quotient, frame.unfolding))
                            current = arguments[CoreQuotientPrimitives.liftTarget]
                            continue
                        }
                        val compact = compactConstructor(head, arguments)
                        if (compact != null) {
                            HeadReduction(compact, frame.unfolding)
                        } else {
                            val recursor = (head as? LymTerm.Const)?.let { environment.lookupRecursorByName(it.name) }
                            if (recursor != null) {
                                if (head.levels.size != recursor.universeParameters.size) {
                                    throw recursorUniverseArityMismatch(recursor, head.levels.size)
                                }
                                if (frame.spine.arguments.size >= recursor.fixedArgumentCount) {
                                    pending.addLast(HeadFrame.Recursor(frame.original, head, frame.spine.arguments, recursor, frame.unfolding))
                                    current = frame.spine.arguments[recursor.targetArgumentOffset]
                                    continue
                                }
                            }
                            null
                        }
                    }
                }
                is HeadFrame.QuotientLift -> frame.quotient.representative(head)?.let { representative ->
                    val result = frame.arguments[CoreQuotientPrimitives.liftFunction].app(representative)
                    HeadReduction(result.apps(frame.arguments.drop(CoreQuotientPrimitives.liftArity)), frame.unfolding)
                }
                is HeadFrame.Recursor -> {
                    val target = recursorTargetSpine(head, frame.recursor)
                    val case = target.head.headConst()?.let(frame.recursor::constructorCaseIndex)
                    val proof = if (case == null) {
                        singletonProof(frame.head, frame.recursor, frame.arguments.size, frame.arguments::get)
                    } else null
                    LymInductionRecursion.reduceRecursorAfterTargetWhnf(
                        head = frame.head,
                        arguments = frame.arguments,
                        unfolding = frame.unfolding,
                        target = frame.arguments[frame.recursor.targetArgumentOffset],
                        targetWhnf = head,
                        targetSpine = proof?.applicationSpine() ?: target,
                        recursor = frame.recursor,
                    )
                }
                is HeadFrame.NatArithmetic -> {
                    val value = frame.naturals.concreteValue(head) { it }
                    if (value == null) {
                        var tail: LymTerm = head
                        var successors = frame.deferredSuccessors
                        if (head.maxLooseBVarIndex < 0) {
                            while (true) {
                                tail = frame.naturals.successorArgument(tail) ?: break
                                successors++
                            }
                        }
                        // A suspended closed calculation can sit under a constructor.
                        // A stuck arithmetic fallback already has a Nat recursor head;
                        // stepping under that head could expand its entire unary result.
                        if (successors > frame.deferredSuccessors && tail.headConst() != frame.naturals.recursor.recursorName) {
                            pending.addLast(frame.copy(deferredSuccessors = successors))
                            current = tail
                            continue
                        }
                        // Resume ordinary delta with the original arguments and caller guard.
                        pending.addLast(HeadFrame.Application(frame.original, frame.spine, frame.unfolding))
                        current = frame.spine.head
                        continue
                    }
                    val operand = if (frame.deferredSuccessors == 0L) value else value.add(BigInteger.valueOf(frame.deferredSuccessors))
                    val left = frame.left
                    if (left == null) {
                        pending.addLast(frame.copy(left = operand, deferredSuccessors = 0))
                        current = frame.spine.arguments[1]
                        continue
                    }
                    HeadReduction(frame.rule.compute(left, operand), frame.unfolding)
                }
                is HeadFrame.NativeOperation -> {
                    val result = if (frame.rule.takesBoolean) {
                        frame.rule.computeBooleanOperand(head)
                    } else {
                        val operand = frame.rule.operand(frame.operands.size, head, environment, ::whnfCore)
                        if (operand != null) {
                            frame.operands += operand
                            if (frame.operands.size < frame.rule.operandCount) {
                                pending.addLast(frame)
                                current = frame.spine.arguments[frame.operands.size]
                                continue
                            }
                        }
                        if (operand == null) null else frame.rule.compute(frame.operands, environment)
                    }
                    if (result == null) {
                        pending.addLast(HeadFrame.Application(frame.original, frame.spine, frame.unfolding))
                        current = frame.spine.head
                        continue
                    }
                    HeadReduction(result, frame.unfolding)
                }
                is HeadFrame.Projection -> HeadReduction(
                    projectionApplication(frame.original.copy(target = head)), frame.unfolding,
                )
            }
            if (reduction == null) {
                if (pending.isNotEmpty()) completedHeads.store(frame.original, frame.unfolding, frame.original)
                completed = frame.original
            } else {
                if (pending.isNotEmpty()) pending.addLast(HeadFrame.Memo(frame.original, frame.unfolding))
                current = reduction.term
                activeUnfolding = reduction.unfolding
            }
        }
    }

    /** One WHNF request. Terms under different unfolding guards have independent results. */
    private class GuardedHeads {
        private var unguarded: IdentityHashMap<LymTerm, LymTerm>? = null
        private var guarded: MutableMap<UnfoldingGuard, IdentityHashMap<LymTerm, LymTerm>>? = null

        fun lookup(term: LymTerm, guard: UnfoldingGuard): LymTerm? =
            if (guard === UnfoldingGuard.empty) unguarded?.get(term) else guarded?.get(guard)?.get(term)

        fun store(term: LymTerm, guard: UnfoldingGuard, value: LymTerm) {
            val terms = if (guard === UnfoldingGuard.empty) {
                unguarded ?: IdentityHashMap<LymTerm, LymTerm>(8).also { unguarded = it }
            } else {
                val groups = guarded ?: HashMap<UnfoldingGuard, IdentityHashMap<LymTerm, LymTerm>>(4).also { guarded = it }
                groups.getOrPut(guard) { IdentityHashMap(4) }
            }
            terms[term] = value
        }
    }

    /** Each let value sees only the preceding binders. Visiting the final body once keeps
     * independent uses of a shared continuation shared across consecutive beta and zeta steps. */
    private fun instantiateHeadBody(body: LymTerm, arguments: List<LymTerm>, start: Int, end: Int): LymTerm {
        if (body !is LymTerm.Let) return if (end == start + 1) instantiate(body, arguments[start])
            else body.substituteTelescope(arguments, start, end, transformBudget())
        val values = ArrayList(arguments.subList(start, end))
        val telescope = CoreTelescopeSubstitution(values)
        var result: LymTerm = body
        while (result is LymTerm.Let) {
            speculativeTransforms?.active()?.visitStep()
            values.add(telescope.apply(result.value, 0, values.size, transformBudget()))
            result = result.body
        }
        return telescope.apply(result, 0, values.size, transformBudget())
    }

    internal fun reduceHeadLets(term: LymTerm.Let): LymTerm =
        if (term.body is LymTerm.Let) instantiateHeadBody(term.body, listOf(term.value), 0, 1)
        else instantiate(term.body, term.value)

    private fun reduceAtomicHead(term: LymTerm, unfolding: UnfoldingGuard): HeadReduction? = when (term) {
        is LymTerm.Const -> {
            val declaration = lookupDeclaration(term.name)
                ?: throw CoreKernelException("unknown core declaration ${term.name}", missingDeclaration = term.name)
            if (declaration.value != null && declaration.transparency == CoreTransparency.TRANSPARENT && mayReduce(term.name)) {
                recordEquation(term.name)
                val entered = unfolding.enter(term.name)
                if (term.levels.size != declaration.universeParameters.size) {
                    throw CoreKernelException("constant ${term.name} expects ${declaration.universeParameters.size} universe argument(s), " +
                        "found ${term.levels.size}")
                }
                HeadReduction(instantiatedValues.substitute(term, declaration.universeParameters, declaration.value),
                    entered)
            } else null
        }
        is LymTerm.Let -> HeadReduction(reduceHeadLets(term), unfolding)
        else -> null
    }

    private fun defEqCore(context: CoreContext, left: LymTerm, right: LymTerm, checked: Boolean = false): Boolean {
        speculativeTransforms?.active()?.visitStep()
        if (left === right) {
            if (!checked) requireKnownConstantsForStructuralDefEq(left)
            return true
        }
        val cache = queriesFor(context)
        if (equalCompletedNormalForms(left, right)) return true
        val pair = ConversionPair(left, right)
        val state = cache.defEqState(pair)
        if (state != null) return state == LymDefEqState.EQUAL
        cache.startDefEq(pair)
        val cyclesBefore = recordEtaCycles
        return try {
            val result = defEqUncached(context, left, right, checked)
            // A negative result reached under restricted alignment or an active
            // eta guard is not an independent negative result for a later conversion.
            if (result || (!aligningApplications && recordEtaCycles == cyclesBefore)) {
                cache.rememberDefEq(pair, if (result) LymDefEqState.EQUAL else LymDefEqState.NOT_EQUAL)
            }
            result
        } finally {
            cache.finishDefEq(pair)
        }
    }

    private fun equalCompletedNormalForms(left: LymTerm, right: LymTerm): Boolean {
        // Reuse only completed context-independent normal forms from this environment.
        val leftNormal = completedNormalizationRoots[left] ?: completedNormalForms[left] ?: return false
        val rightNormal = completedNormalizationRoots[right] ?: completedNormalForms[right] ?: return false
        if (!leftNormal.sameStructure(rightNormal)) return false
        requireKnownConstantsForStructuralDefEq(leftNormal)
        return true
    }

    private fun defEqUncached(context: CoreContext, left: LymTerm, right: LymTerm, checked: Boolean): Boolean {
        val early = if (left is LymTerm.App && right is LymTerm.App) {
            if (left.sameStructure(right)) {
                if (!checked) requireKnownConstantsForStructuralDefEq(left)
                return true
            }
            compareBeforeHeadReduction(context, left, right, checked)
        } else null
        if (early == true) return true
        val leftWhnf = whnfCore(left)
        val rightWhnf = whnfCore(right)
        // A reducible head can discard a differing operand. For two unchanged
        // applications the failed spine comparison would repeat exactly the same work.
        if (early == false && leftWhnf === left && rightWhnf === right) return false
        if (leftWhnf.sameStructure(rightWhnf)) {
            if (!checked) requireKnownConstantsForStructuralDefEq(leftWhnf)
            return true
        }
        // Compare shared bindings before unfolding the definitions that consume them.
        if (leftWhnf is LymTerm.Lam && rightWhnf is LymTerm.Lam &&
            leftWhnf.sameStructure(rightWhnf, reduceLets = true)) {
            if (!checked) requireKnownConstantsForStructuralDefEq(leftWhnf)
            if (!checked) requireKnownConstantsForStructuralDefEq(rightWhnf)
            return true
        }
        val leftNat = (leftWhnf as? LymTerm.Literal)?.value as? CoreLiteral.NatValue
        val rightNat = (rightWhnf as? LymTerm.Literal)?.value as? CoreLiteral.NatValue
        if (leftNat != null || rightNat != null) {
            val naturals = requireNatPrimitives()
            return if (leftNat != null) leftNat.value == naturals.concreteValue(rightWhnf, ::whnfCore)
            else rightNat!!.value == naturals.concreteValue(leftWhnf, ::whnfCore)
        }
        val leftInt = (leftWhnf as? LymTerm.Literal)?.value as? CoreLiteral.IntValue
        val rightInt = (rightWhnf as? LymTerm.Literal)?.value as? CoreLiteral.IntValue
        if (leftInt != null || rightInt != null) {
            val integers = requireIntPrimitives()
            if (leftInt != null && rightInt != null) return leftInt == rightInt
            val literal = leftInt ?: checkNotNull(rightInt)
            val spine = (if (leftInt == null) leftWhnf else rightWhnf).applicationSpine()
            val head = spine.head as? LymTerm.Const ?: return false
            val field = spine.arguments.singleOrNull() ?: return false
            return integers.literalFromConstructor(head, field, ::whnfCore)?.value == literal
        }
        val leftScalar = (leftWhnf as? LymTerm.Literal)?.value as? CoreLiteral.ScalarValue
        val rightScalar = (rightWhnf as? LymTerm.Literal)?.value as? CoreLiteral.ScalarValue
        if (leftScalar != null || rightScalar != null) {
            val literal = leftScalar ?: checkNotNull(rightScalar)
            val other = if (leftScalar == null) leftWhnf else rightWhnf
            return literal == requireScalar(literal.scalarType).read(other, ::whnfCore)
        }
        val leftText = (leftWhnf as? LymTerm.Literal)?.value as? CoreLiteral.TextValue
        val rightText = (rightWhnf as? LymTerm.Literal)?.value as? CoreLiteral.TextValue
        if (leftText != null || rightText != null) {
            val text = requireTextPrimitives()
            return if (leftText != null) text.matches(leftText.value, rightWhnf, ::whnfCore)
            else text.matches(rightText!!.value, leftWhnf, ::whnfCore)
        }
        return when {
            leftWhnf is LymTerm.BVar && rightWhnf is LymTerm.BVar ->
                leftWhnf.index == rightWhnf.index
            leftWhnf is LymTerm.Sort && rightWhnf is LymTerm.Sort ->
                leftWhnf.level.equivalentTo(rightWhnf.level)
            leftWhnf is LymTerm.Const && rightWhnf is LymTerm.Const ->
                leftWhnf.name == rightWhnf.name && equivalentLevels(leftWhnf.levels, rightWhnf.levels)
            leftWhnf is LymTerm.App || rightWhnf is LymTerm.App ->
                defEqApplications(context, leftWhnf, rightWhnf, checked)
            leftWhnf is LymTerm.Pi && rightWhnf is LymTerm.Pi ->
                defEqCore(context, leftWhnf.domain, rightWhnf.domain, checked) &&
                    defEqCore(
                        extendForConversion(context, leftWhnf.nameHint, leftWhnf.domain),
                        leftWhnf.codomain,
                        rightWhnf.codomain, checked,
                    )
            leftWhnf is LymTerm.Lam && rightWhnf is LymTerm.Lam ->
                defEqCore(context, leftWhnf.domain, rightWhnf.domain, checked) &&
                    defEqCore(
                        extendForConversion(context, leftWhnf.nameHint, leftWhnf.domain),
                        leftWhnf.body,
                        rightWhnf.body, checked,
                    )
            leftWhnf is LymTerm.Let && rightWhnf is LymTerm.Let ->
                defEqCore(context, instantiate(leftWhnf.body, leftWhnf.value), instantiate(rightWhnf.body, rightWhnf.value), checked)
            leftWhnf is LymTerm.Literal && rightWhnf is LymTerm.Literal ->
                leftWhnf.value == rightWhnf.value
            leftWhnf is LymTerm.Proj && rightWhnf is LymTerm.Proj ->
                leftWhnf.structureName == rightWhnf.structureName &&
                    leftWhnf.fieldName == rightWhnf.fieldName &&
                    defEqCore(context, leftWhnf.target, rightWhnf.target, checked)
            else -> false
        }
    }

    private fun defEqApplications(context: CoreContext, left: LymTerm, right: LymTerm, checked: Boolean): Boolean {
        return defEqSpine(context, AlignedHead(left), AlignedHead(right), checked)
    }

    /** Null means that no common application spine was compared. */
    private fun compareBeforeHeadReduction(
        context: CoreContext, left: LymTerm.App, right: LymTerm.App, checked: Boolean,
    ): Boolean? {
        if (aligningApplications || !checked && !bothInferred(context, left, right)) return null
        if (checkedClosuresEqual(left, right)) return true
        val first = AlignedHead(left)
        val second = AlignedHead(right)
        first.inspect()
        second.inspect()
        if (first.arity != second.arity || !first.head.sameStructure(second.head) ||
            first.head !is LymTerm.Const && first.head !is LymTerm.BVar) return null
        // Congruence on a field accessor would compare entire receivers, including
        // fields the recursor discards. Let ordinary WHNF compute the two projections.
        val head = first.head
        if (head is LymTerm.Const && left.argument !== right.argument) {
            val body = unfoldableDefinition(head.name)?.value
            if (body != null && tryAlignment {
                    closureConversion.projectsFields(body, first.arity, left.argument, right.argument)
                }) return null
        }
        // A common neutral or definition has one declared telescope. Decide
        // proof irrelevance and eta on its original operands before delta
        // reduction could duplicate them in a large recursor.
        return defEqSpine(context, first, second, checkedApplications = true)
    }

    // Alignment is non-reentrant. Resolve declarations through the current environment
    // even after the kernel has installed more declarations or sealed a file.
    private val closureConversion = ClosureConversion(
        unfold = { reduceAtomicHead(it, UnfoldingGuard.empty)?.term },
        recursor = { environment.lookupRecursorByName(it) },
        proofParameter = ::declaredProofParameter,
        limit = APPLICATION_ALIGNMENT_LIMIT,
        projection = ::projectionApplication,
        charge = { speculativeTransforms?.active()?.visitStep() },
    )

    private fun checkedClosuresEqual(
        left: LymTerm, right: LymTerm, arguments: List<LymTerm> = emptyList(), start: Int = 0, end: Int = 0,
    ): Boolean = tryAlignment { closureConversion.equal(left, right, arguments, start, end) }

    private fun tryAlignment(compare: () -> Boolean): Boolean {
        val ownsBudget = speculativeTransforms?.active() == null
        aligningApplications = true
        return try {
            if (ownsBudget) withSpeculativeNormalizationLimit(APPLICATION_ALIGNMENT_LIMIT, APPLICATION_ALIGNMENT_LIMIT) {
                compare()
            } else compare()
        } catch (failure: CoreTransformBudgetExceeded) {
            if (!ownsBudget) throw failure
            false
        } catch (_: CoreKernelException) {
            false
        } finally {
            aligningApplications = false
        }
    }

    /** Singleton elimination accepts only structurally equal indices after head reduction. */
    private inner class SingletonIndexAlignment {
        private var remaining = APPLICATION_ALIGNMENT_LIMIT

        fun sameAfterHeadSteps(left: LymTerm, right: LymTerm): Boolean {
            var a = AlignedHead(left)
            var b = AlignedHead(right)
            repeat(12) {
                val nextA = unfold(a)
                val nextB = unfold(b)
                if (nextA == null && nextB == null) return false
                a = nextA ?: a
                b = nextB ?: b
                if (a.term.sameStructure(b.term)) return true
            }
            return false
        }

        private fun unfold(current: AlignedHead): AlignedHead? {
            if (current.arity >= 0) {
                remaining -= 3 * current.arity
            } else {
                var head = current.term
                var arity = 0
                while (head is LymTerm.App) {
                    if (remaining-- <= 0) return null
                    head = head.function
                    arity++
                }
                remaining -= 2 * arity
                current.rememberHead(head, arity)
            }
            val head = current.head
            if (remaining < 0 || head is LymTerm.Lam && current.arity == 0) return null
            val exposed = when (head) {
                is LymTerm.Lam -> HeadReduction(head, current.unfolding)
                is LymTerm.Let -> reduceAtomicHead(head, current.unfolding) ?: return null
                is LymTerm.Proj -> HeadReduction(projectionApplication(head), current.unfolding)
                is LymTerm.Const -> {
                    if (head.name in current.unfolding) return null
                    reduceAtomicHead(head, current.unfolding) ?: return selectAppliedConstructor(head, current)
                }
                else -> return null
            }
            val arguments = current.applicationSpine().arguments
            var body = exposed.term
            var consumed = 0
            while (body is LymTerm.Lam && consumed < arguments.size) {
                val start = consumed
                do {
                    if (remaining-- <= 0) return null
                    body = (body as LymTerm.Lam).body
                    consumed++
                } while (body is LymTerm.Lam && consumed < arguments.size)
                body = body.substituteTelescope(arguments,start,consumed,transformBudget())
            }
            return AlignedHead(body.apps(arguments.subList(consumed, arguments.size)), exposed.unfolding)
        }

        // A continuation can consume a known packet through an ordinary recursor or field accessor.
        // Select from an already exposed constructor without normalizing its fields or an open guard.
        private fun selectAppliedConstructor(head: LymTerm.Const, application: AlignedHead): AlignedHead? {
            val recursor = environment.lookupRecursorByName(head.name) ?: return null
            if (head.levels.size != recursor.universeParameters.size || application.arity < recursor.fixedArgumentCount) return null
            val arguments = application.applicationSpine().arguments
            val target = arguments[recursor.targetArgumentOffset]
            val constructor = recursorTargetSpine(target, recursor)
            return LymInductionRecursion.reduceRecursorAfterTargetWhnf(head, arguments, application.unfolding, target, target, constructor, recursor)
                ?.let { AlignedHead(it.term, it.unfolding) }
        }
    }

    private class AlignedHead(val term: LymTerm, val unfolding: UnfoldingGuard = UnfoldingGuard.empty) {
        var head = term
            private set
        var arity = if (term is LymTerm.App) -1 else 0
            private set
        private var spine: LymTermSpine? = null

        fun rememberHead(head: LymTerm, arity: Int) {
            this.head = head
            this.arity = arity
        }

        fun inspect() {
            if (arity >= 0) return
            var head = term
            var arity = 0
            while (head is LymTerm.App) {
                head = head.function
                arity++
            }
            rememberHead(head, arity)
        }

        fun applicationSpine(): LymTermSpine {
            inspect()
            return spine ?: term.applicationSpine(head, arity).also { spine = it }
        }

    }

    private fun defEqSpine(
        context: CoreContext, left: AlignedHead, right: AlignedHead, checkedApplications: Boolean,
    ): Boolean {
        left.inspect()
        right.inspect()
        if (left.arity != right.arity || !defEqCore(context, left.head, right.head, checkedApplications)) return false
        if (left.arity == 0) return true
        val leftSpine = left.applicationSpine()
        val rightSpine = right.applicationSpine()
        // The heads and preceding arguments are convertible. Thus two checked
        // operands have definitionally equal domains even in a dependent telescope.
        val checkedTelescope = checkedApplications || bothInferred(context, left.term, right.term)
        var telescope: ApplicationTelescope? = null
        for (index in 0 until leftSpine.arity) {
            val first = leftSpine[index]
            val second = rightSpine[index]
            if (checkedTelescope && (first.sameStructure(second) || declaredProofParameter(left.head, index))) continue
            val domains = telescope ?: ApplicationTelescope(leftSpine, inferCore(context, left.head)).also { telescope = it }
            if (!domains.advanceTo(index)) return false
            val domain = domains.domain()
            if (!checkedTelescope) {
                if (defEqCore(context, first, second)) continue
                checkCore(context, first, domain)
                checkCore(context, second, domain)
            }
            if (!isDefEqTypedCore(context, domain, first, second)) return false
        }
        return true
    }

    /** Record which universe arguments must be zero for this domain to be in Prop. */
    private class ParameterSort(universes: List<Int>, level: CoreLevel) {
        private val required = when {
            level.isAlwaysZero -> emptyList()
            level is CoreLevel.Fixed || level is CoreLevel.Succ -> null
            level is CoreLevel.Param -> listOf(universes.indexOf(level.id))
            else -> level.parametersRequiredForZero()?.let { ids ->
                universes.indices.filter { universes[it] in ids }.takeIf { it.size == ids.size }
            }
        }

        fun isProofAt(levels: List<CoreLevel>): Boolean {
            val positions = required ?: return false
            for (index in positions.indices) if (levels.getOrNull(positions[index])?.isAlwaysZero != true) return false
            return true
        }
    }

    private val declaredParameterSorts = mutableMapOf<LName, MutableList<ParameterSort?>>()

    /** A domain known to be in Prop in the instantiated telescope stays in Prop after term substitution. */
    private fun declaredProofParameter(head: LymTerm, index: Int): Boolean {
        val constant = head as? LymTerm.Const ?: return false
        if (provisionalDeclarations.isNotEmpty()) return false
        val telescope = declaredParameterSorts.getOrPut(constant.name) { mutableListOf() }
        val sort = telescope.getOrNull(index) ?: run {
            val declaration = environment.lookup(constant.name) ?: return false
            var scope = CoreContext.empty
            var type = declaration.type
            repeat(index) {
                val binder = type as? LymTerm.Pi ?: return false
                scope = extendForConversion(scope, binder.nameHint, binder.domain)
                type = binder.codomain
            }
            val binder = type as? LymTerm.Pi ?: return false
            val inferred = whnfCore(inferCore(scope, binder.domain)) as? LymTerm.Sort ?: return false
            val entry = ParameterSort(declaration.universeParameters, inferred.level)
            while (telescope.size <= index) telescope.add(null)
            telescope[index] = entry
            entry
        }
        return sort.isProofAt(constant.levels)
    }

    private fun canReuseCheckedTheoremQueries(): Boolean = provisionalDeclarations.isEmpty() &&
        speculativeTransforms?.active() == null && unfoldingTrace?.active() == null

    private fun resetAfterCheckedTheorem() {
        // Adding a fresh opaque theorem changes no earlier typing judgement or rule.
        // Keep inferred types in their original scopes. Raw reduction and failed
        // comparisons can depend on absent names and must be run again.
        removeReclaimedContexts()
        for (queries in contextCaches.values) queries.clearComparisons()
        clearReductionCaches()
        completedHeads.clear()
    }

    private fun clearConversionCaches() {
        // Only a head that never consulted a transparent body or native rule survives a change
        // of scope. Structural name checks and universe substitution depend on the environment alone.
        contextCaches.clear()
        declaredParameterSorts.clear()
        conversionScopes.fill(null)
        recentQueries = null
        while (reclaimedContexts.poll() != null) { }
        clearReductionCaches()
        completedClosedApplicationTypes.clear()
    }

    private fun clearReductionCaches() {
        conversionScope = Any()
        reducedApplications.clear()
        completedNormalForms.clear()
        completedNormalizationRoots.clear()
    }

    private fun clearKernelCaches() {
        clearConversionCaches()
        completedHeads.clear()
        checkedStructuralConstants.clear()
        instantiatedTypes.clear()
        instantiatedValues.clear()
    }

    // Re-entering the same binder should recover the typing already done in that scope.
    private val conversionScopes = arrayOfNulls<WeakReference<CoreContext>>(128)

    private fun extendForConversion(parent: CoreContext, name: String?, domain: LymTerm): CoreContext {
        val slot = (31 * System.identityHashCode(parent) + System.identityHashCode(domain)) and (conversionScopes.size - 1)
        val existing = conversionScopes[slot]?.get()
        val binding = existing?.lookup(0)
        if (existing?.parent === parent && binding?.type === domain && binding.nameHint == name?.takeIf(String::isNotEmpty)) {
            return existing
        }
        return parent.extend(name, domain).also { conversionScopes[slot] = WeakReference(it) }
    }

    private fun queriesFor(context: CoreContext): ContextQueries {
        removeReclaimedContexts()
        recentQueries?.let { if (it.key.refersTo(context)) return it }

        // Only keys installed in the map need weak-reference registration.
        contextProbe.context = context
        val cached = try {
            contextCaches[contextProbe]
        } finally {
            contextProbe.context = null
        }
        val queries = cached ?: ContextQueries(ContextKey(context, reclaimedContexts)).also {
            contextCaches[it.key] = it
        }
        recentQueries = queries
        Reference.reachabilityFence(context)
        return queries
    }

    private fun removeReclaimedContexts() {
        while (true) {
            val reclaimed = reclaimedContexts.poll() as ContextKey? ?: return
            contextCaches.remove(reclaimed)
        }
    }

    private sealed interface ContextLookupKey {
        fun hasContext(context: CoreContext): Boolean
    }

    private class ContextLookup : ContextLookupKey {
        var context: CoreContext? = null

        override fun hasContext(context: CoreContext): Boolean = this.context === context
        override fun hashCode(): Int = System.identityHashCode(context)
        override fun equals(other: Any?): Boolean = this === other ||
            (other is ContextLookupKey && context?.let(other::hasContext) == true)
    }

    private class ContextKey(value: CoreContext, queue: ReferenceQueue<CoreContext>) :
        WeakReference<CoreContext>(value, queue), ContextLookupKey {
        private val hash = System.identityHashCode(value)

        override fun hasContext(context: CoreContext): Boolean = refersTo(context)
        override fun hashCode(): Int = hash
        override fun equals(other: Any?): Boolean = this === other ||
            (other is ContextLookupKey && get()?.let(other::hasContext) == true)
    }

    private class ConstantScan {
        val pending = ArrayDeque<LymTerm>(8)
        val seen = IdentityHashMap<LymTerm, Unit>(8)
    }

    private inline fun <T> withConstantScan(block: (ArrayDeque<LymTerm>, IdentityHashMap<LymTerm, Unit>) -> T): T {
        val scan = spareConstantScan ?: ConstantScan()
        spareConstantScan = null
        return try {
            block(scan.pending, scan.seen)
        } finally {
            // Keep small arrays and avoid carrying a large table into short scans.
            if (scan.seen.size <= 64) {
                scan.pending.clear()
                scan.seen.clear()
                spareConstantScan = scan
            }
        }
    }

    private fun requireKnownConstantsForStructuralDefEq(term: LymTerm) {
        if (term is LymTerm.Const) {
            requireKnownConstantForStructuralDefEq(term)
            return
        }
        if (term is LymTerm.Literal) inferLit(term)
        if (term.childCount == 0 || checkedStructuralConstants[term] != null) return

        withConstantScan { pending, seen ->
            pending.addLast(term)
            while (pending.isNotEmpty()) {
                val current = pending.removeLast()
                if (checkedStructuralConstants[current] != null || seen.put(current, Unit) != null) continue
                if (current is LymTerm.Proj) {
                    pending.addLast(projectionApplication(current))
                    continue
                }
                if (current is LymTerm.Const) {
                    requireKnownConstantForStructuralDefEq(current)
                }
                if (current is LymTerm.Literal) inferLit(current)
                for (index in current.childCount - 1 downTo 0) pending.addLast(current.childAt(index)!!)
            }
            // Publish only after the whole scan succeeds. The environment and any
            // provisional declarations are the same for every visited subtree.
            for (checked in seen.keys) {
                if (checked.childCount != 0) checkedStructuralConstants.store(checked, Unit)
            }
            checkedStructuralConstants.store(term, Unit)
        }
    }

    private fun requireKnownConstantForStructuralDefEq(term: LymTerm.Const) {
        val declaration = lookupDeclaration(term.name)
            ?: throw CoreKernelException("unknown core declaration ${term.name}", missingDeclaration = term.name)
        if (declaration.value != null && declaration.transparency == CoreTransparency.TRANSPARENT &&
            term.levels.size != declaration.universeParameters.size) {
            throw CoreKernelException(universeArityMismatchMessage(declaration, term.levels.size))
        }
    }

    private fun universeArityMismatch(declaration: LDeclaration, found: Int): CoreKernelException {
        val recursor = environment.lookupRecursorByName(declaration.name)
        return if (recursor != null) {
            recursorUniverseArityMismatch(recursor, found)
        } else {
            CoreKernelException(universeArityMismatchMessage(declaration, found))
        }
    }

    private fun universeArityMismatchMessage(declaration: LDeclaration, found: Int): String =
        "constant ${declaration.name} expects ${declaration.universeParameters.size} universe argument(s), " +
            "found $found; declared universe parameters ${declaration.universeParameters.renderUniverseParameterList()}; " +
            "origin=${declaration.origin} kind=${declaration.kind}"

    private fun recursorUniverseArityMismatch(recursor: CoreRecursor, found: Int): CoreKernelException =
        CoreKernelException(
            "recursor ${recursor.recursorName} expects ${recursor.universeParameters.size} universe argument(s), " +
                "found $found; declared universe parameters ${recursor.universeParameters.renderUniverseParameterList()}; " +
                "inductive ${recursor.inductiveName}; motivePolicy ${recursor.motivePolicy}",
        )

    private fun recursorArgumentCheckFailure(
        error: CoreKernelException,
        recursor: CoreRecursor?,
        argumentIndex: Int,
    ): CoreKernelException {
        val role = recursor?.argumentDiagnosticRole(argumentIndex) ?: return error
        return CoreKernelException(
            "recursor ${recursor.recursorName} for inductive ${recursor.inductiveName} " +
                "with motivePolicy ${recursor.motivePolicy} while checking $role: ${error.message}",
        )
    }

    private fun CoreRecursor.argumentDiagnosticRole(argumentIndex: Int): String? =
        when (argumentIndex) {
            in motiveArgumentOffset until caseArgumentOffset -> {
                val motiveIndex = argumentIndex - motiveArgumentOffset
                val inductive = blockInductiveNames.getOrNull(motiveIndex)?.value ?: "#${motiveIndex + 1}"
                "motive argument ${motiveIndex + 1} ($inductive)"
            }
            in caseArgumentOffset until indexArgumentOffset -> {
                val caseIndex = argumentIndex - caseArgumentOffset
                val constructorName = constructorCases.getOrNull(caseIndex)?.constructorName?.value ?: "#${caseIndex + 1}"
                "case argument ${caseIndex + 1} ($constructorName)"
            }
            else -> null
        }

    private inline fun <T> withProvisionalDeclarations(
        declarations: Map<LName, LDeclaration>,
        block: () -> T,
    ): T {
        if (declarations.isEmpty()) return block()
        val previousDeclarations = provisionalDeclarations
        clearKernelCaches()
        provisionalDeclarations = LinkedHashMap<LName, LDeclaration>(
            previousDeclarations.size + declarations.size,
        ).also {
            it.putAll(previousDeclarations)
            it.putAll(declarations)
        }
        return try {
            block()
        } finally {
            provisionalDeclarations = previousDeclarations
            clearKernelCaches()
        }
    }

    // Universe substitution of a declaration is independent of the local binder context.
    // A fresh declaration preserves existing instances. Scope changes that can replace a declaration clear them.
    private class UniverseInstantiationCache {
        private val recent = object : LinkedHashMap<LymTerm.Const, LymTerm>(16, 0.75f, true) {
            override fun removeEldestEntry(eldest: MutableMap.MutableEntry<LymTerm.Const, LymTerm>?): Boolean = size > 128
        }

        fun substitute(constant: LymTerm.Const, parameters: List<Int>, term: LymTerm): LymTerm {
            if (parameters.isEmpty() || term.maxUniverseParameterId < 0) return term
            return recent.getOrPut(constant) { term.substituteLevelParams(parameters, constant.levels) }
        }

        fun clear() = recent.clear()
    }

    /** Completed context-independent queries, discarded whenever lookup can change. */
    private class RecentTerms<T : Any>(private val generationSize: Int) {
        private var current: IdentityHashMap<LymTerm, T>? = null
        private var previous: IdentityHashMap<LymTerm, T>? = null

        operator fun get(term: LymTerm): T? = current?.get(term) ?: previous?.get(term)

        fun store(term: LymTerm, value: T) {
            // Most binder scopes only see a handful of terms. A full generation still
            // reuses its grown backing table when the next generation rotates.
            var entries = current ?: IdentityHashMap<LymTerm, T>(4).also { current = it }
            if (entries.size >= generationSize) {
                val next = previous?.also { it.clear() } ?: IdentityHashMap()
                previous = entries
                current = next
                entries = next
            }
            entries[term] = value
        }

        fun clear() {
            current?.clear()
            previous?.clear()
        }
    }

    private class ContextQueries(val key: ContextKey) {
        var validated = false
        private var infer: RecentTerms<LymTerm>? = null
        private var activeDefEq: HashSet<ConversionPair>? = null
        private var recentDefEq: LinkedHashMap<ConversionPair, LymDefEqState>? = null

        fun infer(term: LymTerm): LymTerm? =
            infer?.get(term)

        fun putInfer(term: LymTerm, type: LymTerm) {
            val cache = infer ?: RecentTerms<LymTerm>(4096).also {
                infer = it
            }
            cache.store(term, type)
        }

        fun clearComparisons() {
            activeDefEq = null
            recentDefEq = null
        }

        fun defEqState(pair: ConversionPair): LymDefEqState? {
            if (activeDefEq?.contains(pair) == true) return LymDefEqState.VISITING
            return recentDefEq?.get(pair)
        }

        fun startDefEq(pair: ConversionPair) {
            val active = activeDefEq ?: HashSet<ConversionPair>(4).also { activeDefEq = it }
            active += pair
        }

        fun finishDefEq(pair: ConversionPair) {
            activeDefEq?.remove(pair)
        }

        fun rememberDefEq(pair: ConversionPair, state: LymDefEqState) {
            // Evict only completed comparisons. Active pairs still protect the
            // current conversion from revisiting a pair in either orientation.
            val recent = recentDefEq ?: object : LinkedHashMap<ConversionPair, LymDefEqState>(4, 0.75f, true) {
                override fun removeEldestEntry(eldest: MutableMap.MutableEntry<ConversionPair, LymDefEqState>?): Boolean =
                    size > 1024
            }.also { recentDefEq = it }
            recent[pair] = state
        }
    }

    private class ConversionPair(private val left: LymTerm, private val right: LymTerm) {
        override fun hashCode(): Int = System.identityHashCode(left) xor System.identityHashCode(right)
        override fun equals(other: Any?): Boolean = other is ConversionPair &&
            (left === other.left && right === other.right || left === other.right && right === other.left)
    }
}
