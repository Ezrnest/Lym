package lymc.elab

import java.util.HexFormat
import lymc.core.LName
import lymc.core.LymEnvironment
import lymc.frontend.CallableSignatureScope
import lymc.frontend.SourceOperatorMetadata
import lymc.frontend.SourceOperators
import lymc.frontend.SourceShape
import lymc.frontend.afterGroups
import lymc.frontend.groupWidths
import lymc.frontend.SourceSpan
import lymc.frontend.ast.*
import lymc.frontend.ordinaryCallableSpelling
import lymc.frontend.sourceCallableSignature
import lymc.signature.CallableSignature
import lymc.sir.NominalMemberKind

/** A lexically resolved name whose declaration has not yet been checked in this package transaction. */
class LogicPendingDeclaration(val dependency: LName, span: SourceSpan) :
    LogicDiagnostic(span, "logical declaration '$dependency' is not installed yet")

enum class ReceiverMemberKind {
    NOMINAL_METHOD, EXTENSION_FUNCTION, EXTENSION_PROPERTY,
    DERIVED_FUNCTION, DERIVED_PROPERTY, DERIVED_THEOREM, NOMINAL_PROPERTY,
}

data class ReceiverMember(
    val arity: Int, val kind: ReceiverMemberKind, val nominalKind: NominalMemberKind = NominalMemberKind.FINAL,
) {
    val derived get() = kind == ReceiverMemberKind.DERIVED_FUNCTION || kind == ReceiverMemberKind.DERIVED_PROPERTY ||
        kind == ReceiverMemberKind.DERIVED_THEOREM
    val nominal get() = kind == ReceiverMemberKind.NOMINAL_METHOD || kind == ReceiverMemberKind.NOMINAL_PROPERTY
    val property get() = kind == ReceiverMemberKind.EXTENSION_PROPERTY || kind == ReceiverMemberKind.DERIVED_PROPERTY ||
        kind == ReceiverMemberKind.NOMINAL_PROPERTY
}

/** Separate the source namespaces even if a token, member and lexical name are spelled alike. */
sealed interface BindingQuery {
    val spelling: String

    data class Direct(override val spelling: String) : BindingQuery
    data class Operator(override val spelling: String) : BindingQuery
    data class Decisions(override val spelling: String) : BindingQuery
    data class Instances(val source: LName, val target: LName) : BindingQuery {
        override val spelling: String get() = source.value
    }
    data class Receiver(override val spelling: String, val arity: Int, val property: Boolean) : BindingQuery {
        internal fun candidates(
            names: Map<String, List<LogicNameBinding>>, environment: LymEnvironment,
            callable: (LName) -> CallableSignature?,
        ): List<LogicNameBinding> = names[spelling].orEmpty().filter {
            it.member?.nominalKind?.virtual != true && it.acceptsMemberArity(arity, property, environment, callable)
        }
    }
}

internal fun LogicNameBinding.acceptsMemberArity(
    arity: Int, property: Boolean, environment: LymEnvironment, callable: (LName) -> CallableSignature?,
): Boolean {
    val target = member ?: return false
    if (target.property != property) return false
    if (target.arity == arity) return true
    if (property || arity !in 0 until target.arity) return false
    val signature = callable(name) ?: return environment.lookup(name) == null
    return arity == target.arity - signature.contextParameters.size
}

/** Source distinctions that cannot be recovered from a checked term's type. */
sealed interface DeclarationShape {
    data class Function(
        val type: SourceShape.Function, val groupCount: Int = 1, val instance: BindingQuery.Instances? = null,
        val decision: LName? = null,
    ) : DeclarationShape {
        val parameterGroups = if (groupCount == 1) emptyList() else type.groupWidths().take(groupCount)
        val resultGroups = type.afterGroups(groupCount).groupWidths()
    }
    data class Alias(val type: SourceShape) : DeclarationShape
    data class Value(val type: SourceShape) : DeclarationShape
    data object Parent : DeclarationShape
    data class Decision(val relation: LName) : DeclarationShape
    data class Outputs(val positions: Set<Int>) : DeclarationShape
}

interface ShapedSymbol {
    val sourceShape: DeclarationShape?
    val instance: BindingQuery.Instances? get() = (sourceShape as? DeclarationShape.Function)?.instance
    val memberDecision: LName? get() = when (val shape = sourceShape) {
        is DeclarationShape.Decision -> shape.relation
        is DeclarationShape.Function -> shape.decision
        else -> null
    }
    val functionShape: SourceShape.Function? get() = (sourceShape as? DeclarationShape.Function)?.type
    val aliasShape: SourceShape? get() = (sourceShape as? DeclarationShape.Alias)?.type
    val valueShape: SourceShape? get() = (sourceShape as? DeclarationShape.Value)?.type
    val parameterGroupSizes: List<Int> get() = (sourceShape as? DeclarationShape.Function)?.parameterGroups.orEmpty()
    val resultParameterGroups: List<Int> get() = (sourceShape as? DeclarationShape.Function)?.resultGroups.orEmpty()
}

data class LogicNameBinding(
    val name: LName,
    val member: ReceiverMember? = null,
    val receiverLookup: Boolean = member != null && !member.derived,
    val operatorName: String? = null,
    val parameterNames: List<String>? = null,
    val checkedFamilyMemberOf: LName? = null,
    override val sourceShape: DeclarationShape? = null,
    val finalRequirementNames: List<String?> = emptyList(),
    val effectGroupWorker: Boolean = false,
    /** Public builders follow their source through imports without bringing their spellings into scope. */
    val attached: List<LogicNameBinding> = emptyList(),
    val customOperator: SourceOperatorMetadata? = null,
) : ShapedSymbol

data class LogicSymbol(
    val spelling: String,
    val name: LName,
    val visibility: Visibility,
    val implicitParameters: Int = 0,
    val primaryConstructor: Boolean = false,
    val member: ReceiverMember? = null,
    val operatorName: String? = null,
    val parameterNames: List<String>? = null,
    val checkedFamilyMemberOf: LName? = null,
    override val sourceShape: DeclarationShape? = null,
    val finalRequirementNames: List<String?> = emptyList(),
    val effectGroupWorker: Boolean = false,
    val customOperator: SourceOperatorMetadata? = null,
) : ShapedSymbol {
    fun toNameBinding() = LogicNameBinding(name, member, operatorName = operatorName,
        parameterNames = parameterNames, checkedFamilyMemberOf = checkedFamilyMemberOf,
        sourceShape = sourceShape, finalRequirementNames = finalRequirementNames,
        effectGroupWorker = effectGroupWorker, customOperator = customOperator)

    val sourceSpelling: String get() = when (member?.kind) {
        ReceiverMemberKind.EXTENSION_FUNCTION, ReceiverMemberKind.EXTENSION_PROPERTY -> spelling.substringBefore("\$overload")
        null -> if ('$' in spelling) spelling.replace(ordinaryOverloadSuffix, "") else spelling
        else -> spelling
    }

    /** One installed function has both a receiver-qualified spelling and a direct call spelling. */
    val sourceSpellings: List<String> get() {
        val source = sourceSpelling
        return if (member?.kind == ReceiverMemberKind.EXTENSION_FUNCTION) listOf(source, source.substringAfterLast('.'))
        else listOf(source)
    }
}

private val ordinaryOverloadSuffix = Regex("\\\$overload[0-9a-f]{64}$")

/** Display the qualified source spelling without confusing it with the installed identity. */
fun LName.sourceDeclarationSpelling(): String =
    if ('$' in value) value.replace(ordinaryOverloadSuffix, "") else value

internal fun List<LogicNameBinding>.isOrdinaryOverloadFamily(): Boolean {
    if (size < 2) return false
    val owner = firstOrNull { it.member == null }?.name?.sourceDeclarationSpelling() ?: return false
    return all {
        val source = it.name.sourceDeclarationSpelling()
        it.name.value != source && when (it.member?.kind) {
            null -> source == owner
            ReceiverMemberKind.EXTENSION_FUNCTION -> {
                val receiver = source.substringBeforeLast('.')
                receiver.substringBeforeLast('.', "") == owner.substringBeforeLast('.', "") &&
                    source.substringAfterLast('.') == owner.substringAfterLast('.')
            }
            else -> false
        }
    }
}

/** Qualifying a lexical binding never creates a second receiver spelling. */
fun bindLogicNames(packageName: String?, symbols: List<LogicSymbol>): Map<String, List<LogicNameBinding>> {
    val bindings = linkedMapOf<String, MutableList<LogicNameBinding>>()
    for (symbol in symbols) {
        val binding = symbol.toNameBinding()
        for (spelling in symbol.sourceSpellings) {
            bindings.getOrPut(spelling, ::mutableListOf).add(binding)
            if (packageName != null) {
                bindings.getOrPut("$packageName.$spelling", ::mutableListOf).add(binding.copy(receiverLookup = false))
            }
        }
    }
    return bindings.mapValues { it.value.distinct() }
}

/** Files from different roots may share a package and a filename. Only those
 * collisions need a discriminator. Never use discovery order: a lookup can
 * start the very same package at a different file. */
class LogicDeclarationNames(private val packageName: String?, origins: Collection<String>) {
    private val privatePrefixes = buildMap {
        val directory = packageName?.let { it.replace('.', '/') + "/" }.orEmpty()
        val files = origins.distinct().associateWith { it.substringAfterLast('/').substringAfterLast('\\') }
        for (group in files.entries.groupBy { it.value }.values) {
            for ((index, entry) in group.sortedBy { it.key }.withIndex()) {
                // A zero byte cannot occur in a filename. The delimiter is encoded
                // along with the rest of the logical file identity, never as a path.
                val slot = if (group.size == 1) "" else "$index\u0000"
                val file = directory + slot + entry.value
                put(entry.key, "\$private" + HexFormat.of().formatHex(file.toByteArray(Charsets.UTF_8)))
            }
        }
    }

    fun name(sourcePath: String?, spelling: String, visibility: Visibility): LName = LName(buildList {
        packageName?.let(::add)
        if (visibility == Visibility.PRIVATE) add(privatePrefixes.getValue(requireNotNull(sourcePath)))
        add(spelling)
    }.joinToString("."))
}

/** Single-file binding, including the compiler's references to Prelude sources. */
fun logicDeclarationName(packageName: String?, sourcePath: String?, spelling: String, visibility: Visibility): LName =
    LogicDeclarationNames(packageName, listOfNotNull(sourcePath)).name(sourcePath, spelling, visibility)

internal fun nominalMethodDeclaration(owner: ClassDecl, method: ClassMethod, universes: List<LevelAst>? = null): FunDecl {
    val function = method.declaration
    val base = TypeAst.Name(listOf(owner.name), method.span)
    val arguments = owner.typeParams.map { TypeAst.Name(listOf(it.name), it.span) }
    val receiverType = if (arguments.isEmpty() && universes == null) base else TypeAst.App(base, arguments, method.span, universes)
    val receiver = Param("this", receiverType, false, method.span)
    return function.copy(name = "${owner.name}.${method.name}", typeParams = owner.typeParams + function.typeParams,
        params = listOf(receiver) + function.params,
        maintainsClassInvariant = owner.members.any { it is ClassFieldInitializer && it.invariant },
        parameterGroupSizes = function.parameterGroupSizes.mapIndexed { i, size -> if (i == 0) size + 1 else size },
        visibility = minOf(owner.visibility, function.visibility))
}

fun ClassMethod.nominalKind(): NominalMemberKind = when {
    isOpen && isOverride -> NominalMemberKind.OPEN_OVERRIDE
    isOpen -> NominalMemberKind.OPEN
    isOverride -> NominalMemberKind.OVERRIDE
    else -> NominalMemberKind.FINAL
}

/** Private declarations are grouped by their file owner, shared declarations by package. */
fun logicSymbolsByDeclaration(
    programs: List<Program>, scope: CallableSignatureScope = CallableSignatureScope(programs),
): Map<Program, List<List<LogicSymbol>>> {
    val first = mutableMapOf<LName, LogicSymbol>()
    val assigned = mutableSetOf<LName>()
    val owners = programs.groupBy { it.packageName }.mapValues { (pkg, files) ->
        LogicDeclarationNames(pkg, files.mapNotNull { it.sourcePath })
    }
    val records by lazy(LazyThreadSafetyMode.NONE) {
        programs.groupBy { it.packageName }.mapValues { (pkg, files) ->
            files.flatMap { it.declarations }.filterIsInstance<FormalInterfaceDecl>()
                .filter { it.visibility == Visibility.PUBLIC && !it.reference }
                .mapTo(hashSetOf()) { LName(if (pkg.isNullOrEmpty()) it.name else "$pkg.${it.name}") }
        }
    }
    return programs.associateWith { program ->
        val names = owners.getValue(program.packageName)
        program.declarations.map { declaration ->
            declarationSymbols(program, declaration, scope, names) { root, symbol ->
                symbol.instance?.let { attachment ->
                    if (attachment.source !in records.getValue(program.packageName)) {
                        throw LogicDiagnostic(root.span, "instance source must be a public record defined in this package")
                    }
                }
                // Compare the signature seen by a direct call, including an explicit receiver as slot zero.
                val direct = when {
                    root !is FunDecl -> null
                    symbol.member?.kind == ReceiverMemberKind.EXTENSION_FUNCTION -> {
                        val signature = sourceCallableSignature(root.typeParams, root.params,
                            owner = program.packageName, references = scope.references(program))
                        names.name(program.sourcePath,
                            "${root.extensionMemberName}\$overload$signature", root.visibility)
                    }
                    root.name != symbol.spelling -> symbol.name
                    else -> null
                }
                val key = direct?.let { LName(it.sourceDeclarationSpelling()) } ?: symbol.name
                val prior = first.putIfAbsent(key, symbol)
                if (prior != null && (direct != null) != (prior.name != key)) {
                    throw LogicDiagnostic(root.span, "ordinary function '$key' conflicts with another declaration")
                }
                if (direct != null && !assigned.add(direct)) {
                    throw LogicDiagnostic(root.span, "duplicate callable signature for '${symbol.sourceSpellings.last()}'")
                }
            }
        }
    }
}

private fun FunDecl.customOperator(): SourceOperatorMetadata? =
    operatorSpec?.let(SourceOperators::syntaxMetadataForSpec)?.takeUnless { it.isBuiltin }

private fun FunDecl.operatorName(): String? {
    if (FunModifier.OPERATOR !in modifiers) return null
    val arity = operatorOperandPositions().size
    return SourceOperators.forDeclaration(name, arity, span, operatorSpec)?.canonicalName
        ?: throw LogicDiagnostic(operatorSpec?.span ?: span, SourceOperators.unsupportedDeclarationMessage(arity, operatorSpec))
}

private fun FunDecl.declarationShape(scope: CallableSignatureScope, program: Program) =
    DeclarationShape.Function(scope.functionShape(program, this), parameterGroupSizes.size.coerceAtLeast(1),
        if (isInstance) instanceAttachment(program, scope) else null,
        if (params.firstOrNull()?.isInterfaceReceiver == true) decisionFor?.relationName() else null)

internal fun DecisionAnnotation.relationName(): LName =
    LName((proposition as? Expr.Name)?.value ?: throw LogicDiagnostic(span, "expected a relation member"))

fun logicSymbols(
    program: Program, decl: Decl, scope: CallableSignatureScope = CallableSignatureScope(listOf(program)),
): List<LogicSymbol> = declarationSymbols(program, decl, scope,
    LogicDeclarationNames(program.packageName, listOfNotNull(program.sourcePath))) { _, _ -> }

private inline fun declarationSymbols(
    program: Program, decl: Decl, scope: CallableSignatureScope, names: LogicDeclarationNames,
    register: (Decl, LogicSymbol) -> Unit,
): List<LogicSymbol> {
    if (decl is MutualInductiveDecl) {
        val recursorVisibility = decl.families.minOf { family ->
            family.constructors.minOfOrNull { it.visibilityIn(family) } ?: family.visibility
        }
        return decl.families.flatMap { family ->
            val symbols = logicSymbols(program, family, scope, names, recursorVisibility)
            register(family, symbols.first())
            symbols
        }
    }
    val symbols = logicSymbols(program, decl, scope, names, null)
    symbols.firstOrNull()?.let { register(decl, it) }
    return symbols
}

private fun logicSymbols(
    program: Program, decl: Decl, scope: CallableSignatureScope, names: LogicDeclarationNames, groupVisibility: Visibility?,
): List<LogicSymbol> {
    val spelling = when (decl) {
        is ProofDecl -> decl.name
        is RuleGroupDecl -> decl.name
        is AxiomDecl -> decl.name
        is FunDecl -> ordinaryCallableSpelling(program, decl, scope) ?: decl.name
        is TopValDecl -> decl.name
        is TypeAliasDecl -> decl.name
        is QuotientDecl -> decl.name
        is FormalInterfaceDecl -> decl.name
        is FormalObjectDecl -> decl.name
        is InductiveClassDecl -> decl.name
        is ClassDecl -> decl.name
        else -> return emptyList()
    }
    val visibility = requireNotNull(decl.sourceVisibility())
    if (visibility == Visibility.PRIVATE && program.sourcePath == null) {
        throw LogicDiagnostic(decl.span, "private declaration requires a source file identity")
    }
    val name = names.name(program.sourcePath, spelling, visibility)
    return buildList {
        val implicits = when (decl) {
            is ProofDecl -> decl.typeParams.size
            is FunDecl -> decl.typeParams.size
            is AxiomDecl -> decl.typeParams.size
            is TypeAliasDecl -> decl.typeParams.size
            is ClassDecl -> decl.typeParams.size
            else -> 0
        }
        val member = when {
            decl is ProofDecl && decl.params.firstOrNull()?.isInterfaceReceiver == true ->
                ReceiverMember(decl.params.size - 1, ReceiverMemberKind.DERIVED_THEOREM)
            decl is FunDecl && decl.params.any { it.isInterfaceReceiver } ->
                ReceiverMember(decl.params.size - 1, if (decl.isExtensionProperty) ReceiverMemberKind.DERIVED_PROPERTY
                    else ReceiverMemberKind.DERIVED_FUNCTION)
            decl is FunDecl && decl.extensionMemberName != null ->
                ReceiverMember(decl.params.size - 1, if (decl.isExtensionProperty) ReceiverMemberKind.EXTENSION_PROPERTY
                    else ReceiverMemberKind.EXTENSION_FUNCTION)
            else -> null
        }
        val parameters = when (decl) {
            is ProofDecl -> decl.typeParams.map { it.name } + decl.params.map { it.name }
            is AxiomDecl -> decl.typeParams.map { it.name } + decl.params.map { it.name }
            is FunDecl -> {
                val worker = if (decl.usesEffectGroupWorker) decl.effectGroupWorker() else decl
                worker.typeParams.map { it.name } + worker.params.map { it.name }
            }
            is TypeAliasDecl -> decl.typeParams.map { it.name } + decl.params.map { it.name }
            is QuotientDecl -> decl.params.map { it.name }
            is FormalInterfaceDecl -> decl.typeParams.map { it.name }
            is InductiveClassDecl -> decl.typeParams.map { it.name }
            is ClassDecl -> decl.typeParams.map { it.name }
            else -> null
        }
        add(LogicSymbol(spelling, name, visibility, implicits,
            decl is InductiveClassDecl && decl.constructors.singleOrNull()?.isPrimary == true, member, (decl as? FunDecl)?.operatorName(),
            parameters, sourceShape = when (decl) {
                is FunDecl -> decl.declarationShape(scope, program)
                is FormalInterfaceDecl -> decl.outputPositions().takeIf { it.isNotEmpty() }?.let(DeclarationShape::Outputs)
                is TypeAliasDecl -> scope.aliasShape(program, decl)?.let(DeclarationShape::Alias)
                is TopValDecl -> decl.type?.let { scope.valueShape(program, it) }?.let(DeclarationShape::Value)
                else -> null
            },
            finalRequirementNames = (decl as? FunDecl)?.finalRequirementNames.orEmpty(),
            effectGroupWorker = decl is FunDecl && decl.usesEffectGroupWorker,
            customOperator = (decl as? FunDecl)?.customOperator()))
        if (decl is QuotientDecl) {
            for (operation in quotientMembers) {
                add(LogicSymbol("$spelling.$operation", name.child(operation), Visibility.PRIVATE))
            }
        }
        if (decl is FormalInterfaceDecl && !decl.reference) {
            val parameters = decl.typeParams.size
            val fields = decl.recordMembers().mapIndexedNotNull { index, member ->
                val (field, fieldVisibility) = when (member) {
                    is FormalFunMember -> member.declaration.name to member.declaration.visibility
                    is FormalProofMember -> member.name to member.visibility
                    is FormalValMember -> member.name to member.visibility
                    is UnsupportedFormalMember -> return@mapIndexedNotNull null
                }
                add(LogicSymbol("$spelling.$field", name.child(field), minOf(visibility, fieldVisibility), parameters,
                    operatorName = (member as? FormalFunMember)?.declaration?.operatorName(),
                    customOperator = (member as? FormalFunMember)?.declaration?.customOperator(),
                    checkedFamilyMemberOf = name, sourceShape = when {
                        index < decl.parents.size -> DeclarationShape.Parent
                        member is FormalFunMember && member.declaration.decisionFor != null ->
                            DeclarationShape.Decision(member.declaration.decisionFor.relationName())
                        else -> null
                    }))
                field to fieldVisibility
            }
            add(LogicSymbol("$spelling.mk", name.child("mk"), visibility, parameters,
                parameterNames = decl.typeParams.map { it.name } + fields.map { it.first },
                sourceShape = DeclarationShape.Function(scope.dictionaryShape(program, decl))))
            val recursorVisibility = minOf(visibility, fields.minOfOrNull { it.second } ?: visibility)
            add(LogicSymbol("$spelling.rec", name.child("rec"), recursorVisibility))
        }
        if (decl is ClassDecl) {
            for (method in decl.methods) {
                val function = nominalMethodDeclaration(decl, method)
                add(LogicSymbol(function.name, name.child(method.name), function.visibility,
                    implicitParameters = function.typeParams.size,
                    member = ReceiverMember(method.declaration.params.size,
                        if (method.isGetter) ReceiverMemberKind.NOMINAL_PROPERTY else ReceiverMemberKind.NOMINAL_METHOD,
                        method.nominalKind()),
                    parameterNames = function.typeParams.map { it.name } + function.params.map { it.name },
                    sourceShape = function.declarationShape(scope, program), finalRequirementNames = function.finalRequirementNames))
            }
        }
        if (decl is InductiveClassDecl) {
            val parameters = decl.inferredParameterCount()
            val record = if (groupVisibility == null) decl.recordConstructor(program.packageName) else null
            for (field in record?.fields.orEmpty()) {
                add(LogicSymbol("$spelling.${field.name}", name.child(field.name), field.fieldVisibilityIn(decl), parameters,
                    checkedFamilyMemberOf = name))
            }
            for (ctor in decl.constructors) {
                val suffix = ctor.name.removePrefix("$spelling.")
                val generics = decl.typeParams.take(parameters) + ctor.typeParams
                val labels = generics.map { it.name } + ctor.fields.map { it.name }
                val shape = if (ctor.fields.isEmpty()) null else
                    DeclarationShape.Function(scope.constructorShape(program, generics, ctor))
                add(LogicSymbol(ctor.name, name.child(suffix), ctor.visibilityIn(decl), generics.size,
                    parameterNames = labels, sourceShape = shape))
            }
            val recursorVisibility = groupVisibility ?: minOf(decl.constructors.minOfOrNull { it.visibilityIn(decl) } ?: visibility,
                record?.fields?.minOfOrNull { it.fieldVisibilityIn(decl) } ?: visibility)
            add(LogicSymbol("$spelling.rec", name.child("rec"), recursorVisibility))
            if (groupVisibility == null && decl.typeParams.size == parameters && decl.hasPotentialNestedField() &&
                record?.fields.orEmpty().none { it.name == "nestedRec" } &&
                decl.constructors.none { it.name == "$spelling.nestedRec" }) {
                add(LogicSymbol("$spelling.nestedRec", name.child("nestedRec"), recursorVisibility, parameters,
                    checkedFamilyMemberOf = name))
            }
        }
    }
}

/** Index only possible source spellings here. The kernel decides whether the checked field admits elimination. */
private fun InductiveClassDecl.hasPotentialNestedField(): Boolean {
    fun TypeAst.headName(): String? = when (this) {
        is TypeAst.Name -> parts.last()
        is TypeAst.App -> callee.headName()
        is TypeAst.Field -> name
        else -> null
    }
    return constructors.any { constructor -> constructor.fields.any { field ->
        val application = field.type as? TypeAst.App
        application != null && application.headName() != name && application.args.any { it.headName() == name }
    } }
}
