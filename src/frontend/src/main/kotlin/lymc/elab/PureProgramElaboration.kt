package lymc.elab

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.PROP_SORT_LEVEL
import lymc.core.UncheckedDeclaration
import lymc.core.bound
import lymc.core.equivalentTo
import lymc.core.instantiateArguments
import lymc.core.instantiateArgumentsUnder
import lymc.core.prop
import lymc.core.universeParam
import lymc.core.weaken
import lymc.frontend.SourceSpan
import lymc.frontend.ast.Ensures
import lymc.frontend.ast.Expr
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.FunModifier
import lymc.frontend.ast.ProofStmt
import lymc.frontend.ast.Requires
import lymc.frontend.ast.Visibility
import lymc.signature.NominalFieldName
import lymc.signature.ParameterField
import lymc.signature.RuntimeRequirementArgument
import lymc.signature.RuntimeRequirementFailure
import lymc.sir.EffectCallbackType
import lymc.sir.ExceptionAncestry
import lymc.sir.NominalAllocationOperand
import lymc.sir.SirFunction
import lymc.sir.SirValue
import lymc.sir.SirHeapPhase
import lymc.sir.NominalFieldOperand
import lymc.sir.purePostconditionName
import lymc.sir.runtimeRequirementLiteral

/** A named, checked nullary computation, read without an application in source. */
internal fun programValueCandidate(
    name: LName, type: LymTerm, value: PureValue, terms: LogicTerms, span: SourceSpan,
    exported: Boolean, exportEquation: Boolean,
): DeclarationCandidate.Program {
    val universes = terms.usedUniverses()
    val sir = SirFunction(name, universes, emptyList(), type, value.sir, 0, isValue = true)
    val definition = UncheckedDeclaration(name, type, value.term, universeParameters = universes)
    return DeclarationCandidate.Program(definition, sir, null, span, exported, exportEquation, intrinsic = null, decision = null)
}

internal fun elaboratePureProgram(
    declaration: FunDecl,
    name: LName,
    terms: LogicTerms,
    parameters: LogicScope,
    returnType: LymTerm,
    kernel: LymKernel,
    decision: DecisionClaim?,
    nominalAllocation: (CoreContext, LymTerm) -> NominalAllocationOperand?,
    exceptionClass: (LName) -> ExceptionAncestry?,
    nominalField: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand?,
): DeclarationCandidate.Program {
    val total = when (declaration.modifiers - FunModifier.EXTENSION - FunModifier.OPERATOR) {
        setOf(FunModifier.TOTAL) -> !declaration.noThrow
        setOf(FunModifier.PURE, FunModifier.TERMINATING) -> declaration.noThrow
        else -> false
    }
    if (!total ||
        declaration.hasAccessBound || declaration.noThrowProof != null ||
        declaration.noEscape.isNotEmpty() || declaration.throwsTypes != null ||
        declaration.tacticAnnotation != null || declaration.coercionRoles.isNotEmpty() ||
        declaration.mutualGroup != null
    ) {
        throw LogicDiagnostic(declaration.span, "this program fragment requires a total function without additional annotations")
    }
    declaration.dynamicGroupWorker()?.let { worker ->
        val all = terms.bind(parameters, emptyList(), worker.params.drop(declaration.params.size))
        val returned = terms.typeTerm(worker.returnType, all)
        return elaboratePureProgram(worker, name, terms, all, returned, kernel, decision, nominalAllocation,
            exceptionClass, nominalField)
    }
    val postconditions = declaration.contracts.filterIsInstance<Ensures>()
    if (declaration.contracts.any { it !is Requires && it !is Ensures }) {
        throw LogicDiagnostic(declaration.span, "a total program supports preconditions and normal postconditions")
    }
    val ensures = postconditions.firstOrNull()
    val finalRequirements = declaration.finalRequirementNames
    val entryDeclaration = if (finalRequirements.isEmpty()) declaration
        else declaration.copy(contracts = postconditions)
    val clauses = entryDeclaration.contracts.filterIsInstance<Requires>()
    val plan = planDeclarationHeapObservations(clauses.filter { it.isStatic }.map { it.expr }, parameters,
        declaration.typeParams.size until parameters.bindings.size, terms, kernel.typeQueries(),
        { scope, receiver, member -> resolveNominalField(kernel, scope, receiver, member, nominalField) }, SirHeapPhase.ENTRY)
    val entry = plan.closeEntryRequirements(terms.bindRequirements(entryDeclaration, plan.scope, runtimeFailure = { clause, prefix ->
        runtimeRequirementFailure(clause, prefix, terms, kernel.typeQueries(), nominalAllocation, exceptionClass)
    }, entryObservationCount = plan.observations.size), kernel.typeQueries())
    val bound = entry.requirements
    val observedFields = entry.observations.map { observation ->
        ParameterField(observation.parameter, (observation.projection as lymc.sir.SirHeapProjection.Field).field)
    }
    val scope = if (observedFields.isEmpty()) bound.scope else bound.scope.copy(entryFieldSlots =
        observedFields.mapIndexed { index, observed ->
            (declaration.typeParams.size + observed.parameter to observed.field) to parameters.bindings.size + index
        }.toMap())
    val requirements = bound.signatures
    val result = if (finalRequirements.isEmpty()) returnType.weaken(scope.bindings.size - parameters.bindings.size)
        else terms.bindFinalRequirements(declaration, scope, returnType)
    if (decision != null && declaration.extensionMemberName != null) {
        throw LogicDiagnostic(decision.span, "@decisionFor requires a top-level total fun")
    }
    val body = declaration.body
    val proofBody = declaration.proofBody
    val bodySpan = body?.span ?: proofBody?.span ?: throw LogicDiagnostic(declaration.span, "program definition requires a body")
    val postScope = scope.extend("result", result)
    // The exported postcondition quantifies over the remaining groups. Its result
    // binder names the closure, while source "result" denotes its final application.
    val remainingValues = declaration.parameterGroupSizes.drop(1).sum()
    val remaining = remainingValues + finalRequirements.size
    fun atFinalApplication(start: LogicScope, function: LymTerm): LogicScope {
        var local = start
        var applied = function
        var type = result.weaken(start.bindings.size - scope.bindings.size)
        repeat(remainingValues) {
            val binder = type as? LymTerm.Pi
                ?: throw LogicDiagnostic(declaration.span, "grouped result needs a dependent function type")
            local = local.extend(binder.nameHint, binder.domain)
            applied = LymTerm.App(applied.weaken(1), bound(0))
            type = binder.codomain
        }
        val (complete, _) = local.openFinalRequirements(type, finalRequirements, declaration.span)
        repeat(finalRequirements.size) { applied = LymTerm.App(applied.weaken(1), bound(0)) }
        return complete.withAlias("result", applied)
    }
    val exit by lazy { if (remaining == 0) postScope else atFinalApplication(postScope, bound(0)) }
    val predicates by lazy {
        postconditions.map { clause ->
            try {
                terms.proposition(clause.expr, exit).also { kernel.checkTerm(exit.context, it, prop()) }
            } catch (e: CoreKernelException) {
                throw LogicDiagnostic(clause.span, e.message ?: "kernel rejected the postcondition")
            }
        }
    }
    val postcondition by lazy {
        ensures?.let { exit.pi(ContractConjunction(predicates).type, postScope.bindings.size) }
    }
    fun certify(local: LogicScope, returned: PureValue): LymTerm {
        val added = local.bindings.size - scope.bindings.size
        val goals = predicates.map { it.weaken(added, under = 1).instantiateArguments(listOf(returned.term)) }
        val proofs = postconditions.mapIndexed { index, clause ->
            val goal = goals[index]
            if (clause.proof != null) {
                val available = local.withAlias("result", returned.term)
                val facts = returned.postconditionProof?.let { kernel.typeQueries().resultFacts(local, it) }.orEmpty()
                terms.prove(clause.proof, facts.fold(available) { scope, proof -> scope.withFact(proof) }, goal)
            } else {
                terms.observeGoal(clause.span, local, goal)
                terms.returnEvidence(local, returned, goal)
                    ?: equalityReflexivity(kernel.whnf(local.context, goal), clause.span)
            }
        }
        return ContractConjunction(goals).introduce(proofs)
    }
    if (declaration.comparisonToken != null) checkComparisonContract(declaration, postScope, postcondition, kernel.typeQueries())
    val checkedReturn: ((LogicScope, PureValue) -> LymTerm)? =
        if (ensures != null && postconditions.all { it.proof == null } && remaining == 0) ::certify else null
    val decrease = declaration.wellFoundedDecrease?.span ?: declaration.decreases?.span
    fun programValue(expression: Expr): PureProgramBody {
        val span = decrease
            ?: return terms.programDefinition(expression, scope, result, declaration.typeParams.size, name, checkedReturn)
        if (declaration.extensionMemberName != null || observedFields.isNotEmpty() || remaining > 0 ||
            declaration.ghostParameterPositions().isNotEmpty()) {
            throw LogicDiagnostic(span, "well-founded recursion needs a single group of ordinary top-level parameters")
        }
        return wellFoundedProgram(terms, kernel.typeQueries(), scope, result, span, declaration, expression)
    }

    val checkedBody = try {
        terms.totalDefinition = TotalDefinition(name, requirements, finalRequirements)
        if (body != null) programValue(body) else {
            val script = checkNotNull(proofBody)
            if (decrease != null) throw LogicDiagnostic(decrease, "well-founded recursion requires a program body")
            val elimination = script.statements.singleOrNull() as? ProofStmt.When
            if (elimination != null && elimination.branches.isEmpty()) {
                programValue(Expr.When(elimination.subject, emptyList(), elimination.span))
            } else {
                val sort = kernel.whnf(scope.context, kernel.infer(scope.context, result)) as? LymTerm.Sort
                if (sort?.level?.equivalentTo(PROP_SORT_LEVEL) != true) {
                    throw LogicDiagnostic(script.span, "this program fragment supports empty elimination in a data-result proof body")
                }
                val term = terms.prove(script, scope, result)
                PureProgramBody(PureValue(SirValue.Proof(term), term))
            }
        }
    } finally {
        terms.totalDefinition = null
    }
    val returned = checkedBody.value
    // A total projection can pass the same executable local through. Its
    // equality is part of the checked interface, even for an opaque body.
    val view = if (returned.sir is SirValue.Local && returned.term is LymTerm.BVar &&
        EffectCallbackType.shape(kernel.whnf(scope.context, result))?.errorType == LymTerm.Const(CorePrelude.NOTHING)) {
        EffectCallbackType.forgetValuePosts(kernel.whnf(scope.context, kernel.infer(scope.context, returned.term)), returned.term)
    } else null
    val value = if (view == null) returned else PureValue(returned.sir, view)
    try {
        kernel.checkTerm(scope.context, value.term, result)
    } catch (e: CoreKernelException) {
        throw LogicDiagnostic(bodySpan, e.message ?: "returned value does not match the return type")
    }
    val success = if (view != null && ensures == null) {
        CorePrelude.eqType(result.weaken(1), bound(0), view.weaken(1)) to CorePrelude.eqRefl(result, view)
    } else ensures?.let success@{ clause ->
        try {
            val post = checkNotNull(postcondition)
            checkedBody.postconditionProof?.let { return@success post to it }
            if (remaining == 0) return@success post to certify(scope, value)
            val local = atFinalApplication(scope, value.term)
            val goals = predicates.map { it.instantiateArgumentsUnder(listOf(value.term), under = remaining) }
            val proofs = postconditions.mapIndexed { index, condition ->
                val check = Expr.Check(condition.expr, condition.proof, condition.span)
                terms.checkLocalProof(check, local, goals[index])
            }
            post to local.lambda(ContractConjunction(goals).introduce(proofs), scope.bindings.size)
        } catch (e: CoreKernelException) {
            throw LogicDiagnostic(clause.span, e.message ?: "kernel rejected the postcondition")
        }
    }
    val sir = SirFunction(name, terms.usedUniverses(), scope.bindings.map { it.type }, result, value.sir,
        declaration.typeParams.size, success?.first, requirements,
        contextParameters = declaration.contextParameterPositions(),
        ghostParameters = declaration.ghostParameterPositions() + entry.observations.indices.map { parameters.bindings.size + it },
        observedFields = observedFields)

    val certificate = success?.let { (postcondition, proof) ->
        // Keep result bound to the installed computation in the theorem the installer checks.
        val subject: LymTerm = LymTerm.Const(sir.name, sir.universeParameters.map(::universeParam))
        val call = sir.parameterTypes.indices.fold(subject) { function, parameterIndex ->
            LymTerm.App(function, bound(sir.parameterTypes.lastIndex - parameterIndex))
        }
        val statement = scope.pi(LymTerm.Let("result", result, call, postcondition))
        UncheckedDeclaration(purePostconditionName(name), statement, scope.lambda(proof), universeParameters = sir.universeParameters)
    }
    val definition = UncheckedDeclaration(name, scope.pi(result), scope.lambda(value.term), universeParameters = sir.universeParameters)
    return DeclarationCandidate.Program(
        definition, sir, certificate, ensures?.span ?: declaration.span,
        declaration.visibility == Visibility.PUBLIC, declaration.transparent, declaration.intrinsic?.id, decision,
    )
}

internal fun runtimeRequirementFailure(
    requirement: Requires,
    prefix: LogicScope,
    terms: LogicTerms,
    kernel: lymc.core.CoreTypeQueries,
    nominalAllocation: (CoreContext, LymTerm) -> NominalAllocationOperand?,
    exceptionClass: (LName) -> ExceptionAncestry?,
): RuntimeRequirementFailure {
    val failure = requirement.error
    val arguments: List<Expr>
    val allocation: NominalAllocationOperand
    if (failure == null) {
        val owner = LName("lym.core.RuntimeException")
        if (kernel.environment.lookup(owner) == null) throw LogicPendingDeclaration(owner, requirement.span)
        allocation = nominalAllocation(prefix.context, LymTerm.Const(owner))
            ?: throw LogicDiagnostic(requirement.span, "runtime precondition needs the checked RuntimeException constructor")
        arguments = listOf(Expr.StringLiteral("Failed requirement", requirement.span))
    } else {
        val call = failure as? Expr.Call
        if (call == null || call.using.isNotEmpty() || call.gives != null || call.argumentNames.any { it != null }) {
            throw LogicDiagnostic(failure.span, "runtime precondition failure needs a positional checked Exception constructor")
        }
        allocation = terms.nominalConstructor(call, prefix, nominalAllocation)
            ?: throw LogicDiagnostic(failure.span, "runtime precondition failure needs a checked Exception constructor")
        arguments = call.args
    }
    if (exceptionClass(allocation.owner) == null || allocation.nominalType != LymTerm.Const(allocation.owner) ||
        arguments.size != allocation.argumentTypes.size) {
        throw LogicDiagnostic(failure?.span ?: requirement.span, "runtime precondition failure needs a closed Exception constructor with its full argument list")
    }
    val operands = arguments.zip(allocation.argumentTypes) { argument, expected ->
        val local = (argument as? Expr.Name)?.takeIf { it.resolution == null }?.let { prefix.local(it.value) }
        val position = local?.let(prefix::localPosition)
        if (position != null) return@zip RuntimeRequirementArgument.Parameter(position)

        fun unsupported(): Nothing = throw LogicDiagnostic(argument.span,
            "runtime precondition failure arguments must be parameters or closed runtime literals")
        val term = when (argument) {
            is Expr.IntLiteral, is Expr.StringLiteral, is Expr.BoolLiteral, is Expr.UnitLiteral,
            is Expr.Name, is Expr.Field -> terms.expr(argument, prefix, expected)
            else -> unsupported()
        }
        if (argument is Expr.StringLiteral && kernel.environment.registeredTextType() == null) {
            kernel.checkTerm(prefix.context, term, expected)
            return@zip RuntimeRequirementArgument.SourceText(argument.value)
        }
        if (runtimeRequirementLiteral(term, kernel.environment) == null) unsupported()
        kernel.checkTerm(prefix.context, term, expected)
        RuntimeRequirementArgument.Literal(term)
    }
    return RuntimeRequirementFailure(allocation.owner.value, operands)
}
