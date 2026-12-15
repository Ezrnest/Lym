package lymc.elab

import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedRecordClass
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.isTypeBinding
import lymc.core.level
import lymc.core.normalize
import lymc.core.prop
import lymc.core.sort
import lymc.core.universeParam
import lymc.core.weaken
import lymc.frontend.SourceOperatorFixity
import lymc.frontend.SourceOperatorSpec
import lymc.frontend.SourceOperators
import lymc.frontend.ast.FormalValMember
import lymc.frontend.ast.FormalFunMember
import lymc.frontend.ast.FormalInterfaceDecl
import lymc.frontend.ast.FormalMember
import lymc.frontend.ast.FormalObjectDecl
import lymc.frontend.ast.FormalProofMember
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.FunModifier
import lymc.frontend.ast.UnsupportedFormalMember
import lymc.frontend.ast.Visibility
import lymc.frontend.ast.declaredName
import lymc.frontend.ast.recordMembers
import lymc.sir.SirValue
import lymc.sir.NominalClassRecipe
import lymc.sir.ReferenceProtocol
import lymc.sir.ReferenceProtocolMember
import lymc.signature.firstDependentInput

internal fun FormalInterfaceDecl.outputPositions(): Set<Int> = buildSet {
    typeParams.forEachIndexed { index, parameter -> if (parameter.isOutput) add(index) }
}

internal fun elaborateReferenceProtocol(
    declaration: FormalInterfaceDecl, name: LName, terms: LogicTerms,
): DeclarationCandidate.NominalClass {
    if (declaration.typeParams.isNotEmpty() || declaration.parents.isNotEmpty()) {
        throw LogicDiagnostic(declaration.span, "this checked reference protocol fragment requires a non-generic root")
    }
    val members = declaration.members.map { member ->
        val method = (member as? FormalFunMember)?.declaration
            ?: throw LogicDiagnostic(member.span, "reference protocol member needs a checked pure signature")
        if (method.body != null || method.proofBody != null || method.typeParams.isNotEmpty() || method.visibility != Visibility.PUBLIC) {
            throw LogicDiagnostic(method.span, "reference protocol method needs a public signature without a default body or type parameters")
        }
        checkInterfaceMethod(method)
        val scope = terms.bind(LogicScope(), emptyList(), method.params)
        ReferenceProtocolMember(method.name, scope.pi(terms.typeTerm(method.returnType, scope)))
    }
    if (terms.usedUniverses().isNotEmpty()) throw LogicDiagnostic(declaration.span, "reference protocol signatures must have closed universes")
    return DeclarationCandidate.NominalClass(name, NominalClassRecipe(emptyList(), open = true,
        referenceProtocol = ReferenceProtocol(members)), declaration.visibility == Visibility.PUBLIC)
}

internal fun elaborateInterfaceRecord(
    declaration: FormalInterfaceDecl, name: LName, terms: LogicTerms, kernel: LymKernel, hidden: Set<LName>,
): DeclarationCandidate.Inductive {
    if (declaration.parents.size > 1) {
        for (parent in declaration.parents) {
            if (parent.role == null) throw LogicDiagnostic(parent.span, "multiple interface parents require an explicit 'as' role for each parent")
        }
    }
    for (parent in declaration.parents) {
        if (parent.role == "super") throw LogicDiagnostic(parent.span, "'super' is reserved for an anonymous parent")
    }
    val members = declaration.recordMembers()
    if (members.isEmpty()) throw LogicDiagnostic(declaration.span, "interface must declare checked members")
    val parameters = terms.bind(LogicScope(), declaration.typeParams, emptyList(), interfaceParameters = true)
    firstDependentInput(parameters.bindings, declaration.outputPositions())?.let { index ->
        val input = declaration.typeParams[index]
        throw LogicDiagnostic(input.span, "interface input '${input.name}' cannot depend on an output parameter")
    }
    val queries = kernel.typeQueries()
    var scope = parameters
    var universe = level(1)
    val names = linkedSetOf<String>()
    for ((slot, member) in members.withIndex()) {
        val (field, fieldType) = when (member) {
            is FormalFunMember -> {
                val method = member.declaration
                if (method.body != null || method.proofBody != null) {
                    throw LogicDiagnostic(method.span, "interface methods require a signature without a default body")
                }
                checkInterfaceMethod(method, operatorAllowed = true)
                val local = terms.bind(scope, method.typeParams, method.params)
                val result = terms.typeTerm(method.returnType, local)
                if (method.comparisonToken != null && (method.comparisonToken == "==" || result != prop())) {
                    throw LogicDiagnostic(method.span, "a comparison field must return Prop; executable comparisons require a checked #ensures")
                }
                method.decisionFor?.let { terms.checkDecisionMember(it, result, local, method.params.size) }
                method.name to local.pi(result, scope.bindings.size)
            }
            is FormalProofMember -> {
                if (member.proof != null || member.params.any { it.isContext }) {
                    throw LogicDiagnostic(member.span, "interface law requires a proposition without a default proof or context parameters")
                }
                val local = terms.bind(scope, member.typeParams, member.params)
                val proposition = terms.proposition(member.proposition, local)
                kernel.checkTerm(local.context, proposition, prop())
                member.name to local.pi(proposition, scope.bindings.size)
            }
            is FormalValMember -> {
                val kind = if (member.isContext) "interface context field" else "interface value field"
                if (member.value != null) {
                    throw LogicDiagnostic(member.span, "${kind}s require a type without a default value")
                }
                val type = terms.typeAnnotation(member.type, scope)
                checkContextEntryType(scope, type, queries, member.span, kind)
                if (slot < declaration.parents.size) {
                    val (owner, arguments) = familyApplication(kernel.whnf(scope.context, type))
                    val record = owner?.let { kernel.environment.lookupInductive(it.name) as? LRecordClass }
                    if (record == null || arguments.size != record.parameterCount) {
                        throw LogicDiagnostic(member.span, "interface parent must be an instance of a checked record")
                    }
                }
                member.name to type
            }
            is UnsupportedFormalMember -> throw LogicDiagnostic(member.span, "unsupported interface member")
        }
        if (field == "super" && slot >= declaration.parents.size) {
            throw LogicDiagnostic(member.span, "'super' is reserved for an anonymous parent")
        }
        if (field == "mk" || field == "rec" || !names.add(field)) {
            throw LogicDiagnostic(member.span, "interface member '$field' conflicts with another member")
        }
        val sort = kernel.whnf(scope.context, kernel.infer(scope.context, fieldType)) as? LymTerm.Sort
            ?: throw LogicDiagnostic(member.span, "interface member '$field' requires a checked type")
        universe = CoreLevel.Max(universe, sort.level).normalize()
        scope = scope.extend(field, fieldType, isContext = member is FormalValMember && member.isContext)
        if (member is FormalFunMember && member.declaration.operatorSpec != null) {
            scope = scope.copy(interfaceOperators = scope.interfaceOperators + (name.child(field) to scope.bindings.lastIndex))
        }
        if (slot < declaration.parents.size) {
            scope = scope.copy(interfaceParents = parameters.bindings.size until scope.bindings.size)
        }
    }
    val universes = terms.usedUniverses()
    val family = LymTerm.Const(name, universes.map(::universeParam))
    val result = parameters.bindings.indices.fold(family as LymTerm) { applied, slot ->
        LymTerm.App(applied, bound(scope.bindings.lastIndex - slot))
    }
    val constructor = UncheckedConstructor(name.child("mk"), scope.pi(result))
    val record = UncheckedRecordClass(name, parameters.pi(sort(universe)), listOf(constructor), names.toList(),
        universes, parameters.bindings.size)
    return DeclarationCandidate.Inductive(record, declaration.visibility == Visibility.PUBLIC, hidden, emptyMap())
}

/** Methods and laws both populate the checked constructor telescope of this actual interface instance. */
internal fun elaborateInterfaceObject(
    declaration: FormalObjectDecl, name: LName, terms: LogicTerms, kernel: LymKernel,
): DeclarationCandidate.Program {
    val target = declaration.targetType ?: throw LogicDiagnostic(declaration.span, "object requires a target interface type")
    if (declaration.typeParams.isNotEmpty()) {
        throw LogicDiagnostic(declaration.span, "object requires a concrete target interface instance")
    }
    val parameters = LogicScope()
    val result = terms.typeTerm(target, parameters)
    val (owner, types) = familyApplication(kernel.whnf(parameters.context, result))
    val record = owner?.let { kernel.environment.lookupInductive(it.name) as? LRecordClass }
    if (owner == null || record == null || types.size != record.parameterCount) {
        throw LogicDiagnostic(target.span, "object requires an instance of a checked interface record")
    }
    val members = linkedMapOf<String, FormalMember>()
    for (member in declaration.members) {
        val spelling = member.declaredName() ?: throw LogicDiagnostic(member.span, "unsupported object member")
        if (spelling !in record.fieldNames) throw LogicDiagnostic(member.span, "object member '$spelling' is not in '${record.name}'")
        if (members.putIfAbsent(spelling, member) != null) throw LogicDiagnostic(member.span, "duplicate object member '$spelling'")
    }
    val constructor = LymTerm.Const(record.constructorName, owner.levels)
    var pending = kernel.infer(parameters.context, types.fold(constructor as LymTerm, LymTerm::App))
    val frame = terms.pureBlockFrame(parameters)
    val erased = mutableSetOf<Int>()
    for ((slot, field) in record.fieldNames.withIndex()) {
        val member = members[field] ?: throw LogicDiagnostic(declaration.span, "object needs an implementation of '$field'")
        val before = frame.scope
        val expected = kernel.whnf(before.context, pending) as? LymTerm.Pi
            ?: throw LogicDiagnostic(member.span, "object member '$field' has no checked interface field")
        val (authored, value) = elaborateObjectMember(member, before, terms, kernel)
        if (!kernel.isTypeDefEq(before.context, expected.domain, authored)) {
            val conflict = terms.fieldConflict.describe(before.context, record.constructors.single().declaration,
                record.parameterCount + slot, expected.domain, authored)
            throw LogicDiagnostic(member.span, conflict ?: "object member '$field' has a different type from the checked field of '${record.name}'")
        }
        kernel.checkTerm(before.context, value.term, expected.domain)
        val proof = terms.isProofType(before, expected.domain)
        if (proof) erased.add(slot)
        frame.append(field, expected.domain, value)
        if (member is FormalValMember && member.isContext) {
            frame.scope = frame.scope.withContextAlias(field, slot)
        }
        val actual = frame.scope.valueAt(slot)
        pending = expected.codomain.weaken(1, under = 1).instantiateArguments(listOf(actual))
    }
    val size = frame.scope.bindings.size
    val values = (0 until size).map(frame.scope::valueAt)
    val static = types.map { it.weaken(size) }
    val fields = values.mapIndexed { slot, actual -> if (slot in erased) SirValue.Proof(actual) else SirValue.Local(slot) }
    val construction = PureValue(SirValue.Constructor(record.name, constructor.name, owner.levels, static, fields),
        (static + values).fold(constructor as LymTerm, LymTerm::App))
    val value = frame.bindings.foldRight(construction, terms::programLet)
    return programValueCandidate(name, result, value, terms, declaration.span,
        declaration.visibility == Visibility.PUBLIC, exportEquation = false)
}

private fun elaborateObjectMember(
    member: FormalMember, scope: LogicScope, terms: LogicTerms, kernel: LymKernel,
): Pair<LymTerm, PureValue> = when (member) {
    is FormalFunMember -> {
        val method = member.declaration
        checkInterfaceMethod(method)
        val body = method.body ?: throw LogicDiagnostic(member.span, "object method '${method.name}' needs a program body")
        val local = terms.bind(scope, method.typeParams, method.params)
        val result = terms.typeTerm(method.returnType, local)
        val value = terms.programValue(body, local, result, genericCount = 0, tailPosition = true)
        val methodType = local.pi(result, scope.bindings.size)
        val binders = local.bindings.drop(scope.bindings.size).map { it.type }
        val term = local.lambda(value.term, scope.bindings.size)
        val implementation = when {
            terms.isProofType(scope, methodType) -> SirValue.Proof(term)
            binders.isEmpty() -> value.sir
            else -> SirValue.Lambda(binders, value.sir)
        }
        methodType to PureValue(implementation, term)
    }
    is FormalProofMember -> {
        if (member.params.any { it.isContext }) throw LogicDiagnostic(member.span, "object law requires ordinary parameters")
        val script = member.proof ?: throw LogicDiagnostic(member.span, "object law '${member.name}' needs a proof")
        val local = terms.bind(scope, member.typeParams, member.params)
        val proposition = terms.proposition(member.proposition, local)
        kernel.checkTerm(local.context, proposition, prop())
        val proof = local.lambda(terms.prove(script, local, proposition), scope.bindings.size)
        local.pi(proposition, scope.bindings.size) to PureValue(SirValue.Proof(proof), proof)
    }
    is FormalValMember -> {
        val body = member.value ?: throw LogicDiagnostic(member.span, "object field '${member.name}' needs an initializer")
        val type = terms.typeAnnotation(member.type, scope)
        val kind = if (member.isContext) "object context field" else "object value field"
        checkContextEntryType(scope, type, kernel.typeQueries(), member.span, kind)
        type to terms.programValue(body, scope, type, genericCount = 0)
    }
    is UnsupportedFormalMember -> throw LogicDiagnostic(member.span, "unsupported object member")
}

/** Logical connectives and core equality cannot be replaced by a dictionary. */
fun interfaceOperatorArity(canonicalName: String): Int? = (1..2).firstOrNull { arity ->
    val token = SourceOperators.tokenForCanonicalName(canonicalName, arity)
    token != null && token != "==" &&
        (token !in logicalOperatorTokens || canonicalName == SourceOperators.canonicalNameForToken(token, arity, postfix = true))
}

internal val SourceOperatorSpec.isLogicalOperator: Boolean
    get() = fixity != SourceOperatorFixity.POSTFIX && token in logicalOperatorTokens

private fun checkInterfaceMethod(method: FunDecl, operatorAllowed: Boolean = false) {
    val modifiers = if (operatorAllowed) method.modifiers - FunModifier.OPERATOR else method.modifiers
    val totalSignature = modifiers.isEmpty() && !method.noThrow || method.isTotal &&
        modifiers.all { it == FunModifier.PURE || it == FunModifier.TERMINATING || it == FunModifier.TOTAL }
    method.operatorSpec?.let { spec ->
        if (!operatorAllowed || method.typeParams.isNotEmpty()) {
            throw LogicDiagnostic(spec.span, "operator field requires an ordinary interface signature without method type parameters")
        }
        if (spec.isLogicalOperator) {
            throw LogicDiagnostic(spec.span, "operator '${spec.token}' requires boolean or logical expression elaboration")
        }
        if (spec.token.isBlank()) throw LogicDiagnostic(spec.span, "operator field requires a nonempty symbol")
    }
    if (!totalSignature || method.contracts.isNotEmpty() || method.hasAccessClause ||
        method.throwsTypes != null || method.noThrowProof != null || method.hasDecreaseClause || method.noEscape.isNotEmpty() ||
        method.intrinsic != null || method.decisionFor != null &&
            (!operatorAllowed || method.typeParams.isNotEmpty() || method.operatorSpec != null) || method.tacticAnnotation != null ||
        method.transparent || method.coercionRoles.isNotEmpty() || method.params.any { it.isContext || it.isGhost }) {
        throw LogicDiagnostic(method.span, "interface method needs an ordinary total signature without contracts or special parameter slots")
    }
}
