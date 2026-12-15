package lymc.toolchain

import lymc.artifact.format
import lymc.core.prop
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedRecordClass
import lymc.elab.checkInstanceType
import lymc.elab.interfaceOperatorArity
import lymc.elab.DeclarationCandidate
import lymc.elab.DeclarationShape
import lymc.elab.LogicDeclarationNames
import lymc.elab.LogicSymbol
import lymc.elab.ReceiverMember
import lymc.elab.ReceiverMemberKind
import lymc.frontend.SourceShape
import lymc.frontend.ast.Visibility
import lymc.installation.CheckedModule
import lymc.sir.NominalMemberKind

/** Thin package tables bind only their own public source identities. */
internal fun PublishedLogicModule.validateInterfaceSymbols() {
    val names = mutableSetOf<LName>()
    val virtualKinds = surface?.effects.orEmpty().mapNotNull { effect -> effect.virtualMethod?.let { effect.name to it.kind } }.toMap()
    for (pkg in packages.values) {
        format(pkg.files.size == 1 && pkg.files.single().origin == pkg.name, "invalid interface scope in '${pkg.name}'")
        val owner = LogicDeclarationNames(pkg.name, emptyList())
        for (symbol in pkg.files.single().declarations.flatten()) {
            val expected = owner.name(null, symbol.spelling, Visibility.PUBLIC)
            format(symbol.name == expected && validDeclarationSpelling(symbol.spelling) && names.add(symbol.name),
                "inconsistent public declaration '${symbol.name}' in '${pkg.name}'")
            if (symbol.name in surface?.defaultDecisions.orEmpty()) {
                format(symbol.member == null && '.' !in symbol.spelling && symbol.spelling == symbol.sourceSpelling,
                    "invalid top-level default decision '${symbol.name}'")
            }
            format((symbol.member?.nominalKind ?: NominalMemberKind.FINAL) == (virtualKinds[symbol.name] ?: NominalMemberKind.FINAL),
                "inconsistent public method kind of '${symbol.name}' in '${pkg.name}'")
        }
    }
}

/** Reconstruct source binding permissions before asking the installer to check archived terms. */
internal fun PublishedLogicModule.validateScope(scopes: Map<String, PackageScopes>, externalExports: Set<LName>) {
    val files = files
    val ownerByFile = packages.values.flatMap { pkg ->
        val owner = LogicDeclarationNames(pkg.name, pkg.files.map { it.origin })
        pkg.files.map { owner }
    }
    val visibleImports = scopes.values.flatMapTo(externalExports.toMutableSet()) { it.publicNames }
    for (pkg in packages.values) {
        format(pkg.files.isNotEmpty(), "missing file scopes in '${pkg.name}'")
        format(pkg.files.all { visibleImports.containsAll(it.importedNames) },
            "library file grants an unavailable import in '${pkg.name}'")
    }
    format(files.map { it.origin }.distinct().size == files.size, "duplicate file scope in '$name'")
    format(files.sumOf { it.declarations.size } == steps.size, "incomplete declaration schedule in '$name'")
    val seen = files.map { BooleanArray(it.declarations.size) }
    val axioms = files.map { mutableSetOf<LName>() }
    val names = mutableSetOf<LName>()
    for (step in steps) {
        val file = files.getOrNull(step.file)
        val declarations = file?.declarations?.getOrNull(step.declaration)
        format(file != null && !declarations.isNullOrEmpty(), "invalid declaration scope in '$name'")
        val slot = checkNotNull(declarations)
        format(!seen[step.file][step.declaration], "duplicate declaration schedule entry in '$name'")
        seen[step.file][step.declaration] = true
        val candidate = step.candidate
        val declaration = slot.first()
        val origin = checkNotNull(file).origin
        val expected = ownerByFile[step.file].name(origin, declaration.spelling, declaration.visibility)
        format(
            candidate.replayName == expected && declaration.name == expected &&
                candidate.exported == (declaration.visibility == Visibility.PUBLIC) &&
                validDeclarationSpelling(declaration.spelling),
            "declaration '$expected' has inconsistent identity or visibility",
        )
        val nested = (candidate as? DeclarationCandidate.Inductive)?.optionalNestedRecursorName()
        val partitions = if (candidate is DeclarationCandidate.MutualInductives) {
            val matched = mutualInductiveSlots(candidate, slot)
            format(matched != null, "inconsistent mutual inductive members of '$expected'")
            checkNotNull(matched)
        } else {
            val authoredMembers = slot.drop(1).mapTo(mutableSetOf(), LogicSymbol::name)
            if (nested != null) authoredMembers.remove(nested)
            format(authoredMembers == candidate.memberNames(), "incorrect members of '$expected'")
            listOf(slot)
        }
        for (part in partitions) {
            val owner = part.first()
            val ownerName = ownerByFile[step.file].name(origin, owner.spelling, owner.visibility)
            format(owner.name == ownerName && validDeclarationSpelling(owner.spelling),
                "inconsistent declaration identity of '$ownerName'")
            for (symbol in part.drop(1)) {
                val suffix = symbol.name.value.removePrefix("${ownerName.value}.")
                format(
                    symbol.name == ownerName.child(suffix) && symbol.spelling == "${owner.spelling}.$suffix" &&
                        validDeclarationSpelling(suffix),
                    "member '${symbol.name}' is outside its declaration '$ownerName'",
                )
            }
        }
        format(slot.all { names.add(it.name) }, "duplicate declared symbol in '$name'")
        if (candidate is DeclarationCandidate.Definition && candidate.declaration.trusted) axioms[step.file].add(expected)
        if (candidate is DeclarationCandidate.Inductive) {
            val hidden = slot.drop(1).filter { it.visibility != Visibility.PUBLIC && it.name != expected.child("rec") && it.name != nested }
                .mapTo(mutableSetOf(), LogicSymbol::name)
            format(candidate.hiddenMembers == hidden, "inconsistent member visibility of '$expected'")
        }
        format(matchesNominalMembers(candidate, slot), "inconsistent nominal members of '$expected'")
        if (candidate is DeclarationCandidate.Program) {
            format(candidate.intrinsic == null, "library program '$expected' uses a reserved native binding")
        }
    }
    format(files.indices.all { axioms[it] == files[it].explicitAxioms }, "inconsistent explicit axioms in '$name'")
}

/** Provisional generated names in a local snapshot are checked again against the installed family. */
internal fun DeclarationCandidate.Inductive.optionalNestedRecursorName(): LName? {
    val family = inductive
    val name = family.name.child("nestedRec")
    return name.takeUnless {
        (family is UncheckedRecordClass && "nestedRec" in family.fieldNames) ||
            family.constructors.any { it.name == name }
    }
}

/** Source metadata must describe the installed fields and authored binders. */
internal fun PublishedLogicModule.validateSourceBindings(module: CheckedModule, providers: Collection<LogicPackage>) {
    // A private factory can have a local completion proof for creating the next
    // handle. Only a declared #terminating belongs to the final application.
    val declaredTermination = steps.mapNotNullTo(hashSetOf()) { step ->
        (step.candidate as? DeclarationCandidate.EffectProgram)?.takeIf { it.terminating }?.replayName
    }
    val parents = mutableSetOf<LName>()
    val bindings = files.asSequence().flatMap { it.declarations }.flatten().associateBy(LogicSymbol::name)
    // An attached function can return a record from a different module. Its provider
    // determines which positions are outputs even if the record was imported by alias.
    val importedOutputs by lazy(LazyThreadSafetyMode.NONE) {
        buildMap {
            for (provider in providers) for (exports in provider.names.values) for (export in exports) {
                val outputs = export.binding.sourceShape as? DeclarationShape.Outputs ?: continue
                put(export.name, outputs.positions)
            }
        }
    }
    for (symbol in bindings.values) {
        module.visitConstructorInputs(symbol.name) { constructor, arity, prefix ->
            val binding = bindings[constructor] ?: return@visitConstructorInputs
            val fields = arity - binding.implicitParameters
            val shape = binding.sourceShape
            val valid = if (fields == 0) shape == null else
                shape is DeclarationShape.Function && shape.groupCount == 1 && !shape.type.isProgram &&
                    shape.type.parameters.size == fields && (shape.type.result == null || shape.type.result is SourceShape.Applied)
            format(valid && binding.parameterNames?.size == arity && binding.implicitParameters in prefix,
                "constructor groups of '$constructor' differ from its checked telescope")
        }
        if (symbol.sourceShape == DeclarationShape.Parent) parents.add(symbol.name)
        symbol.operatorName?.let { operator ->
            val field = module.recordProjectionOf(symbol.name) ?: return@let
            val arity = interfaceOperatorArity(operator)
            val parameters = module.publicRecordArity(field.family)
            val valid = !field.isGhost && symbol.member == null && symbol.sourceShape == null &&
                parameters != null && parameters == symbol.implicitParameters && arity != null &&
                validOperatorResult(operator, module.typeOf(symbol.name), parameters + 1 + arity)
            format(valid, "invalid operator projection '${symbol.name}'")
        }
        val outputs = symbol.sourceShape as? DeclarationShape.Outputs
        if (outputs != null) {
            format(module.supportsDictionaryOutputs(symbol.name, outputs.positions),
                "invalid dictionary outputs for '${symbol.name}'")
        }
        symbol.member?.takeIf { it.derived }?.let { member ->
            val owner = symbol.name.value.substringBeforeLast('.', "")
            val validOperator = symbol.operatorName?.let { operator ->
                member.kind == ReceiverMemberKind.DERIVED_FUNCTION && interfaceOperatorArity(operator) == member.arity &&
                    validOperatorResult(operator, module.typeOf(symbol.name), symbol.implicitParameters + 1 + member.arity)
            } ?: true
            format(owner.isNotEmpty() && member.arity >= 0 && validOperator &&
                (member.kind != ReceiverMemberKind.DERIVED_PROPERTY || member.arity == 0) &&
                symbol.parameterNames?.size == symbol.implicitParameters + member.arity + 1 &&
                module.supportsDerivedMember(symbol.name, LName(owner), symbol.implicitParameters, member.arity,
                    symbol.instance != null, member.kind == ReceiverMemberKind.DERIVED_THEOREM),
                "invalid derived member '${symbol.name}'")
        }
        symbol.memberDecision?.let { relation ->
            val field = module.recordProjectionOf(symbol.name)
            format(relation.value.isNotEmpty() && '.' !in relation.value && symbol.operatorName == null &&
                (field != null && !field.isGhost || symbol.member?.kind == ReceiverMemberKind.DERIVED_FUNCTION) &&
                module.supportsMemberDecision(symbol.name, relation, symbol.implicitParameters), "invalid decision member '${symbol.name}'")
        }
        symbol.instance?.let { attachment ->
            val owner = bindings[attachment.source]
            val name = symbol.name
            val receiver = name.value.substringBeforeLast('.', "")
            val validOwner = if (symbol.member?.derived == true) receiver == attachment.source.value
                else symbol.member == null && receiver == attachment.source.value.substringBeforeLast('.', "")
            format(symbol.visibility == Visibility.PUBLIC && validOwner && symbol.operatorName == null &&
                symbol.parameterGroupSizes.isEmpty() && owner?.visibility == Visibility.PUBLIC &&
                module.ownsDeclaration(attachment.source), "invalid instance owner of '$name'")
            val type = module.typeOf(name) ?: throw java.io.IOException("missing instance '$name'")
            val signature = module.programSignatureOf(name)
            format(signature != null && symbol.implicitParameters == signature.genericParameterCount &&
                symbol.parameterNames?.size == signature.explicitParameterCount, "invalid instance signature for '$name'")
            checkInstanceType(type, signature, module::publicRecordArity, { family ->
                val local = bindings[family]
                if (local == null) importedOutputs[family].orEmpty()
                else (local.sourceShape as? DeclarationShape.Outputs)?.positions.orEmpty()
            }, attachment) { throw java.io.IOException("invalid instance '$name': $it") }
        }
        module.theoremSignatureOf(symbol.name)?.let { signature ->
            format(symbol.implicitParameters == signature.genericParameterCount &&
                symbol.parameterNames?.size == signature.explicitParameterCount,
                "context parameters of '${symbol.name}' differ from its theorem signature")
        }
        val signature = module.effectInterfaceOf(symbol.name) ?: module.localEffectDeclarationInterface(symbol.name)
        if (symbol.member?.kind == ReceiverMemberKind.NOMINAL_PROPERTY) {
            val owner = symbol.name.value.substringBeforeLast('.', "")
            val checked = signature?.callSignature ?: module.programSignatureOf(symbol.name)
            format(owner.isNotEmpty() && symbol.member == ReceiverMember(0, ReceiverMemberKind.NOMINAL_PROPERTY) &&
                symbol.parameterGroupSizes.isEmpty() && symbol.parameterNames?.size == symbol.implicitParameters + 1 &&
                (signature == null || signature.access?.modifies?.isEmpty() == true) &&
                (surface == null || checked != null &&
                    checked.genericParameterCount == symbol.implicitParameters &&
                    checked.authoredParameterCount == symbol.implicitParameters + 1 &&
                    module.nominalClassOf(LName(owner))?.typeParameters?.size == symbol.implicitParameters),
                "invalid read-only computed property '${symbol.name}'")
        }
        if (signature == null) {
            format(!symbol.effectGroupWorker, "missing checked effect worker for '${symbol.name}'")
            continue
        }
        val contracted = signature.arguments.requirements.isNotEmpty() || signature.postconditions.isNotEmpty() ||
            signature.access != null || signature.terminating && (surface != null || symbol.name in declaredTermination)
        format(symbol.effectGroupWorker == (symbol.parameterGroupSizes.isNotEmpty() && contracted),
            "parameter groups of '${symbol.name}' differ from its checked effect signature")
        format(symbol.parameterNames == signature.parameterNames,
            "parameter names of '${symbol.name}' differ from its checked effect signature")
    }
    format(module.supportsRecordParents(parents), "invalid record parent roles in '${module.name}'")
}

/** Remaining binders after the written operands belong to the result type. */
private fun validOperatorResult(operator: String, declaration: LymTerm?, count: Int): Boolean {
    var type = declaration
    repeat(count) { type = (type as? LymTerm.Pi)?.codomain ?: return false }
    return operator !in setOf("lt", "le", "gt", "ge") || type == prop()
}

private fun DeclarationCandidate.memberNames(): Set<LName> = when (this) {
    is DeclarationCandidate.Inductive -> buildSet {
        val family = inductive
        family.constructors.forEach { add(it.name) }
        if (family is UncheckedRecordClass) family.fieldNames.forEach { add(family.name.child(it)) }
        add(family.name.child("rec"))
    }
    is DeclarationCandidate.NominalClass -> members.mapTo(mutableSetOf()) { it.name }
    else -> emptySet()
}

internal fun mutualInductiveSlots(
    candidate: DeclarationCandidate.MutualInductives, slot: List<LogicSymbol>,
): List<List<LogicSymbol>>? {
    if (candidate.families.size < 2) return null
    var start = 0
    val partitions = candidate.families.map { family ->
        if (family.inductive is UncheckedRecordClass) return null
        val members = family.memberNames()
        val end = start + members.size + 1
        if (end > slot.size) return null
        val part = slot.subList(start, end)
        val owner = part.first()
        val recursor = owner.name.child("rec")
        if (owner.name != family.inductive.name || family.exported != (owner.visibility == Visibility.PUBLIC) ||
            part.drop(1).mapTo(hashSetOf(), LogicSymbol::name) != members ||
            part.drop(1).filter { it.visibility != Visibility.PUBLIC && it.name != recursor }
                .mapTo(hashSetOf(), LogicSymbol::name) != family.hiddenMembers) return null
        start = end
        part
    }
    if (start != slot.size) return null
    val commonVisibility = partitions.minOf { part ->
        val recursor = part.first().name.child("rec")
        part.filter { it.name != recursor }.minOf { it.visibility }
    }
    return partitions.takeIf { group ->
        group.all { part -> part.single { it.name == part.first().name.child("rec") }.visibility == commonVisibility }
    }
}

internal fun matchesNominalMembers(candidate: DeclarationCandidate, slot: List<LogicSymbol>): Boolean {
    if (candidate !is DeclarationCandidate.NominalClass) return slot.drop(1).none { it.member != null }
    val members = candidate.members.associateBy { it.name }
    val owner = slot.first()
    return members.size == candidate.members.size && members.keys == slot.drop(1).mapTo(mutableSetOf()) { it.name } &&
        slot.drop(1).all { symbol ->
            val candidateMember = members.getValue(symbol.name)
            val member = candidateMember.program
            member.exported == (symbol.visibility == Visibility.PUBLIC) &&
                symbol.visibility <= owner.visibility && symbol.visibility != Visibility.PROTECTED &&
                (symbol.visibility != Visibility.PRIVATE || owner.visibility == Visibility.PRIVATE) &&
                (symbol.member == ReceiverMember(member.valueParameterCount - 1, ReceiverMemberKind.NOMINAL_METHOD, candidateMember.kind) ||
                    symbol.member == ReceiverMember(0, ReceiverMemberKind.NOMINAL_PROPERTY) &&
                    !candidateMember.kind.virtual && member.valueParameterCount == 1 &&
                    member.genericParameterCount == owner.implicitParameters &&
                    (member !is DeclarationCandidate.EffectProgram || member.access?.modifies?.isEmpty() == true)) &&
                symbol.implicitParameters == member.genericParameterCount
        }
}

private fun validDeclarationSpelling(name: String): Boolean =
    name.split('.').all { part -> part.isNotBlank() && part.none { it in "/\\" || it.isISOControl() } }
