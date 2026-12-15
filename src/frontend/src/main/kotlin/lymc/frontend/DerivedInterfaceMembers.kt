package lymc.frontend

import lymc.frontend.ast.*

/** A record telescope contains only the data and laws required at construction.
 * Schedule definitions separately so they see a complete receiver and use the same
 * checking, publication, and proof replay paths as other total declarations. */
internal fun FormalInterfaceDecl.withDerivedMembers(diagnostics: DiagnosticBag): List<Decl> {
    val (definitions, fields) = members.partition {
        when (it) {
            is FormalFunMember -> it.declaration.body != null
            is FormalProofMember -> it.proof != null
            is FormalValMember -> it.value != null && !it.isContext
            is UnsupportedFormalMember -> false
        }
    }
    for (field in fields) {
        if (field is FormalFunMember && field.declaration.isInstance || field is FormalValMember && field.isInstance) {
            diagnostics.error("instance members require a definition", field.span)
        }
    }
    if (definitions.isEmpty()) return listOf(this)
    val record = copy(members = fields)
    val reserved = record.recordMembers().mapNotNullTo(mutableSetOf("mk", "rec", "super")) { it.declaredName() }
    val parameters = typeParams.map { it.copy(isOutput = false) }
    val parameterNames = parameters.mapTo(mutableSetOf("this")) { it.name }
    val owner = TypeAst.Name(listOf(name), span)
    val arguments = parameters.map { TypeAst.Name(listOf(it.name), it.span) }
    val type = if (arguments.isEmpty()) owner else TypeAst.App(owner, arguments, span)
    val receiver = Param("this", type, false, span, isInterfaceReceiver = true)
    return listOf(record) + definitions.map { member ->
        val field = checkNotNull(member.declaredName())
        if (!reserved.add(field)) diagnostics.error("derived member '$field' conflicts with another member", member.span)
        val qualified = "$name.$field"
        fun checkMember(access: Visibility, params: List<Param>, generics: List<TypeParam>) {
            if (access != Visibility.PUBLIC) diagnostics.error("derived members must be public", member.span)
            if (params.any { it.name == "this" } || generics.any { it.name in parameterNames })
                diagnostics.error("derived member cannot redeclare its receiver or interface parameters", member.span)
        }
        when (member) {
            is FormalValMember -> {
                checkMember(member.visibility, emptyList(), emptyList())
                FunDecl(qualified, setOf(FunModifier.TOTAL), parameters,
                    listOf(receiver.copy(isContext = member.isInstance)), member.type, emptyList(), member.value,
                    member.span, visibility, transparent = true, isExtensionProperty = true, isInstance = member.isInstance)
            }
            is FormalProofMember -> {
                checkMember(member.visibility, member.params, member.typeParams)
                ProofDecl(qualified, parameters + member.typeParams, listOf(receiver) + member.params,
                    member.proposition, checkNotNull(member.proof), member.span, visibility)
            }
            is FormalFunMember -> {
                val method = member.declaration
                checkMember(method.visibility, method.params, method.typeParams)
                val operator = FunModifier.OPERATOR in method.modifiers
                if (operator && (method.isInstance || method.typeParams.isNotEmpty() || method.params.any { it.isContext || it.isGhost })) {
                    diagnostics.error("derived operator requires ordinary operands and interface type parameters", method.span)
                }
                if (method.decisionFor != null && (operator || method.isInstance || method.typeParams.isNotEmpty() ||
                        method.params.any { it.isContext || it.isGhost } || method.contracts.isNotEmpty())) {
                    diagnostics.error("@decisionFor requires an ordinary method", method.span)
                }
                if (method.extensionMemberName != null || method.isGhost ||
                    method.parameterGroupSizes.isNotEmpty() || method.throwsTypes != null) {
                    diagnostics.error("derived method requires an ordinary total definition", member.span)
                }
                val self = receiver.copy(isContext = method.isInstance || operator)
                // Attached rules take their optional inferred input before the pinned source.
                val inputs = if (method.isInstance) method.params + self else listOf(self) + method.params
                method.copy(name = qualified, modifiers = method.modifiers + FunModifier.TOTAL,
                    typeParams = parameters + method.typeParams, params = inputs, visibility = visibility, transparent = true)
            }
            is UnsupportedFormalMember -> error("unknown interface definition")
        }
    }
}
