package lymc.elab

import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.usesOuterBinder
import lymc.core.withoutInnerBinders
import lymc.frontend.CallableSignatureScope
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.Program
import lymc.frontend.ast.TypeAst
import lymc.frontend.ast.Visibility
import lymc.frontend.defaultCoreSpellings
import lymc.frontend.defaultLogicConnectiveSpellings
import lymc.signature.CallPhase
import lymc.signature.CallableSignature

/** Index the two declared heads before scheduling any bodies. The checked telescope must
 * confirm both identities, including when a library supplies this index without source. */
internal fun FunDecl.instanceAttachment(program: Program, scope: CallableSignatureScope): BindingQuery.Instances {
    fun invalid(reason: String): Nothing = throw LogicDiagnostic(span, "instance '$name' $reason")
    if (visibility != Visibility.PUBLIC || extensionMemberName != null || isGhost || tacticAnnotation != null ||
        decisionFor != null || intrinsic != null || parameterGroupSizes.isNotEmpty() ||
        params.size !in 1..2 || !params.last().isContext || params.count { it.isContext } != 1 ||
        params.any { it.isGhost }) {
        invalid("requires a public function with exactly one ordinary context parameter and at most one leading Nat index")
    }
    val references = scope.references(program)
    fun head(type: TypeAst): LName {
        val base = if (type is TypeAst.App) type.callee else type
        val spelling = (base as? TypeAst.Name)?.parts?.joinToString(".")
            ?: invalid("requires named source and result records")
        val owner = program.packageName
        return LName(references[spelling] ?: when {
            '.' in spelling -> spelling
            spelling in defaultCoreSpellings -> "lym.core.$spelling"
            spelling in defaultLogicConnectiveSpellings -> "lym.logic.$spelling"
            owner.isNullOrEmpty() -> spelling
            else -> "$owner.$spelling"
        })
    }
    return BindingQuery.Instances(head(params.last().type), head(returnType))
}

/** The same restrictions apply at explicit registration, source checking and module loading.
 * Only automatic registration requires a single premise and an exact source/target pair. */
fun checkInstanceType(
    type: LymTerm, signature: CallableSignature?, recordArity: (LName) -> Int?, outputs: (LName) -> Set<Int>,
    attachment: BindingQuery.Instances? = null, invalid: (String) -> Nothing,
): LName {
    if (signature == null || signature.phase != CallPhase.PROGRAM || signature.isValue ||
        signature.requirements.isNotEmpty() || signature.ghostParameters.isNotEmpty()) {
        invalid("requires a total function with no preconditions or ghost parameters")
    }
    val genericCount = signature.genericParameterCount
    val premiseCount = signature.contextParameters.size
    if (attachment != null && premiseCount != 1) invalid("requires exactly one source record")
    val inferredCount = signature.explicitParameterCount - premiseCount
    val hasIndex = inferredCount != genericCount
    if (hasIndex && (attachment == null || inferredCount != genericCount + 1 ||
            signature.contextParameters.singleOrNull() != inferredCount)) {
        invalid("requires only context parameters or one leading Nat index on an attached instance")
    }
    fun record(type: LymTerm): LName {
        val (head, arguments) = familyApplication(type)
        if (head == null || recordArity(head.name) != arguments.size) {
            invalid("requires checked record types for its premises and result")
        }
        return head.name
    }
    // A selected source has a fully known type, including its own output slots.
    // Its domain and the result below both live under the inferred prefix.
    var pinnedDomain: LymTerm? = null
    var rest = type
    repeat(signature.explicitParameterCount) { index ->
        val binder = rest as? LymTerm.Pi ?: invalid("requires a checked parameter telescope")
        if (index in genericCount until inferredCount && binder.domain != LymTerm.Const(CorePrelude.NAT)) {
            invalid("requires a Nat index before its context parameter")
        }
        if (index >= inferredCount) {
            val source = record(binder.domain)
            if (attachment != null) {
                if (attachment.source != source) invalid("has an inconsistent source record")
                pinnedDomain = binder.domain
            }
        }
        rest = binder.codomain
    }
    val result = rest.withoutInnerBinders(premiseCount) ?: invalid("cannot use a premise in its result type")
    val target = record(result)
    if (attachment != null && attachment.target != target) invalid("has an inconsistent result record")
    val hidden = outputs(target)
    val inputs = familyApplication(result).second.filterIndexed { index, _ -> index !in hidden }
    if (hasIndex && bound(0) !in inputs) invalid("requires its Nat index directly in the result inputs")
    val source = pinnedDomain
    if ((0 until inferredCount).any { slot ->
            source?.usesOuterBinder(slot) != true && inputs.none { it.usesOuterBinder(slot) }
        }) {
        val sources = if (attachment == null) "the result inputs" else "the result inputs and the source record"
        invalid("must determine its generic arguments from $sources")
    }
    return target
}
