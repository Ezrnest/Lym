package lymc.elab

import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.prop
import lymc.core.type
import lymc.core.weaken
import lymc.frontend.ast.CallableSpec
import lymc.frontend.ast.Expr
import lymc.sir.SirAccessPath

/** null denotes no bound. In particular it differs from an empty set. */
internal class DeclaredAccessBounds(val reads: List<SirAccessPath>?, val modifies: List<SirAccessPath>?)

internal fun CallableSpec.accessBounds(
    parameters: LogicScope, terms: LogicTerms, kernel: CoreTypeQueries,
    paths: (Expr, String) -> List<SirAccessPath>,
): DeclaredAccessBounds {
    val expression = effects ?: return DeclaredAccessBounds(
        reads?.places?.flatMap { paths(it, "reads") }?.distinct(),
        modifies?.places?.flatMap { paths(it, "modifies") }?.distinct())
    check(reads == null && modifies == null)
    val family = LName("lym.program.semantics.Effect")
    if (kernel.environment.lookupInductive(family) == null) throw LogicPendingDeclaration(family, expression.span)
    val address = LymTerm.Const(LName("lym.program.computation.PlaceAddress"))

    // Check the library expression in an arbitrary world. Each bracketed
    // footprint is a fresh predicate, even if some of the paths may alias.
    val world = parameters.bindings.size
    var scope = parameters.extend(null, type(0), isGhost = true)
    val sources = mutableMapOf<Int, List<SirAccessPath>>()
    fun bind(value: Expr): Expr = when (value) {
        is Expr.ListLiteral -> {
            val position = scope.bindings.size
            val name = "\$places$position"
            sources[position] = value.elements.flatMap { paths(it, "effects") }
            val location = LymTerm.App(address, scope.valueAt(world))
            scope = scope.extend(name, LymTerm.Pi(location, prop()), isGhost = true)
            Expr.Name(name, value.span)
        }
        is Expr.Call -> value.copy(args = value.args.map(::bind))
        else -> value
    }
    val body = bind(expression)
    val system = scope.valueAt(world)
    val expected = LymTerm.App(LymTerm.Const(family), system)
    val effect = terms.expr(body, scope, expected)
    kernel.checkTerm(scope.context, effect, expected)

    // Interpret each predicate at a fresh location. Only membership in the
    // original inputs at that same location can contribute a finite bound.
    val at = scope.context.extend(null, LymTerm.App(address, system))
    fun resolve(field: String): List<SirAccessPath>? {
        val accessor = terms.effectArgumentAccessor(family.child(field), expression.span)
        val project = LymTerm.App(LymTerm.Const(accessor), system)
        val predicate = LymTerm.App(project, effect)
        val pending = ArrayDeque<LymTerm>()
        val membership = LymTerm.App(predicate.weaken(1), bound(0))
        kernel.checkTerm(at, membership, prop())
        pending.add(membership)
        val seen = hashSetOf<LymTerm>()
        val result = linkedSetOf<SirAccessPath>()
        while (pending.isNotEmpty()) {
            val current = pending.removeLast()
            if (!seen.add(current)) continue
            val clause = kernel.whnf(at, current)
            if (clause == CorePrelude.falseType()) continue
            if (clause == LymTerm.Const(LName("lym.core.True"))) return null
            val variable = (clause as? LymTerm.App)?.function as? LymTerm.BVar
            if (variable != null && clause.argument == bound(0)) {
                val bound = sources[at.size - 1 - variable.index]
                if (bound != null) {
                    result.addAll(bound)
                    continue
                }
            }
            val (head, operands) = familyApplication(clause)
            if (head?.name != LName("lym.logic.Or") || operands.size != 2) {
                throw LogicDiagnostic(expression.span,
                    "#effects needs a visible $field bound built from entry footprints, unions, all places or no places")
            }
            pending.add(operands[1])
            pending.add(operands[0])
        }
        return result.toList()
    }
    return DeclaredAccessBounds(resolve("reads"), resolve("modifies"))
}
