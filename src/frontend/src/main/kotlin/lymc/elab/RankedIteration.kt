package lymc.elab

import lymc.frontend.ast.AssignStmt
import lymc.frontend.ast.DecreaseClause
import lymc.frontend.ast.Expr
import lymc.frontend.ast.ExprStmt
import lymc.frontend.ast.ForStmt
import lymc.frontend.ast.Pattern
import lymc.frontend.ast.ProofBlock
import lymc.frontend.ast.ProofStmt
import lymc.frontend.ast.Stmt
import lymc.frontend.ast.ValStmt
import lymc.frontend.ast.WhileStmt

/** All generated calls are projections of the single selected value. The ordinary
 * measured-loop checker checks the guard, descent, user invariants and all exits. */
internal fun ForStmt.rankedLoop(view: Expr.Name, cursor: Expr.Name): WhileStmt {
    val at = span
    fun name(value: String) = Expr.Name(value, at)
    fun field(value: String, vararg args: Expr) = Expr.Call(Expr.Field(view, value, at), args.toList(), at)
    fun action(tactic: String, vararg args: Expr) =
        ProofBlock(listOf(ProofStmt.Action(tactic, Expr.Call(name(tactic), args.toList(), at), null, null, at)), at)
    val old = name(progress?.position ?: cursor.value + "Before")
    val edge = name(yielded?.evidence ?: cursor.value + "Live")
    val more = field("more", cursor)
    val advance = field("advance", cursor)
    val measure = field("rank", cursor)
    val live = Expr.Check(Expr.Binary(more, "==", Expr.BoolLiteral(true, at), at), action("assumption"), at)
    val smaller = Expr.Call(name("lym.math.nat.order.Lt"), listOf(field("rank", advance), measure), at)
    val descent = Expr.Check(smaller, action("exact", field("descends", cursor, edge)), at)
    val prefix = buildList<Stmt> {
        add(ValStmt(edge.value, null, live, false, at))
        add(ExprStmt(descent, at))
        if (progress?.position == null) add(ValStmt(old.value, null, cursor, false, at))
        // Advance before the body, even if it leaves via a continue through finally.
        add(AssignStmt(cursor.value, advance, at))
        yielded?.next?.let { add(ValStmt(it, null, cursor, false, at)) }
        val value = field("item", old, cursor)
        when (val binder = pattern) {
            is Pattern.Binding -> add(ValStmt(binder.name, null, value, false, at))
            is Pattern.Wildcard -> add(ExprStmt(value, at))
            else -> throw LogicDiagnostic(binder.span, "a ranked traversal needs a variable or wildcard")
        }
    }
    return WhileStmt(more, contracts, body.copy(statements = prefix + body.statements), at, DecreaseClause(measure, at))
}
