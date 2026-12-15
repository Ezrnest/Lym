package lymc.elab

import lymc.core.CorePrelude
import lymc.core.LymTerm
import lymc.core.weaken
import lymc.frontend.ast.AssignStmt
import lymc.frontend.ast.Expr
import lymc.frontend.ast.ExprStmt
import lymc.frontend.ast.GhostStmt
import lymc.frontend.ast.Stmt
import lymc.frontend.ast.ValStmt
import lymc.frontend.ast.VarStmt

/** Versions share a declared type, even if an enclosing runtime local is later rebound. */
internal class GhostVariable(val name: String, private val type: LymTerm, private val depth: Int, private val width: Int) {
    fun typeAt(scope: LogicScope): LymTerm = type.weaken(scope.bindings.size - depth, under = width)
}

/**
 * Ghost updates are substitutions into the proof context. They never add a
 * runtime local, request or capture. A conditional joins each written value
 * with the same checked eliminator that interprets the user's proof.
 */
internal class GhostAssignments(private val terms: LogicTerms, carried: List<GhostVariable> = emptyList()) {
    private var owned: Set<GhostVariable> = carried.toSet()

    val hasVariables: Boolean get() = owned.isNotEmpty()

    fun statement(
        statement: Stmt, scope: LogicScope, witnessWidth: Int = 0, guard: (Expr) -> Pair<LogicScope, LymTerm>,
    ): LogicScope? = when (statement) {
        is GhostStmt -> Local(scope, witnessWidth).run { execute(statement.statement); current }
        is AssignStmt -> scope.ghostVariable(statement.name)?.let { Local(scope).run { execute(statement); current } }
        is ExprStmt -> {
            val condition = statement.expr as? Expr.If
            if (!hasVariables || condition == null || !proofBranches(condition, scope)) null else {
                // In ordinary control flow evaluate the guard once, before
                // either proof branch. An explicit ghost block is pure throughout.
                val (entered, value) = guard(condition.condition)
                val frame = entered.ghostLoop
                val opened = frame?.open(entered) ?: entered
                val width = frame?.width ?: 0
                val next = Local(opened, width).run { merge(condition, value.weaken(width)); current }
                frame?.save(entered, opened, next) ?: next
            }
        }
        else -> null
    }

    private fun proofBranches(condition: Expr.If, scope: LogicScope): Boolean {
        var changed = false
        fun branch(body: Expr): Boolean = when (body) {
            is Expr.UnitLiteral -> true
            is Expr.Block -> (body.result == null || body.result is Expr.UnitLiteral) && body.statements.all {
                when (it) {
                    is GhostStmt -> { changed = true; true }
                    is ValStmt -> it.isGhost
                    is AssignStmt -> (scope.ghostVariable(it.name) != null).also { ok -> if (ok) changed = true }
                    else -> false
                }
            }
            else -> false
        }
        return branch(condition.thenBranch) && branch(condition.elseBranch) && changed
    }

    private inner class Local(var current: LogicScope, private val witnessWidth: Int = 0) {
        private val written = linkedMapOf<GhostVariable, LymTerm>()

        private fun assign(variable: GhostVariable, value: LymTerm) {
            current = current.withGhostVariable(variable, value)
            written[variable] = value
        }

        fun execute(statement: Stmt) {
            when (statement) {
                is GhostStmt -> execute(statement.statement)
                is VarStmt -> {
                    if (current.hasLocalName(statement.name)) {
                        throw LogicDiagnostic(statement.span, "ghost variable '${statement.name}' shadows an existing binding")
                    }
                    val type = statement.type?.let { terms.localTypeAnnotation(it, current) }
                    val (value, actual) = terms.checkedGhostInitializer(statement.value, current, type)
                    val variable = GhostVariable(statement.name, actual, current.bindings.size, witnessWidth)
                    owned += variable
                    current = current.withGhostVariable(variable, value)
                }
                is AssignStmt -> {
                    val variable = current.ghostVariable(statement.name)
                        ?: throw LogicDiagnostic(statement.span, "a ghost assignment needs a mutable ghost local '${statement.name}'")
                    if (variable !in owned) {
                        throw LogicDiagnostic(statement.span, "a ghost update needs a proof of its enclosing control-flow transition")
                    }
                    val (value, _) = terms.checkedGhostInitializer(statement.value, current, variable.typeAt(current))
                    assign(variable, value)
                }
                is ValStmt -> {
                    val annotation = statement.type?.let { terms.localTypeAnnotation(it, current) }
                    val (value, type) = terms.checkedGhostInitializer(statement.value, current, annotation)
                    current = terms.bindGhostAlias(current, statement.name, value, type)
                }
                is ExprStmt -> expression(statement.expr)
                else -> throw LogicDiagnostic(statement.span, "a ghost block only admits pure local bindings, checks and updates")
            }
        }

        fun expression(body: Expr) {
            when (body) {
                is Expr.Block -> {
                    val inner = Local(current)
                    for (step in body.statements) inner.execute(step)
                    body.result?.let(inner::expression)
                    for ((variable, value) in inner.written) {
                        if (current.ghostVariable(variable.name) === variable) assign(variable, value)
                    }
                }
                is Expr.If -> merge(body)
                is Expr.Check -> current = current.withFact(terms.checkLocalProof(body, current, terms.checkGoal(body, current)))
                is Expr.UnitLiteral -> Unit
                else -> throw LogicDiagnostic(body.span, "a ghost block requires a pure check or local update")
            }
        }

        fun merge(condition: Expr.If, guard: LymTerm? = null) {
            val input = current
            val lookup = if (guard == null) input else input.withAlias("\$guard", guard, isGhost = true)
            val split = if (guard == null) condition else condition.copy(condition = Expr.Name("\$guard", condition.condition.span))
            val targets = mutableSetOf<String>()
            fun scan(statement: Stmt) {
                when (statement) {
                    is GhostStmt -> scan(statement.statement)
                    is AssignStmt -> targets += statement.name
                    is ExprStmt -> when (val e = statement.expr) {
                        is Expr.Block -> {
                            e.statements.forEach(::scan)
                            e.result?.let { scan(ExprStmt(it, it.span)) }
                        }
                        is Expr.If -> {
                            scan(ExprStmt(e.thenBranch, e.thenBranch.span))
                            scan(ExprStmt(e.elseBranch, e.elseBranch.span))
                        }
                        else -> Unit
                    }
                    else -> Unit
                }
            }
            scan(ExprStmt(condition, condition.span))
            val outputs = targets.mapNotNull(input::ghostVariable)
            // Motives for different result types may generalize different
            // binders. Reuse an arm only with the very same local telescope.
            val arms = java.util.IdentityHashMap<Expr, Pair<LogicScope, Local>>()
            fun join(variable: GhostVariable?): LymTerm {
                val type = variable?.typeAt(input) ?: CorePrelude.unitType()
                return terms.logicalConditional(split, lookup, type) { body, branch, _ ->
                    val result = arms[body]?.takeIf { it.first.context == branch.context }?.second
                        ?: Local(branch).also { it.expression(body); arms[body] = branch to it }
                    if (variable == null) LymTerm.Const(CorePrelude.UNIT.child("unit"))
                    else result.written[variable] ?: checkNotNull(branch.local(variable.name))
                }
            }
            // Even a branch that does not change outer locals must type-check.
            if (outputs.isEmpty()) join(null)
            for (variable in outputs) assign(variable, join(variable))
        }
    }
}
