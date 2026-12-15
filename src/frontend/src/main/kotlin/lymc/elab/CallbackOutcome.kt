package lymc.elab

import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.signature.preludeName
import lymc.frontend.SourceSpan
import lymc.frontend.ast.*
import lymc.sir.EffectCallbackType
import lymc.sir.NominalUpcast

/**
 * An exceptional handle still selects a worker with a checked normal-exit receipt.
 * The worker transports the very same exception object in the declared sum of
 * exception roots. The call site rethrows it in the caller's own failure region.
 */
internal class CallbackOutcome private constructor(val errors: List<LName>, val carrier: LymTerm) {
    fun packet(value: LymTerm, rank: CoreLevel): LymTerm =
        LymTerm.App(LymTerm.App(LymTerm.Const(CorePrelude.RESULT, listOf(rank, level(0))), value), carrier)

    fun valueType(packet: LymTerm, span: SourceSpan): LymTerm {
        val result = packet as? LymTerm.App
        val applied = result?.function as? LymTerm.App
        if (result?.argument != carrier || applied == null || (applied.function as? LymTerm.Const)?.name != CorePrelude.RESULT) {
            throw LogicDiagnostic(span, "an exceptional callback must return its checked outcome packet")
        }
        return applied.argument
    }

    /** Turn one source clause into a predicate on the worker's tagged reply.
     * Its payload binder is inside the observations in each selected arm. */
    fun post(
        span: SourceSpan, claim: LymTerm, count: Int,
        result: LymTerm, rank: CoreLevel, exception: LymTerm.Const?, upcast: (LymTerm, LymTerm) -> NominalUpcast?,
    ): LymTerm {
        fun cases(left: LymTerm, right: LymTerm, level: CoreLevel, subject: LymTerm, ok: LymTerm, err: LymTerm): LymTerm {
            val head: LymTerm = LymTerm.Const(predicate, listOf(level))
            return listOf(left, right, subject, LymTerm.Lam(left, ok), LymTerm.Lam(right, err)).fold(head, LymTerm::App)
        }
        fun selected(payload: LymTerm, depth: Int): LymTerm {
            val fields = (count - 1 downTo 0).map { bound(depth + it) }
            return claim.weaken(count + 1 + depth, under = count + 1).instantiateArguments(listOf(payload) + fields)
        }
        fun raised(type: LymTerm, depth: Int): LymTerm {
            if (exception == null) return LymTerm.Const(truth)
            if (!claim.usesOuterBinder(count)) return selected(bound(0), depth)
            if (type is LymTerm.App) {
                val left = (type.function as LymTerm.App).argument
                return cases(left, type.argument, level(0), bound(0), raised(left, depth + 1), raised(type.argument, depth + 1))
            }
            val value = if (type == exception) bound(0) else
                upcast(type, exception)?.apply(bound(0))
                    ?: throw LogicDiagnostic(span, "the caught exception cannot be viewed at the callback's public exception bound")
            return selected(value, depth)
        }
        val returned = if (exception == null) selected(bound(0), 1) else LymTerm.Const(truth)
        return cases(result.weaken(count + 1), carrier, rank, bound(count), returned, raised(carrier, 1))
    }

    /** Reuse the same exception injection for an early exit from a guarded application. */
    class ProtectedBody(val expression: Expr.Try, private val errors: List<LName>) {
        fun workerFailure(error: LName, lineage: List<LName>): WhenCase? {
            val index = errors.indexOfFirst { it == error || it in lineage }
            if (index <= 0) return null // The outer handler already receives runtime failures.
            val arm = expression.handlers[index]
            return arm.copy(body = Expr.Block(listOf(ReturnStmt(arm.body, arm.span)), null, arm.span))
        }
    }

    fun protect(source: Expr, typeName: (LName) -> TypeAst): ProtectedBody {
        val body = if (source is Expr.Block) source else Expr.Block(emptyList(), source, source.span)
        val handlers = errors.mapIndexed { index, error ->
            val name = "\$caught$index"
            val binding = Pattern.Binding(name, source.span, typeName(error))
            var value: Expr = Expr.Name(name, source.span)
            if (index != 0) value = result(false, value)
            repeat(errors.lastIndex - index) { value = result(true, value) }
            WhenCase(binding, result(false, value), source.span)
        }
        return ProtectedBody(Expr.Try(wrapBlock(body, true), handlers, source.span), errors)
    }

    /** Wrap only the exits of this literal, never a return belonging to a nested function. */
    private fun wrapBlock(block: Expr.Block, tail: Boolean): Expr.Block {
        val statements = block.statements.map { statement ->
            when (statement) {
                is ReturnStmt -> statement.copy(value = result(true, statement.value ?: Expr.UnitLiteral(statement.span)))
                is ExprStmt -> statement.copy(expr = wrap(statement.expr, false))
                is WhileStmt -> statement.copy(body = wrapBlock(statement.body, false))
                is ForStmt -> statement.copy(body = wrapBlock(statement.body, false))
                else -> statement
            }
        }
        val value = block.result?.let { wrap(it, tail) }
            ?: if (tail && statements.lastOrNull() !is ReturnStmt) result(true, Expr.UnitLiteral(block.span)) else null
        return block.copy(statements = statements, result = value)
    }

    private fun wrap(expression: Expr, tail: Boolean): Expr = when (expression) {
        is Expr.Block -> wrapBlock(expression, tail)
        is Expr.If -> expression.copy(thenBranch = wrap(expression.thenBranch, tail), elseBranch = wrap(expression.elseBranch, tail))
        is Expr.When -> expression.copy(cases = expression.cases.map { it.copy(body = wrap(it.body, tail)) })
        is Expr.Try -> expression.copy(body = wrapBlock(expression.body, tail), handlers = expression.handlers.map {
            it.copy(body = wrap(it.body, tail))
        }, finalizer = expression.finalizer?.let { wrapBlock(it, false) })
        is Expr.WithContext -> expression.copy(body = wrap(expression.body, tail))
        is Expr.Throw -> expression
        else -> if (tail) result(true, expression) else expression
    }

    private fun result(normal: Boolean, value: Expr): Expr.Call {
        val name = if (normal) "lym.core.Result.ok" else "lym.core.Result.err"
        return Expr.Call(Expr.Name(name, value.span), listOf(value), value.span)
    }

    fun resume(subject: Expr.Name): Expr.When {
        val span = subject.span
        fun split(value: Expr, depth: Int): Expr.When {
            fun branch(name: String, body: (Expr.Name) -> Expr): WhenCase {
                val slot = "\$outcome$depth$name"
                val pattern = Pattern.Constructor(name, listOf(Pattern.Binding(slot, span)), span)
                return WhenCase(pattern, body(Expr.Name(slot, span)), span)
            }
            val normal = branch("ok") {
                when (depth) {
                    0 -> it
                    errors.lastIndex -> Expr.Throw(it, span)
                    else -> split(it, depth + 1)
                }
            }
            val failed = branch("err") {
                if (depth == 0 && errors.size > 1) split(it, 1) else Expr.Throw(it, span)
            }
            return Expr.When(value, listOf(normal, failed), span)
        }
        return split(subject, 0)
    }

    companion object {
        val predicate = preludeName("lym.program.computation.callbackResultPost")
        val truth = LName("lym.core.True")

        fun forBound(index: LymTerm, contracted: Boolean = EffectCallbackType.hasPosts(index)): CallbackOutcome? {
            val bound = EffectCallbackType.exceptionBound(index)
            if (bound !is LymTerm.App && !(contracted && bound == EffectCallbackType.runtimeError)) return null
            val names = mutableListOf<LName>()
            var current: LymTerm = bound
            while (current is LymTerm.App) {
                val part = current.function as? LymTerm.App ?: return null
                if ((part.function as? LymTerm.Const)?.name != CorePrelude.RESULT) return null
                names += (current.argument as? LymTerm.Const)?.name ?: return null
                current = part.argument
            }
            if (current != EffectCallbackType.runtimeError) return null
            names += EffectCallbackType.runtimeError.name
            return CallbackOutcome(names.asReversed(), bound)
        }
    }
}
