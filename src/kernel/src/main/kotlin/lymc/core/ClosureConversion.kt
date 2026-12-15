package lymc.core

/**
 * Decides positive congruences of well-typed terms using weak-head closures.
 * A local beta or let step extends the captured environment. Neither stepping
 * under a binder nor inspecting one operand copies its siblings. Unresolved
 * equations (including eta and native computation) go to typed conversion.
 */
internal class ClosureConversion(
    private val unfold: (LymTerm.Const) -> LymTerm?,
    private val recursor: (LName) -> CoreRecursor?,
    private val proofParameter: (LymTerm.Const, Int) -> Boolean,
    private val limit: Int,
    private val projection: (LymTerm.Proj) -> LymTerm,
    private val charge: () -> Unit,
) {
    private companion object {
        const val MEMO_SIZE = 128
    }

    private sealed interface Environment

    /** All actuals are in the ambient scope, unlike a local let or beta binding. */
    private class Actuals(private val arguments: List<LymTerm>, start: Int, private val end: Int) : Environment {
        val size = end - start
        operator fun get(index: Int): LymTerm? = if (index < size) arguments[end - 1 - index] else null
    }

    private class Binding(
        val parent: Environment?,
        val level: Int,
        val value: LymTerm? = null,
        val valueEnv: Environment? = null,
    ) : Environment

    /** A captured operand and the remaining operands in call order. */
    private class Operand(val term: LymTerm, val env: Environment?, val next: Operand?) {
        val size: Int = 1 + (next?.size ?: 0)

        fun drop(count: Int): Operand? {
            var tail: Operand? = this
            repeat(count) { tail = checkNotNull(tail).next }
            return tail
        }
    }

    /** A bound variable is identified by its absolute level. */
    private class Head(
        val term: LymTerm,
        val env: Environment?,
        val arguments: Operand?,
        val variable: Int = 0,
    ) {
        val arity: Int get() = arguments?.size ?: 0
    }

    private class Equation(
        val left: LymTerm,
        val leftEnv: Environment?,
        val right: LymTerm,
        val rightEnv: Environment?,
        val depth: Int,
    ) {
        fun matches(left: LymTerm, leftEnv: Environment?, right: LymTerm, rightEnv: Environment?, depth: Int): Boolean =
            this.left === left && this.leftEnv === leftEnv &&
                this.right === right && this.rightEnv === rightEnv && this.depth == depth
    }

    // A closure retains its entire lexical environment. Keep only a small
    // direct-mapped set of completed equations for diamonds in the proof DAG.
    private var completed: Array<Equation?>? = null
    private var remaining = 0

    private fun scopeOf(term: LymTerm, env: Environment?): Environment? =
        if (env == null || term.maxLooseBVarIndex < 0) null else env

    /** Actuals are in the ambient scope, in telescope order from outermost to innermost. */
    fun equal(
        left: LymTerm, right: LymTerm, arguments: List<LymTerm> = emptyList(), start: Int = 0, end: Int = 0,
    ): Boolean {
        remaining = limit
        val env = if (start < end && right.maxLooseBVarIndex >= 0) {
            if (!step()) return false
            Actuals(arguments, start, end)
        } else null
        return try {
            compare(left, null, right, env, 0)
        } finally {
            // Neither captured terms nor equalities can cross a conversion scope.
            completed?.fill(null)
        }
    }

    /** Scheduling hint only. The kernel still reduces both complete applications.
     * A saturated accessor is a parameter telescope followed by a recursor awaiting
     * its target. Probe through transparent wrappers, stopping at the constructor. */
    fun projectsFields(body: LymTerm, arity: Int, left: LymTerm, right: LymTerm): Boolean {
        remaining = limit
        var computation = body
        repeat(arity - 1) {
            if (!step()) return false
            computation = (computation as? LymTerm.Lam)?.body ?: return false
        }
        if (computation !is LymTerm.App) return false
        val projection = expose(computation, null) ?: return false
        val head = projection.term as? LymTerm.Const ?: return false
        val rule = recursor(head.name) ?: return false
        if (projection.arity != rule.targetArgumentOffset || head.levels.size != rule.universeParameters.size) return false
        val case = rule.constructorCases.singleOrNull() ?: return false
        val branch = projection.arguments?.drop(rule.caseArgumentOffset) ?: return false
        if (LymInductionRecursion.directCaseField(case, branch.term) == null) return false
        fun concrete(term: LymTerm): Boolean {
            var receiver = expose(term, null) ?: return false
            while (step()) {
                if ((receiver.term as? LymTerm.Const)?.name == case.constructorName)
                    return receiver.arity == rule.parameterCount + case.fieldCount
                receiver = advance(receiver, 0) ?: return false
            }
            return false
        }
        return concrete(left) && concrete(right)
    }

    private fun step(): Boolean {
        charge()
        return remaining-- > 0
    }

    private fun expose(
        initial: LymTerm, captured: Environment?, pending: Operand? = null,
    ): Head? {
        // Walking the head visits applications in reverse call order.
        // Prepending each operand keeps its scope with it and shares the tail.
        var term = initial
        var scope = captured
        var arguments = pending
        while (step()) {
            when (term) {
                is LymTerm.App -> {
                    val argument = term.argument
                    val actual = if (scope is Actuals && argument is LymTerm.BVar) scope[argument.index] else null
                    arguments = if (actual != null) Operand(actual, null, arguments)
                    else Operand(argument, scopeOf(argument, scope), arguments)
                    term = term.function
                    scope = scopeOf(term, scope)
                }
                is LymTerm.Let -> {
                    scope = Binding(scope, 0, term.value, scopeOf(term.value, scope))
                    term = term.body
                }
                is LymTerm.Lam -> {
                    val argument = arguments ?: return Head(term, scope, null)
                    scope = Binding(scope, 0, argument.term, argument.env)
                    arguments = argument.next
                    term = term.body
                }
                is LymTerm.BVar -> {
                    var env = scope
                    var index = term.index
                    while (env is Binding && index > 0) {
                        if (!step()) return null
                        env = env.parent
                        index--
                    }
                    // Negative levels refer to the ambient context of this comparison.
                    when (env) {
                        null -> return Head(term, scope, arguments, -1 - index)
                        is Actuals -> {
                            term = env[index] ?: return Head(term, scope, arguments, -1 - (index - env.size))
                            scope = null
                        }
                        is Binding -> {
                            term = env.value ?: return Head(term, scope, arguments, env.level)
                            scope = env.valueEnv
                        }
                    }
                }
                else -> return Head(term, scope, arguments)
            }
        }
        return null
    }

    private fun sameClosure(left: LymTerm, leftEnv: Environment?, right: LymTerm, rightEnv: Environment?): Boolean {
        if (left === right && leftEnv === rightEnv) return true
        if (left.maxLooseBVarIndex != right.maxLooseBVarIndex) return false
        // The subterm can use only this prefix of the two environments. Under a
        // chain of binders, siblings can depend on different outer actuals even
        // when all variables of the subterm are bound at the same levels.
        var first = leftEnv
        var second = rightEnv
        var index = left.maxLooseBVarIndex
        while (first !== second && index-- >= 0) {
            if (first !is Binding || second !is Binding || first.value != null || second.value != null ||
                first.level != second.level) return false
            first = first.parent
            second = second.parent
        }
        return left.sameStructure(right)
    }

    private fun compare(left: LymTerm, leftEnv: Environment?, right: LymTerm, rightEnv: Environment?, depth: Int): Boolean =
        sameClosure(left, leftEnv, right, rightEnv) || compareByReduction(left, leftEnv, right, rightEnv, depth)

    private fun compareByReduction(
        left: LymTerm, leftEnv: Environment?, right: LymTerm, rightEnv: Environment?, depth: Int,
    ): Boolean {
        val start = remaining
        if (depth >= 128 || !step()) return false
        // The root cannot recur at the same depth.
        val slot = if (depth == 0) 0 else {
            val hash = (31 * System.identityHashCode(left) + System.identityHashCode(leftEnv)) * 31 +
                37 * System.identityHashCode(right) + System.identityHashCode(rightEnv) + depth
            val index = hash and (MEMO_SIZE - 1)
            if (completed?.get(index)?.matches(left, leftEnv, right, rightEnv, depth) == true) return true
            index
        }
        var a = expose(left, leftEnv) ?: return false
        var b = expose(right, rightEnv) ?: return false
        while (step()) {
            val commonConstant = sameConstant(a, b)
            if (congruent(a, b, depth, commonConstant)) {
                // An immediate match costs four steps
                // (compare, two head inspections, congruence). Keep longer reductions.
                if (depth == 0 || start - remaining <= 4) return true
                val equations = completed ?: arrayOfNulls<Equation>(MEMO_SIZE).also { completed = it }
                equations[slot] = Equation(left, leftEnv, right, rightEnv, depth)
                return true
            }
            // The common head can discard a differing argument. Typed conversion
            // can decide that after inspecting its domain. Expanding it independently
            // on both sides here would duplicate the same declaration body.
            if (commonConstant) return false
            // Each reduction below is an ordinary delta or iota step. Try a
            // common head after one side moves so aliases do not force both bodies.
            val nextA = advance(a, depth)
            if (nextA != null && sameConstant(nextA, b)) {
                a = nextA
                continue
            }
            val nextB = advance(b, depth)
            if (nextA == null && nextB == null) return false
            if (nextB != null && sameConstant(a, nextB)) b = nextB else {
                a = nextA ?: a
                b = nextB ?: b
            }
        }
        return false
    }

    private fun sameConstant(left: Head, right: Head): Boolean {
        val x = left.term as? LymTerm.Const ?: return false
        val y = right.term as? LymTerm.Const ?: return false
        return x.name == y.name && left.arity == right.arity && equivalentLevels(x.levels, y.levels)
    }

    private fun congruent(a: Head, b: Head, depth: Int, commonConstant: Boolean): Boolean {
        if (a.arity != b.arity) return false
        val x = a.term
        val y = b.term
        val same = when {
            x is LymTerm.BVar -> y is LymTerm.BVar && a.variable == b.variable
            x is LymTerm.Const -> commonConstant
            x is LymTerm.Sort && y is LymTerm.Sort -> x.level.equivalentTo(y.level)
            x is LymTerm.Literal && y is LymTerm.Literal -> x.value == y.value
            x is LymTerm.Lam && y is LymTerm.Lam ->
                compareBinder(a.env, b.env, x.domain, y.domain, x.body, y.body, depth)
            x is LymTerm.Pi && y is LymTerm.Pi ->
                compareBinder(a.env, b.env, x.domain, y.domain, x.codomain, y.codomain, depth)
            x is LymTerm.Proj && y is LymTerm.Proj ->
                x.structureName == y.structureName && x.fieldName == y.fieldName &&
                    compare(x.target, scopeOf(x.target, a.env), y.target, scopeOf(y.target, b.env), depth + 1)
            else -> false
        }
        if (!same) return false
        var leftArgs = a.arguments
        var rightArgs = b.arguments
        for (i in 0 until a.arity) {
            val first = checkNotNull(leftArgs)
            val second = checkNotNull(rightArgs)
            leftArgs = first.next
            rightArgs = second.next
            if (sameClosure(first.term, first.env, second.term, second.env)) continue
            // Previous operands agree and both applications were checked. Only
            // an instantiated proof parameter can discharge the comparison here.
            if (x is LymTerm.Const && proofParameter(x, i)) continue
            if (!compareByReduction(first.term, first.env, second.term, second.env, depth + 1)) return false
        }
        return true
    }

    private fun compareBinder(
        leftEnv: Environment?, rightEnv: Environment?, domain: LymTerm, otherDomain: LymTerm,
        body: LymTerm, otherBody: LymTerm, depth: Int,
    ): Boolean {
        if (!compare(domain, scopeOf(domain, leftEnv), otherDomain, scopeOf(otherDomain, rightEnv), depth + 1)) return false
        // A body using only the new binder is independent of every outer actual.
        val leftParent = if (body.maxLooseBVarIndex > 0) leftEnv else null
        val rightParent = if (otherBody.maxLooseBVarIndex > 0) rightEnv else null
        val first = Binding(leftParent, depth)
        val second = if (leftParent === rightParent) first else Binding(rightParent, depth)
        return compare(body, first, otherBody, second, depth + 1)
    }

    private fun advance(head: Head, depth: Int): Head? {
        val term = head.term
        if (term is LymTerm.Proj) {
            val projected = projection(term)
            return expose(projected, scopeOf(projected, head.env), head.arguments)
        }
        val constant = term as? LymTerm.Const ?: return null
        unfold(constant)?.let { return expose(it, null, head.arguments) }
        val rule = recursor(constant.name) ?: return null
        val operands = head.arguments ?: return null
        if (depth >= 128 || constant.levels.size != rule.universeParameters.size ||
            operands.size < rule.fixedArgumentCount) return null
        val scrutinee = checkNotNull(operands.drop(rule.targetArgumentOffset))
        var target = expose(scrutinee.term, scrutinee.env) ?: return null
        while (step()) {
            val constructor = target.term as? LymTerm.Const ?: return null
            val index = rule.constructorCaseIndex(constructor.name)
            if (index == null) {
                target = advance(target, depth + 1) ?: return null
                continue
            }
            val case = rule.constructorCases[index]
            if (case.inductiveName != rule.inductiveName || case.recursiveFields.isNotEmpty() ||
                target.arity != rule.parameterCount + case.fieldCount) return null
            // The scrutinee is the last required operand. Preserve the caller's
            // remaining operands after the constructor fields of the case.
            val fields = target.arguments?.drop(rule.parameterCount)
            val arguments = prepend(fields, scrutinee.next)
            val handler = checkNotNull(operands.drop(rule.caseArgumentOffset + index))
            return expose(handler.term, handler.env, arguments)
        }
        return null
    }

    private fun prepend(prefix: Operand?, tail: Operand?): Operand? {
        if (prefix == null) return tail
        if (tail == null) return prefix

        val fields = ArrayList<Operand>(prefix.size)
        var current: Operand? = prefix
        while (current != null) {
            fields += current
            current = current.next
        }
        var result: Operand = tail
        for (index in fields.indices.reversed()) {
            val field = fields[index]
            result = Operand(field.term, field.env, result)
        }
        return result
    }
}
