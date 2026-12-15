package lymc.core

/** Type queries used to construct candidates for independent checking. */
class CoreTypeQueries internal constructor(private val kernel: LymKernel) {
    val environment: LymEnvironment get() = kernel.environment

    fun infer(context: CoreContext, term: LymTerm): LymTerm = kernel.infer(context, term)

    fun whnf(context: CoreContext, term: LymTerm): LymTerm = kernel.whnf(context, term)

    /** Substitute the initial let telescope without unfolding the resulting head. */
    fun reduceHeadLets(term: LymTerm.Let): LymTerm = kernel.reduceHeadLets(term)

    fun hasVisibleEquation(name: LName): Boolean = kernel.hasVisibleEquation(name)

    fun implementationQueries(implementation: CheckedCoreImplementation): CoreTypeQueries =
        kernel.implementationQueries(implementation)

    fun normalizeType(context: CoreContext, type: LymTerm): LymTerm = kernel.normalizeType(context, type)

    /** Compare Core syntax without unfolding declarations. */
    fun hasSameStructure(left: LymTerm, right: LymTerm): Boolean = left.sameStructure(right)

    /** Bound a group of optional queries without changing the kernel's acceptance rules. */
    fun <T> withNormalizationBudget(maxTransformNodes: Int, maxSteps: Int, action: () -> T): T =
        normalizationBudget(maxTransformNodes, maxSteps).run(action)

    /** Give several separate optional queries one cumulative allowance. */
    fun normalizationBudget(maxTransformNodes: Int, maxSteps: Int): CoreNormalizationBudget =
        CoreNormalizationBudget(kernel, maxTransformNodes, maxSteps)

    fun isTypeDefEq(context: CoreContext, left: LymTerm, right: LymTerm): Boolean =
        kernel.isTypeDefEq(context, left, right)

    fun isDefEq(context: CoreContext, type: LymTerm, left: LymTerm, right: LymTerm): Boolean =
        kernel.isDefEq(context, type, left, right)

    fun isTypeBinding(context: CoreContext, type: LymTerm): Boolean = kernel.isTypeBinding(context, type)

    /** Inspect the same constructor view used by recursor reduction, including compact literals. */
    fun constructorView(context: CoreContext, recursor: CoreRecursor, value: LymTerm): CoreConstructorView? {
        val spine = kernel.recursorTargetSpine(kernel.whnf(context, value), recursor)
        val name = (spine.head as? LymTerm.Const)?.name ?: return null
        val index = recursor.constructorCaseIndex(name) ?: return null
        val case = recursor.constructorCases[index]
        if (case.inductiveName != recursor.inductiveName || spine.arguments.size != recursor.parameterCount + case.fieldCount) return null
        return CoreConstructorView(name, spine.arguments.drop(recursor.parameterCount))
    }

    fun checkTerm(context: CoreContext, term: LymTerm, expected: LymTerm) {
        kernel.checkTerm(context, term, expected)
    }
}

class CoreConstructorView internal constructor(val name: LName, val fields: List<LymTerm>)

class CoreNormalizationBudget internal constructor(
    private val kernel: LymKernel, private val maxTransformNodes: Int, maxSteps: Int,
    private val parent: CoreNormalizationBudget? = null,
) {
    init {
        require(maxTransformNodes > 0 && maxSteps > 0)
    }

    private val steps = CoreTransformBudget(maxSteps)
    private var running = false
    val exhausted: Boolean get() = steps.exhausted
    val remainingSteps: Int get() = steps.remaining

    fun child(maxTransformNodes: Int, maxSteps: Int): CoreNormalizationBudget =
        CoreNormalizationBudget(kernel, maxTransformNodes, maxSteps, this)

    /** Charge even sign splits in a symbolic comparison to the optional query's allowance. */
    fun levelLeq(left: CoreLevel, right: CoreLevel): Boolean = normalizationQuery {
        whileActive { compareLevels(left, right, equality = false) { kernel.chargeSpeculativeNormalization(1) } }
    }

    fun charge(work: Int) = normalizationQuery {
        require(work >= 0)
        if (running) kernel.chargeSpeculativeNormalization(work)
        else whileActive { kernel.chargeSpeculativeNormalization(work) }
    }

    fun <T> run(action: () -> T): T = normalizationQuery {
        check(!running) { "a normalization budget cannot be entered recursively" }
        whileActive(action)
    }

    private fun <T> whileActive(action: () -> T): T {
        if (running) return action()
        fun enter(): T {
            running = true
            return try {
                kernel.withSpeculativeNormalizationBudget(maxTransformNodes, steps, action)
            } finally {
                running = false
            }
        }
        return if (parent == null) enter() else parent.whileActive(::enter)
    }
}

private inline fun <T> normalizationQuery(action: () -> T): T = try {
    action()
} catch (_: CoreTransformBudgetExceeded) {
    throw CoreKernelException("normalization budget exhausted")
}

/** Includes both sorts and functions whose result is a sort. */
fun LymKernel.isTypeBinding(outer: CoreContext, type: LymTerm): Boolean {
    var context = outer
    var shape = whnf(context, type)
    while (shape is LymTerm.Pi) {
        context = context.extend(shape.nameHint, shape.domain)
        shape = whnf(context, shape.codomain)
    }
    return shape is LymTerm.Sort
}
