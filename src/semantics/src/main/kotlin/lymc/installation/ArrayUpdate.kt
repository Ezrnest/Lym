package lymc.installation

import lymc.core.CoreContext
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken
import lymc.sir.SirFunction
import lymc.sir.SirValue

/** Check the replacement equations and the evaluation performed before each result. */
internal fun checkArrayUpdate(
    kernel: LymKernel,
    sir: SirFunction,
    body: CheckedProgramBody,
    array: IndexedArrayTerms,
    layout: CheckedArrayLayout,
    generics: CoreContext,
    parameters: CoreContext,
    reject: (String) -> Nothing,
) {
    val result = kernel.whnf(parameters, sir.returnType) as? LymTerm.Pi ?: reject("missing bound proof")
    if (!kernel.isProposition(parameters, result.domain) ||
        !kernel.isTypeDefEq(parameters.extend("valid", result.domain), result.codomain, array.array(bound(5), bound(4)))) {
        reject("the update must return an array with the same length after receiving a proof")
    }

    val update = LymTerm.Const(sir.name, listOf(array.universe))
    fun apply(function: LymTerm, vararg arguments: LymTerm): LymTerm = arguments.fold(function, LymTerm::App)
    fun replace(element: LymTerm, length: LymTerm, value: LymTerm, index: LymTerm, replacement: LymTerm): LymTerm =
        apply(update, element, length, value, index, replacement)
    fun proofType(scope: CoreContext, partial: LymTerm): LymTerm =
        (kernel.whnf(scope, kernel.infer(scope, partial)) as LymTerm.Pi).domain

    val emptyScope = CoreContext.empty.extend("A", array.elementSort).extend("i", array.nat).extend("value", bound(1))
    val nil = LymTerm.Const(layout.empty, listOf(array.universe))
    val fromEmpty = replace(bound(2), array.emptyLength, apply(nil, bound(2)), bound(1), bound(0))
    val emptyBound = kernel.whnf(emptyScope, proofType(emptyScope, fromEmpty)) as? LymTerm.Const
    val impossible = emptyBound?.let { kernel.environment.lookupInductive(it.name) }
    if (impossible == null || impossible.familyArity != 0 || impossible.constructors.isNotEmpty()) {
        reject("the bound proof must be uninhabited on an empty array")
    }

    val cellScope = generics.extend("head", bound(1)).extend("tail", array.array(bound(2), bound(1)))
    val cons = LymTerm.Const(layout.cons, listOf(array.universe))
    val cell = apply(cons, bound(3), bound(2), bound(1), bound(0))
    val frontScope = cellScope.extend("value", bound(3))
    val front = replace(bound(4), array.nextLength(bound(3)), cell.weaken(1), array.zero, bound(0))
    val frontBound = proofType(frontScope, front)
    if (!kernel.isDefEq(frontScope.extend("valid", frontBound), array.array(bound(5), array.nextLength(bound(4))),
            apply(front.weaken(1), bound(0)), apply(cons, bound(5), bound(4), bound(1), bound(2)))) {
        reject("updating position zero must replace only the head")
    }

    val stepScope = cellScope.extend("i", array.nat).extend("value", bound(4))
    val next = replace(bound(5), array.nextLength(bound(4)), cell.weaken(2), array.succ(bound(1)), bound(0))
    val rest = replace(bound(5), bound(4), bound(2), bound(1), bound(0))
    val nextBound = proofType(stepScope, next)
    if (!kernel.isTypeDefEq(stepScope, nextBound, proofType(stepScope, rest)) ||
        !kernel.isDefEq(stepScope.extend("valid", nextBound), array.array(bound(6), array.nextLength(bound(5))),
            apply(next.weaken(1), bound(0)),
            apply(cons, bound(6), bound(5), bound(4), apply(rest.weaken(1), bound(0))))) {
        reject("updating a successor must preserve the head and replace its predecessor in the same tail")
    }
    checkUpdateSchedule(sir.parameterTypes.size, body, array, layout, reject)
}

private fun checkUpdateSchedule(
    arity: Int,
    body: CheckedProgramBody,
    array: IndexedArrayTerms,
    layout: CheckedArrayLayout,
    reject: (String) -> Nothing,
) {
    val root = body.structuralReturn ?: reject("update must recurse structurally on its array")
    if (root.subjectParameter != 2 || root.otherParameters != listOf(3, 4) || root.match.family != layout.family) {
        reject("update must match the original array and forward its index and replacement")
    }
    val cell = root.match.cases.single { it.constructor == layout.cons }
    // At this point the selector's type, constructor slots and recursive field are checked.
    val cellFields = body.caseFields.getValue(cell)
    val head = SirValue.Local(arity + cellFields[1])
    val tail = SirValue.Local(arity + cellFields[2])
    val caseArguments = arity + cell.binders.size
    val index = SirValue.Local(caseArguments)
    val replacement = SirValue.Local(caseArguments + 1)
    val selectIndex = (cell.body as SirValue.Lambda).body as? SirValue.Match
        ?: reject("update must match the forwarded natural index")
    if (selectIndex.family != array.nat.name || selectIndex.subject != index) {
        reject("update must match the forwarded natural index")
    }
    fun result(constructor: LName): List<SirValue> {
        val branch = selectIndex.cases.single { it.constructor == constructor }
        val abstraction = branch.body as? SirValue.Lambda
        val result = abstraction?.body as? SirValue.Constructor
        if (abstraction?.binders?.size != 1 || result?.family != layout.family || result.name != layout.cons ||
            result.fields.size != 2) {
            reject("update must produce one cell after receiving its proof")
        }
        return result.fields
    }

    if (result(array.zero.name) != listOf(replacement, tail)) {
        reject("the zero branch must evaluate the replacement and the original tail only")
    }
    val (first, rest) = result(array.successor.name)
    val next = selectIndex.cases.single { it.constructor == array.successor.name }
    val predecessor = SirValue.Local(caseArguments + root.otherParameters.size + body.caseFields.getValue(next).single())
    val apply = rest as? SirValue.Apply
    val recursive = apply?.function as? SirValue.RecursiveCall
    if (first != head || apply?.arguments?.singleOrNull() !is SirValue.Proof || recursive?.match != 0 ||
        recursive.field != tail.index || recursive.arguments != listOf(predecessor, replacement)) {
        reject("the successor branch must preserve the head and update the tail at the predecessor exactly once")
    }
}
