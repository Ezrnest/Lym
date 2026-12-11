package lymc.installation

import java.math.BigInteger
import lymc.core.CoreContext
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken
import lymc.sir.RecordFieldBinding
import lymc.sir.SirFunction
import lymc.sir.SirValue

/**
 * Check the indexed results and the strict callback schedule before publishing a tabulation binding.
 * The reference evaluator continues to execute the checked Core definition.
 */
internal fun checkArrayTabulation(
    kernel: LymKernel,
    sir: SirFunction,
    body: CheckedProgramBody,
    array: IndexedArrayTerms,
    layout: CheckedArrayLayout,
    accessor: (LName) -> RecordFieldBinding?,
    reject: (String) -> Nothing,
) {
    val empty = CoreContext.empty
    val elementScope = empty.extend("A", array.elementSort)
    if (!kernel.isTypeDefEq(empty, sir.parameterTypes[0], array.elementSort) ||
        !kernel.isTypeDefEq(elementScope, sir.parameterTypes[1], array.size)) {
        reject("tabulation needs an element type and a Size value")
    }
    val callbackScope = elementScope.extend("n", array.size)
    val callback = kernel.whnf(callbackScope, sir.parameterTypes[2]) as? LymTerm.Pi
        ?: reject("tabulation needs a callback")
    val indexHead = (kernel.whnf(callbackScope, callback.domain) as? LymTerm.App)?.function as? LymTerm.Const
        ?: reject("the callback must receive a checked index")
    val index = kernel.environment.lookupInductive(indexHead.name) as? LRecordClass
        ?: reject("the callback index must be a record")
    if (index.parameterCount != 1 || index.fieldCount != 2 || indexHead.levels.isNotEmpty()) {
        reject("the callback index must have a Size index, a position, and a proof")
    }
    val lengthParameter = index.constructors.single().type as LymTerm.Pi
    val position = lengthParameter.codomain as LymTerm.Pi
    val proof = position.codomain as LymTerm.Pi
    val indexScope = empty.extend("n", array.size)
    if (!kernel.isTypeDefEq(empty, lengthParameter.domain, array.size) ||
        !kernel.isTypeDefEq(indexScope, position.domain, array.size) ||
        !kernel.isProposition(indexScope.extend("position", array.size), proof.domain)) {
        reject("the callback position must be a Size followed by an erased proof")
    }
    val valueField = accessor(index.projectionNames[0]) ?: reject("missing checked index position accessor")
    val proofField = accessor(index.projectionNames[1]) ?: reject("missing checked index proof accessor")
    fun indexType(length: LymTerm) = LymTerm.App(indexHead, length)
    fun callbackType(length: LymTerm, element: LymTerm) = LymTerm.Pi(indexType(length), element.weaken(1))

    val expectedCallback = callbackType(bound(0), bound(1))
    val resultScope = callbackScope.extend("element", expectedCallback)
    if (!kernel.isTypeDefEq(callbackScope, sir.parameterTypes[2], expectedCallback) ||
        !kernel.isTypeDefEq(resultScope, sir.returnType, array.array(bound(2), bound(1)))) {
        reject("the callback and result must use the same element type and requested size")
    }
    checkTabulationSchedule(sir, body, array, layout, index.constructorName, valueField, reject)

    val tabulate = LymTerm.Const(sir.name, listOf(array.universe))
    val zeroScope = elementScope.extend("element", callbackType(array.emptyLength, bound(0)))
    val zeroResult = application(tabulate, bound(1), array.emptyLength, bound(0))
    val nil = LymTerm.Const(layout.empty, listOf(array.universe))
    if (!kernel.isDefEq(zeroScope, array.array(bound(1), array.emptyLength), zeroResult, LymTerm.App(nil, bound(1)))) {
        reject("zero length must tabulate to the empty array")
    }

    val predecessorScope = elementScope.extend("k", array.nat)
    val successorLength = array.sized(array.succ(bound(0)))
    val successorScope = predecessorScope.extend("element", callbackType(successorLength, bound(1)))
    val indexConstructor = LymTerm.Const(index.constructorName)
    val atZero = application(indexConstructor, successorLength.weaken(1), array.emptyLength)
    val zeroProof = kernel.whnf(successorScope, kernel.infer(successorScope, atZero)) as LymTerm.Pi
    val stepScope = successorScope.extend("zeroInBounds", zeroProof.domain)
    val element = bound(3)
    val tailLength = array.sized(bound(2))
    val length = successorLength.weaken(2)
    val fill = bound(1)
    val head = LymTerm.App(fill, LymTerm.App(atZero.weaken(1), bound(0)))
    val tailIndex = bound(0)
    val tailPosition = application(LymTerm.Const(valueField.accessor), tailLength.weaken(1), tailIndex)
    val tailProof = application(LymTerm.Const(proofField.accessor), tailLength.weaken(1), tailIndex)
    val next = application(indexConstructor, length.weaken(1), array.nextLength(tailPosition), tailProof)
    val tailCallback = LymTerm.Lam(indexType(tailLength), LymTerm.App(fill.weaken(1), next))
    val tail = application(tabulate, element, tailLength, tailCallback)
    val cons = LymTerm.Const(layout.cons, listOf(array.universe))
    if (!kernel.isDefEq(stepScope, array.array(element, length), application(tabulate, element, length, fill),
            application(cons, element, tailLength, head, tail))) {
        reject("successor length must tabulate position zero and then the same callback at successive positions")
    }
}

private fun checkTabulationSchedule(
    sir: SirFunction,
    body: CheckedProgramBody,
    array: IndexedArrayTerms,
    layout: CheckedArrayLayout,
    indexConstructor: LName,
    indexPosition: RecordFieldBinding,
    reject: (String) -> Nothing,
) {
    fun target(caller: CheckedProgramBody, call: SirValue.Call): ProgramBinding =
        caller.calls.firstOrNull { it.call === call }?.target as? ProgramBinding
            ?: reject("tabulation needs an inspectable checked helper")

    fun indexValue(helper: ProgramBinding): SirValue {
        val index = helper.sir.returned.constructorFields(indexConstructor, 2)
            ?: reject("tabulation must construct its callback index directly")
        if (index[1] !is SirValue.Proof) reject("the index witness must erase")
        return index[0].constructorFields(array.sizeConstructor.name, 1)?.single()
            ?: reject("tabulation must construct its callback position directly")
    }

    // The top-level call passes the original callback after a single Size elimination.
    var selector = when (val wrapper = sir.returned) {
        is SirValue.Let -> {
            if (wrapper.body.argumentOf(SirValue.Local(3)) != SirValue.Local(2)) {
                reject("tabulation must apply the unpacked function to the original callback")
            }
            wrapper.initializer
        }
        is SirValue.Apply -> {
            if (wrapper.arguments != listOf(SirValue.Local(2))) reject("tabulation must keep the original callback")
            wrapper.function
        }
        else -> reject("tabulation must unpack its Size input")
    }
    // Eliminating Size can also abstract the callback that depends on it. The
    // intervening applications may only forward that already evaluated value.
    var callbackBinders = 1
    while (selector is SirValue.Apply) {
        if (selector.arguments.any { it != SirValue.Local(2) }) {
            reject("the Size match must receive the original dependent callback")
        }
        callbackBinders += selector.arguments.size
        selector = selector.function
    }
    val unpack = selector as? SirValue.Match ?: reject("tabulation must unpack its Size input")
    val sizeCase = unpack.cases.singleOrNull { it.constructor == array.sizeConstructor.name && it.binders.size == 1 }
    if (unpack.family != array.size.name || unpack.subject != SirValue.Local(1) || sizeCase == null) {
        reject("structural tabulation must unpack the requested Size exactly once")
    }
    var caseBody = sizeCase.body
    val callbackStart = sir.parameterTypes.size + sizeCase.binders.size
    val callbackEnd = callbackStart + callbackBinders
    var nextBinder = callbackStart
    while (caseBody is SirValue.Lambda) {
        nextBinder += caseBody.binders.size
        caseBody = caseBody.body
    }
    val unpacked = caseBody as? SirValue.Call
        ?: reject("the unpacked size must be passed directly to structural tabulation")
    val (length, forwarded) = unpacked.arguments.takeIf { it.size == 2 }
        ?: reject("structural tabulation must receive a length and a callback")
    if (nextBinder != callbackEnd || length != SirValue.Local(sir.parameterTypes.size) ||
        forwarded !is SirValue.Local || forwarded.index !in callbackStart until callbackEnd) {
        reject("structural tabulation must use the requested natural length and original callback")
    }

    val recursion = target(body, unpacked)
    val returned = recursion.sir.returned as? SirValue.Apply
    val selected = returned?.function as? SirValue.Match ?: reject("tabulation must recurse on the natural length")
    if (recursion.sir.parameterTypes.size != 3 || returned.arguments != listOf(SirValue.Local(2)) ||
        selected.family != array.nat.name || selected.subject != SirValue.Local(1) || selected.cases.size != 2) {
        reject("tabulation must recurse on the natural length with the original callback")
    }
    val zero = selected.caseBody(array.zero.name, 0)
    if (zero?.constructorFields(layout.empty, 0) == null) {
        reject("zero length must return the empty array without a callback")
    }

    // In the successor case the predecessor and its induction hypothesis precede the callback.
    val predecessor = SirValue.Local(3)
    val callback = SirValue.Local(5)
    val fields = selected.caseBody(array.successor.name, 2)?.constructorFields(layout.cons, 2)
        ?: reject("each successor must construct one element and then its recursive tail")
    val first = fields[0].argumentOf(callback) as? SirValue.Call
        ?: reject("the head must call the original callback once")
    if (first.arguments != listOf(predecessor)) reject("the first index must use the predecessor length")
    val initialPosition = indexValue(target(recursion.body, first))
    if (initialPosition != SirValue.Natural(BigInteger.ZERO) &&
        initialPosition.constructorFields(array.zero.name, 0) == null) {
        reject("the first callback position must be zero")
    }

    val tail = (fields[1] as? SirValue.RecursiveCall)?.takeIf { it.match == 0 && it.field == predecessor.index }
        ?.arguments?.singleOrNull()
    val shifted = tail?.singleArgumentBody()?.argumentOf(callback) as? SirValue.Call
        ?: reject("the tail must recursively use the original callback once at a shifted position")
    if (shifted.arguments != listOf(SirValue.Local(6))) reject("the tail must shift its current index")
    val helper = target(recursion.body, shifted)
    val previous = indexValue(helper).constructorFields(array.successor.name, 1)?.single()
        ?.receiverOf(array.toNat)?.receiverOf(indexPosition)
    val helperInput = helper.sir.genericParameterCount
    if (helper.sir.parameterTypes.size != helperInput + 1 || previous != SirValue.Local(helperInput)) {
        reject("the recursive callback must advance the previous position exactly once")
    }
}

private fun application(function: LymTerm, vararg arguments: LymTerm): LymTerm =
    arguments.fold(function, LymTerm::App)

private fun SirValue.argumentOf(function: SirValue): SirValue? =
    (this as? SirValue.Apply)?.takeIf { it.function == function }?.arguments?.singleOrNull()

private fun SirValue.singleArgumentBody(): SirValue? =
    (this as? SirValue.Lambda)?.takeIf { it.binders.size == 1 }?.body

private fun SirValue.Match.caseBody(constructor: LName, binders: Int): SirValue? =
    cases.singleOrNull { it.constructor == constructor && it.binders.size == binders }?.body?.singleArgumentBody()

private fun SirValue.receiverOf(field: RecordFieldBinding): SirValue? =
    (this as? SirValue.Projection)?.takeIf { it.field == field }?.receiver

private fun SirValue.constructorFields(name: LName, arity: Int): List<SirValue>? =
    (this as? SirValue.Constructor)?.takeIf { it.name == name && it.fields.size == arity }?.fields
