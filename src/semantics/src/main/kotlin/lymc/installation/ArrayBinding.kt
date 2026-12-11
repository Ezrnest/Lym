package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreTransparency
import lymc.core.LDeclaration
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateLevels
import lymc.core.type
import lymc.core.universeParam
import lymc.core.weaken
import lymc.sir.RecordFieldBinding
import lymc.sir.SirFunction
import lymc.sir.SirValue

internal data class CheckedArrayLayout(val family: LName, val empty: LName, val cons: LName)

internal enum class ArrayOperation(val intrinsic: String) {
    READ("array.read"),
    UPDATE("array.update"),
    LENGTH("array.length"),
    TABULATE("array.tabulate"),
}

internal data class CheckedArrayBinding(
    val operation: ArrayOperation, val layout: CheckedArrayLayout, val receiverFamily: LName = layout.family,
)

/** An indexed object's length is the declared index of its authenticated layout. */
internal fun checkIndexedArrayLength(
    kernel: LymKernel, definition: LDeclaration, sir: SirFunction, objectLayout: CheckedNominalClass,
    backing: CheckedArrayLayout,
): CheckedArrayBinding {
    fun reject(): Nothing = throw CoreKernelException("indexed.length binding for '${sir.name}' must return its receiver's size index")
    val universe = sir.universeParameters.singleOrNull()?.let(::universeParam) ?: reject()
    val size = LymTerm.Const(CorePrelude.SIZE)
    val domains = listOf(type(universe), size,
        applyConstant(objectLayout.name, listOf(universe), listOf(bound(1), bound(0))))
    if (!objectLayout.indexed || definition.transparency != CoreTransparency.TRANSPARENT ||
        sir.genericParameterCount != 2 || sir.parameterTypes.size != domains.size || (sir.returned as? SirValue.IndexUse)?.index != 1) reject()
    var scope = CoreContext.empty
    for ((actual, expected) in sir.parameterTypes.zip(domains)) {
        if (!kernel.isTypeDefEq(scope, actual, expected)) reject()
        scope = scope.extend(null, expected)
    }
    if (!kernel.isTypeDefEq(scope, sir.returnType, size)) reject()
    return CheckedArrayBinding(ArrayOperation.LENGTH, backing, objectLayout.name)
}

internal class IndexedArrayTerms(
    val family: LName,
    val universe: CoreLevel,
    val sizeConstructor: LymTerm.Const,
    val toNat: RecordFieldBinding,
) {
    val elementSort = type(universe)
    val nat = LymTerm.Const(CorePrelude.NAT)
    val zero = LymTerm.Const(nat.name.child("Zero"))
    val successor = LymTerm.Const(nat.name.child("Succ"))
    val size = LymTerm.Const(CorePrelude.SIZE)
    val emptyLength = sized(zero)
    private val head = LymTerm.Const(family, listOf(universe))

    fun sized(natural: LymTerm): LymTerm = LymTerm.App(sizeConstructor, natural)
    fun succ(natural: LymTerm): LymTerm = LymTerm.App(successor, natural)
    fun array(element: LymTerm, length: LymTerm): LymTerm = LymTerm.App(LymTerm.App(head, element), length)
    fun nextLength(length: LymTerm): LymTerm = sized(succ(LymTerm.App(LymTerm.Const(toNat.accessor), length)))
}

/** Check the indexed storage family and the particular operation installed on it. */
internal fun checkArrayBinding(
    kernel: LymKernel,
    definition: LDeclaration,
    sir: SirFunction,
    checked: CheckedProgramBody,
    operation: ArrayOperation,
    accessor: (LName) -> RecordFieldBinding?,
): CheckedArrayBinding {
    fun reject(reason: String): Nothing =
        throw CoreKernelException("${operation.intrinsic} binding for '${definition.name}': $reason")

    val empty = CoreContext.empty
    val universe = sir.universeParameters.singleOrNull()?.let(::universeParam)
        ?: reject("expected one element universe")
    val elementSort = type(universe)
    val nat = LymTerm.Const(CorePrelude.NAT)
    val size = LymTerm.Const(CorePrelude.SIZE)
    val sizeFamily = kernel.environment.lookupInductive(size.name) as? LRecordClass
        ?: reject("expected a checked Size record")
    val sizeConstructor = LymTerm.Const(sizeFamily.constructorName)
    val sizeField = sizeFamily.projectionNames.singleOrNull()?.let(accessor)
        ?: reject("expected the natural payload of Size")
    if (sizeFamily.familyArity != 0 || !kernel.isTypeDefEq(empty, sizeFamily.constructors.single().type, LymTerm.Pi(nat, size))) {
        reject("Size must carry a single natural")
    }

    val arity = when (operation) {
        ArrayOperation.READ -> 4
        ArrayOperation.UPDATE -> 5
        ArrayOperation.LENGTH, ArrayOperation.TABULATE -> 3
    }
    val generics = if (operation == ArrayOperation.TABULATE) 1 else 2
    if (definition.transparency != CoreTransparency.TRANSPARENT ||
        sir.genericParameterCount != generics || sir.parameterTypes.size != arity) {
        reject("expected a transparent array operation with $arity parameters")
    }
    val genericContext = empty.extend("A", elementSort).extend("n", size)
    val arrayType = if (operation == ArrayOperation.TABULATE) {
        val scope = sir.parameterTypes.fold(empty) { context, domain -> context.extend(null, domain) }
        kernel.whnf(scope, sir.returnType)
    } else kernel.whnf(genericContext, sir.parameterTypes[2])
    val familyHead = ((arrayType as? LymTerm.App)
        ?.function as? LymTerm.App)?.function as? LymTerm.Const
        ?: reject("expected an indexed array type")
    val family = kernel.environment.lookupInductive(familyHead.name) ?: reject("unknown array family")
    val familyUniverse = family.universeParameters.singleOrNull() ?: reject("expected one array universe")
    val familyLevels = mapOf(familyUniverse to universe)
    val shape = IndexedArrayTerms(family.name, universe, sizeConstructor, sizeField)

    if (family.parameterCount != 1 || family.indexCount != 1 || family.constructors.size != 2 ||
        !kernel.isTypeDefEq(empty, family.type.instantiateLevels(familyLevels),
            LymTerm.Pi(elementSort, LymTerm.Pi(size, elementSort)))) {
        reject("expected an array family indexed by Size")
    }
    fun constructor(signature: LymTerm): LymTerm.Const =
        family.constructors.singleOrNull {
            kernel.isTypeDefEq(empty, it.type.instantiateLevels(familyLevels), signature)
        }?.let { LymTerm.Const(it.name, listOf(universe)) }
            ?: reject("the array constructors do not encode an empty array and a head followed by a tail")

    val nil = constructor(LymTerm.Pi(elementSort, shape.array(bound(0), shape.emptyLength)))
    val tailType = shape.array(bound(2), bound(1))
    val cons = constructor(LymTerm.Pi(elementSort, LymTerm.Pi(size, LymTerm.Pi(bound(1),
        LymTerm.Pi(tailType, shape.array(bound(3), shape.nextLength(bound(2))))))))

    val layout = CheckedArrayLayout(family.name, nil.name, cons.name)
    if (operation == ArrayOperation.TABULATE) {
        checkArrayTabulation(kernel, sir, checked, shape, layout, accessor, ::reject)
        return CheckedArrayBinding(operation, layout)
    }
    val domains = buildList {
        add(elementSort)
        add(size)
        add(shape.array(bound(1), bound(0)))
        if (operation == ArrayOperation.READ || operation == ArrayOperation.UPDATE) add(nat)
        if (operation == ArrayOperation.UPDATE) add(bound(3))
    }
    var context = empty
    for ((actual, expected) in sir.parameterTypes.zip(domains)) {
        if (!kernel.isTypeDefEq(context, actual, expected)) reject("the signature does not match the array layout")
        context = context.extend(null, expected)
    }
    if (operation == ArrayOperation.LENGTH) {
        // Correspondence already checked that this operand is the exact Core binder.
        // Requiring the direct return also preserves strict evaluation of the source body.
        val result = sir.returned as? SirValue.IndexUse
        if (result?.index != 1 || !kernel.isTypeDefEq(context, sir.returnType, size)) {
            reject("length must return the array's own size index directly")
        }
        return CheckedArrayBinding(operation, layout)
    }
    if (operation == ArrayOperation.UPDATE) {
        checkArrayUpdate(kernel, sir, checked, shape, layout, genericContext, context, ::reject)
        return CheckedArrayBinding(operation, layout)
    }
    val result = kernel.whnf(context, sir.returnType) as? LymTerm.Pi ?: reject("missing bound proof")
    if (!kernel.isProposition(context, result.domain) ||
        !kernel.isTypeDefEq(context.extend("valid", result.domain), result.codomain, bound(4))) {
        reject("the read must return an element after receiving a proof")
    }

    val reader: LymTerm = LymTerm.Const(definition.name, listOf(universe))
    fun read(element: LymTerm, length: LymTerm, value: LymTerm, index: LymTerm): LymTerm =
        listOf(element, length, value, index).fold(reader, LymTerm::App)
    fun boundType(scope: CoreContext, partial: LymTerm): LymTerm =
        (kernel.whnf(scope, kernel.infer(scope, partial)) as LymTerm.Pi).domain

    val emptyScope = empty.extend("A", elementSort).extend("i", nat)
    val fromEmpty = read(bound(1), shape.emptyLength, LymTerm.App(nil, bound(1)), bound(0))
    val emptyBound = kernel.whnf(emptyScope, boundType(emptyScope, fromEmpty)) as? LymTerm.Const
    val impossible = emptyBound?.let { kernel.environment.lookupInductive(it.name) }
    if (impossible == null || impossible.familyArity != 0 || impossible.constructors.isNotEmpty()) {
        reject("the bound proof must be uninhabited on an empty array")
    }

    // Both equations quantify over the actual head and tail, including an opaque tail.
    val cellScope = genericContext.extend("head", bound(1)).extend("tail", tailType)
    val cell = listOf(bound(3), bound(2), bound(1), bound(0)).fold(cons as LymTerm, LymTerm::App)
    val front = read(bound(3), shape.nextLength(bound(2)), cell, shape.zero)
    val frontBound = boundType(cellScope, front)
    if (!kernel.isDefEq(cellScope.extend("valid", frontBound), bound(4),
            LymTerm.App(front.weaken(1), bound(0)), bound(2))) {
        reject("reading position zero must return the head of the same array")
    }

    val stepScope = cellScope.extend("i", nat)
    val next = read(bound(4), shape.nextLength(bound(3)), cell.weaken(1), shape.succ(bound(0)))
    val rest = read(bound(4), bound(3), bound(1), bound(0))
    val nextBound = boundType(stepScope, next)
    if (!kernel.isTypeDefEq(stepScope, nextBound, boundType(stepScope, rest)) ||
        !kernel.isDefEq(stepScope.extend("valid", nextBound), bound(5),
            LymTerm.App(next.weaken(1), bound(0)), LymTerm.App(rest.weaken(1), bound(0)))) {
        reject("reading a successor must read its predecessor from the same tail")
    }
    checkReadSchedule(sir.parameterTypes.size, checked, shape, layout, ::reject)
    return CheckedArrayBinding(operation, layout)
}

private fun checkReadSchedule(
    arity: Int,
    body: CheckedProgramBody,
    array: IndexedArrayTerms,
    layout: CheckedArrayLayout,
    reject: (String) -> Nothing,
) {
    // The native read replaces the saturated application, so the reachable branches
    // must not perform strict work that disappears from the Core equations.
    val root = body.structuralReturn ?: reject("read must recurse structurally on its array")
    if (root.subjectParameter != 2 || root.otherParameters != listOf(3) || root.match.family != layout.family) {
        reject("read must match the original array and forward its index")
    }
    val cell = root.match.cases.single { it.constructor == layout.cons }
    val fields = body.caseFields.getValue(cell)
    val head = SirValue.Local(arity + fields[1])
    val tail = arity + fields[2]
    val indexBinder = arity + cell.binders.size
    val selectIndex = (cell.body as SirValue.Lambda).body as? SirValue.Match
    if (selectIndex == null || selectIndex.family != array.nat.name || selectIndex.subject != SirValue.Local(indexBinder)) {
        reject("read must match the forwarded natural index")
    }
    val front = selectIndex.cases.single { it.constructor == array.zero.name }.body as? SirValue.Lambda
    if (front == null || front.binders.size != 1 || front.body != head) {
        reject("the zero branch must return the original head without extra evaluation")
    }
    val next = selectIndex.cases.single { it.constructor == array.successor.name }
    val predecessor = SirValue.Local(indexBinder + 1 + body.caseFields.getValue(next).single())
    val abstraction = next.body as? SirValue.Lambda
    val apply = abstraction?.body as? SirValue.Apply
    val recursive = apply?.function as? SirValue.RecursiveCall
    if (abstraction?.binders?.size != 1 || apply?.arguments?.singleOrNull() !is SirValue.Proof ||
        recursive?.match != 0 || recursive.field != tail || recursive.arguments != listOf(predecessor)) {
        reject("the successor branch must read the same tail at the predecessor exactly once")
    }
}
