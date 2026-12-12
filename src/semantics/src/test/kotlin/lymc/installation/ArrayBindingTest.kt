package lymc.installation

import java.math.BigInteger
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreTransparency
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.UncheckedRecordClass
import lymc.core.bound
import lymc.core.lccTerm
import lymc.core.level
import lymc.core.prop
import lymc.core.type
import lymc.core.weaken
import lymc.signature.NominalFieldName
import lymc.signature.preludeName
import lymc.sir.NominalFieldOperand
import lymc.sir.SirAccessPath
import lymc.sir.SirAccessSelector
import lymc.sir.SirCase
import lymc.sir.SirDeclaredAccess
import lymc.sir.SirFunction
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class ArrayBindingTest {
    private val family = LName("m.Slots")
    private val universe = CoreLevel.Param(0)
    private val elementSort = type(universe)
    private val size = LymTerm.Const(CorePrelude.SIZE)
    private val sizeConstructor = size.name.child("intro")
    private val nat = LymTerm.Const(CorePrelude.NAT)
    private val zero = nat.name.child("Zero")
    private val successor = nat.name.child("Succ")
    private val universeParameters = listOf(universe.id)
    private val receiver = lccTerm { const(family, universe)(bound(1), bound(0)) }
    private val zeroSize = LymTerm.App(LymTerm.Const(sizeConstructor), CorePrelude.natLiteral(BigInteger.ZERO))

    @Test fun aCheckedBodyWithTheRightLayoutStillNeedsTheReadEquations() {
        val installation = ModuleInstallation()
        val name = LName("m.read")
        val impossible = CorePrelude.falseType()

        fun install(module: String, intrinsic: String?) = installation.install(module) {
            slots()
            inductive(UncheckedInductive(CorePrelude.FALSE_PROP, prop(), emptyList()))

            val motive = LymTerm.Lam(impossible, bound(5))
            val recursor = checkNotNull(environment.lookupInductive(CorePrelude.FALSE_PROP)).recursor
            val recursorLevels = listOf(CoreLevel.Succ(universe))
            val body = lccTerm {
                lam("impossible", impossible) {
                    const(recursor.recursorName, recursorLevels.single())(motive, "impossible".v)
                }
            }
            val domains = listOf(elementSort, size, receiver, nat)
            val returns = LymTerm.Pi(impossible, bound(4))
            val match = SirValue.Match(CorePrelude.FALSE_PROP, recursorLevels, emptyList(), emptyList(), motive,
                SirValue.Local(4), emptyList())
            val sir = SirFunction(name, universeParameters, domains, returns,
                SirValue.Lambda(listOf(impossible), match), genericParameterCount = 2)
            publish(sir, body, intrinsic)
        }

        assertNotNull(install("ordinary", null).programOf(name))
        val rejected = assertFailsWith<CoreKernelException> { install("native", "array.read") }
        assertContains(rejected.message.orEmpty(), "reading position zero must return the head of the same array")
        assertNull(installation.lookup("native"))
    }

    @Test fun lengthRequiresTheCheckedArrayShapeAndADirectReturnOfItsIndex() {
        val name = LName("m.length")
        val use = SirValue.IndexUse(1, "n")
        val zeroValue = SirValue.Constructor(size.name, sizeConstructor, fields = listOf(SirValue.Natural(BigInteger.ZERO)))
        val installation = ModuleInstallation()
        fun install(module: String, correctShape: Boolean, returned: SirValue, body: LymTerm) = installation.install(module) {
            slots(increasingLength = correctShape)
            val sir = SirFunction(name, universeParameters, listOf(elementSort, size, receiver), size, returned, 2)
            publish(sir, body, "array.length")
        }

        assertNotNull(install("okay", true, use, bound(1)).programOf(name))
        val wrongShape = assertFailsWith<CoreKernelException> { install("wrongShape", false, use, bound(1)) }
        assertContains(wrongShape.message.orEmpty(), "constructors do not encode")
        val extraEvaluation = assertFailsWith<CoreKernelException> {
            install("extraEvaluation", true, SirValue.Let(size, zeroValue, use), LymTerm.Let(size, zeroSize, bound(2)))
        }
        assertContains(extraEvaluation.message.orEmpty(), "return the array's own size index directly")
        assertNull(installation.lookup("extraEvaluation"))
    }

    @Test fun aRuntimeIndexCanBeForwardedFromAnActualArrayWithAnOpaqueLength() {
        val abstractLength = LName("m.abstractLength")
        val fetch = LName("m.fetch")
        val relay = LName("m.relay")
        val observe = LName("m.observe")
        val module = ModuleInstallation().install("m") {
            slots()
            define(UncheckedDeclaration(abstractLength, size, zeroSize, transparency = CoreTransparency.OPAQUE))
            val length = LName("m.length")
            publish(SirFunction(length, universeParameters, listOf(elementSort, size, receiver), size,
                SirValue.IndexUse(1, "n"), 2), bound(1), "array.length")

            publish(SirFunction(fetch, emptyList(), listOf(size), size, SirValue.IndexUse(0, "n"), 1), bound(0))
            val fetchCall = SirValue.Call(fetch, emptyList(), listOf(bound(0)), emptyList())
            publish(SirFunction(relay, emptyList(), listOf(size), size, fetchCall, 1),
                LymTerm.App(LymTerm.Const(fetch), bound(0)))
            val relayCall = SirValue.Call(relay, emptyList(), listOf(bound(1)), emptyList())
            publish(SirFunction(observe, universeParameters, listOf(elementSort, size, receiver), size, relayCall, 2),
                LymTerm.App(LymTerm.Const(relay), bound(1)))
        }
        val entry = assertNotNull(module.programOf(observe)).specialize(listOf(level(1)), listOf(nat, LymTerm.Const(abstractLength)))
        val function = entry.function
        assertEquals(listOf(2), function.runtimeParameters.map { it.sourceIndex })
        val relayCall = function.runtimeCall(assertIs<SirValue.Call>(function.sir.returned))
        val index = function.runtimeIndex(assertIs<SirValue.IndexUse>(relayCall.arguments.single()))
        assertEquals(SirValue.Local(2), assertIs<RuntimeArrayLength>(index).receiver)
        val relayBody = assertIs<PureRuntimeFunction>(relayCall.target)
        val fetchCall = relayBody.runtimeCall(assertIs<SirValue.Call>(relayBody.sir.returned))
        val fetchBody = assertIs<PureRuntimeFunction>(fetchCall.target)
        assertEquals(RuntimeIndex.Parameter(0, index.type),
            fetchBody.runtimeIndex(assertIs<SirValue.IndexUse>(fetchBody.sir.returned)))
    }

    @Test fun freezesNumericSlotOffsetsOnlyWithAnEntryBound() {
        ModuleInstallation().install("m") {
            val arrayFamily = LName("lym.collections.array.Array")
            slots(arrayFamily = arrayFamily)
            val indexName = LName("lym.collections.array.Index")
            val order = preludeName("lym.math.nat.order.natLe")
            val strictOrder = LName("lym.math.nat.order.Lt")
            val orderType = LymTerm.Pi(nat, LymTerm.Pi(nat, prop()))
            val holder = LName("m.Holder")
            inductive(UncheckedInductive(indexName, LymTerm.Pi(size, type(0)), emptyList(), parameterCount = 1))
            inductive(UncheckedInductive(order, orderType, emptyList(), parameterCount = 2))
            define(UncheckedDeclaration(strictOrder, orderType, LymTerm.Lam(nat, LymTerm.Lam(nat, orderBound(nextSlot(bound(1)), bound(0))))))
            inductive(UncheckedInductive(holder, type(0), emptyList()))
            val stored = NominalFieldName(holder, "cells")
            val read = SirAccessPath(0, listOf(stored), SirAccessSelector.Index(1))
            val contract = SirDeclaredAccess(listOf(read), emptyList())
            fun sized(value: Long) = LymTerm.App(LymTerm.Const(sizeConstructor), CorePrelude.natLiteral(BigInteger.valueOf(value)))
            fun indexed(length: LymTerm) = LymTerm.App(LymTerm.Const(indexName), length)
            val length = sized(2)
            val holderType = LymTerm.Const(holder)
            val field = NominalFieldOperand(stored, LymTerm.App(LymTerm.App(LymTerm.Const(arrayFamily, listOf(level(0))), nat), length),
                LymTerm.Const(holder.child("address")), LymTerm.Const(holder.child("cellsKey")))
            val kernel = queryKernel()
            fun policy(operand: LymTerm) = checkedAccessPolicy(kernel, listOf(holderType, operand), contract,
                resolve = { _, _, _ -> field })
            val prefix = CoreContext.empty.extend("S", type(0)).extend("holder", holderType)
            for (operand in listOf(nat, size)) {
                val checked = policy(operand)
                val scope = prefix.extend("i", operand)
                val magnitude = if (operand == nat) bound(0) else sizeMagnitude(bound(0))
                val expected = orderBound(nextSlot(magnitude), sizeMagnitude(length))
                val validity = assertNotNull(checked.rangeValidityAt(kernel, scope, listOf(bound(2), bound(1), bound(0))))
                assertEquals(expected, validity.proposition)
                assertFailsWith<CoreKernelException> { validity.prove() }
                val premise = applyConstant(strictOrder, emptyList(), listOf(magnitude, sizeMagnitude(length)))
                val proven = scope.extend("valid", premise)
                val evidence = assertNotNull(checked.rangeValidityAt(kernel, proven, listOf(bound(3), bound(2), bound(1))))
                kernel.checkTerm(proven, evidence.prove(), expected.weaken(1))
            }
            assertNull(policy(indexed(length)).rangeValidityAt(kernel, prefix.extend("i", indexed(length)),
                listOf(bound(2), bound(1), bound(0))))
            assertFailsWith<CoreKernelException> { policy(indexed(sized(3))) }
        }
    }

    @Test fun tabulationCannotSkipStrictWorkEvenWhenTheResultIsDefinitionallyUnchanged() {
        val installation = ModuleInstallation()
        val tabulate = LName("m.build")
        val intrinsic = "array.tabulate"
        fun install(module: String, extraWork: Boolean, operation: String?) = installation.install(module) {
            slots()
            tabulation(tabulate, extraWork, operation)
        }
        assertNotNull(install("packed", false, intrinsic).programOf(tabulate))
        assertNotNull(install("ordinary", true, null).programOf(tabulate))
        val error = assertFailsWith<CoreKernelException> { install("rejected", true, intrinsic) }
        assertContains(error.message.orEmpty(), "zero length must return the empty array without a callback")
        assertNull(installation.lookup("rejected"))
    }

    @Test fun tabulationOnlyForwardsAlreadyEvaluatedArgumentsToTheDependentCase() {
        val name = LName("m.build")
        fun install(wrapper: TabulationWrapper, operation: String?) = ModuleInstallation().install("m") {
            slots()
            tabulation(name, false, operation, wrapper)
        }
        val intrinsic = "array.tabulate"
        assertNotNull(install(TabulationWrapper.DEPENDENT, intrinsic).programOf(name))
        assertNotNull(install(TabulationWrapper.DEPENDENT_WITH_STRICT_ARGUMENT, null).programOf(name))
        val error = assertFailsWith<CoreKernelException> {
            install(TabulationWrapper.DEPENDENT_WITH_STRICT_ARGUMENT, intrinsic)
        }
        assertContains(error.message.orEmpty(), "the Size match must receive the original dependent callback")
    }

    private enum class TabulationWrapper { DIRECT, DEPENDENT, DEPENDENT_WITH_STRICT_ARGUMENT }

    private fun InstallationTransaction.tabulation(
        name: LName, extraWork: Boolean, operation: String?, wrapper: TabulationWrapper = TabulationWrapper.DIRECT,
    ) {
        val index = LName("m.Position")
        val indexConstructor = index.child("intro")
        val truth = LymTerm.Const(LName("m.True"))
        val witness = LymTerm.Const(truth.name.child("intro"))
        fun apply(fn: LymTerm, vararg args: LymTerm) = args.fold(fn, LymTerm::App)
        fun sized(n: LymTerm) = LymTerm.App(LymTerm.Const(sizeConstructor), n)
        fun succ(n: LymTerm) = LymTerm.App(LymTerm.Const(successor), n)
        fun indexOf(length: LymTerm) = LymTerm.App(LymTerm.Const(index), length)
        fun callback(length: LymTerm, element: LymTerm) = LymTerm.Pi(indexOf(length), element.weaken(1))
        fun array(element: LymTerm, length: LymTerm) = apply(LymTerm.Const(family, listOf(universe)), element, length)

        inductive(UncheckedInductive(truth.name, prop(), listOf(UncheckedConstructor(witness.name, truth))))
        inductive(UncheckedRecordClass(index, LymTerm.Pi(size, type(0)), listOf(
            UncheckedConstructor(indexConstructor, LymTerm.Pi(size, LymTerm.Pi(size, LymTerm.Pi(truth, indexOf(bound(2)))))),
        ), listOf("position", "witness"), parameterCount = 1))
        val position = checkNotNull(queryRecordAccessor(index.child("position")))
        val toNat = checkNotNull(queryRecordAccessor(size.name.child("toNat")))
        fun advance(length: LymTerm) = sized(succ(LymTerm.App(LymTerm.Const(toNat.accessor), length)))

        val first = LName("m.start")
        val initialPosition = SirValue.Constructor(size.name, sizeConstructor, fields = listOf(SirValue.Natural(BigInteger.ZERO)))
        publish(SirFunction(first, emptyList(), listOf(nat), indexOf(sized(succ(bound(0)))),
            SirValue.Constructor(index, indexConstructor, genericArguments = listOf(sized(succ(bound(0)))),
                fields = listOf(initialPosition, SirValue.Proof(witness))), 0),
            apply(LymTerm.Const(indexConstructor), sized(succ(bound(0))), zeroSize, witness))

        val next = LName("m.advance")
        val oldPosition = SirValue.Projection(position, emptyList(), listOf(bound(1)), SirValue.Local(1))
        val natural = SirValue.Projection(toNat, emptyList(), emptyList(), oldPosition)
        val successorValue = SirValue.Constructor(nat.name, successor, fields = listOf(natural))
        val newPosition = SirValue.Constructor(size.name, sizeConstructor, fields = listOf(successorValue))
        publish(SirFunction(next, emptyList(), listOf(size, indexOf(bound(0))), indexOf(advance(bound(1))),
            SirValue.Constructor(index, indexConstructor, genericArguments = listOf(advance(bound(1))),
                fields = listOf(newPosition, SirValue.Proof(witness))), 1),
            apply(LymTerm.Const(indexConstructor), advance(bound(1)),
                advance(apply(LymTerm.Const(position.accessor), bound(1), bound(0))), witness))

        val recursive = LName("m.fill")
        val levels = listOf(CoreLevel.Succ(universe))
        val natRec = checkNotNull(environment.lookupInductive(nat.name)).recursor.recursorName
        val naturalMotive = LymTerm.Lam(nat, LymTerm.Pi(callback(sized(bound(0)), bound(3)), array(bound(4), sized(bound(1)))))
        val nilType = callback(zeroSize, bound(2))
        val nil = LymTerm.App(LymTerm.Const(family.child("nil"), listOf(universe)), bound(3))
        val empty = SirValue.Constructor(family, family.child("nil"), listOf(universe),
            genericArguments = listOf(bound(if (extraWork) 4 else 3)))
        val overflow = BigInteger.valueOf(Int.MAX_VALUE.toLong() + 1)
        val emptyCase = if (extraWork) SirValue.Let(size,
            SirValue.Constructor(size.name, sizeConstructor, fields = listOf(SirValue.Natural(overflow))), empty) else empty
        val nilCase = LymTerm.Lam(nilType,
            if (extraWork) LymTerm.Let(size, sized(CorePrelude.natLiteral(overflow)), nil.weaken(1)) else nil)

        val recursionType = LymTerm.Pi(callback(sized(bound(0)), bound(3)), array(bound(4), sized(bound(1))))
        val headType = callback(sized(succ(bound(1))), bound(4))
        val tailIndex = indexOf(sized(bound(2)))
        val termHead = LymTerm.App(bound(0), LymTerm.App(LymTerm.Const(first), bound(2)))
        val termTail = LymTerm.App(bound(1), LymTerm.Lam(tailIndex,
            LymTerm.App(bound(1), apply(LymTerm.Const(next), sized(bound(3)), bound(0)))))
        val cons = apply(LymTerm.Const(family.child("cons"), listOf(universe)), bound(5), sized(bound(2)), termHead, termTail)
        val consCase = LymTerm.Lam(nat, LymTerm.Lam(recursionType, LymTerm.Lam(headType, cons)))
        val newIndex = SirValue.Call(next, emptyList(), listOf(sized(bound(3))), listOf(SirValue.Local(6)))
        val tail = SirValue.RecursiveCall(0, 3,
            listOf(SirValue.Lambda(listOf(tailIndex), SirValue.Apply(SirValue.Local(5), listOf(newIndex)))))
        val head = SirValue.Apply(SirValue.Local(5), listOf(SirValue.Call(first, emptyList(), emptyList(), listOf(SirValue.Local(3)))))
        val fields = SirValue.Constructor(family, family.child("cons"), listOf(universe), listOf(bound(5), sized(bound(2))), listOf(head, tail))
        val naturalMatch = SirValue.Match(nat.name, levels, emptyList(), emptyList(), naturalMotive, SirValue.Local(1),
            listOf(SirCase(zero, emptyList(), SirValue.Lambda(listOf(nilType), emptyCase)),
                SirCase(successor, listOf(nat, recursionType), SirValue.Lambda(listOf(headType), fields))))
        publish(SirFunction(recursive, universeParameters, listOf(elementSort, nat, callback(sized(bound(0)), bound(1))),
            array(bound(2), sized(bound(1))), SirValue.Apply(naturalMatch, listOf(SirValue.Local(2))), 1),
            apply(LymTerm.Const(natRec, levels), naturalMotive, nilCase, consCase, bound(1), bound(0)))

        val sizeRec = checkNotNull(environment.lookupInductive(size.name)).recursor.recursorName
        val dependent = wrapper != TabulationWrapper.DIRECT
        val make = LymTerm.Pi(callback(bound(0), bound(3)), array(bound(4), bound(1)))
        val sizeMotive = LymTerm.Lam(size, if (dependent) LymTerm.Pi(callback(bound(0), bound(3)), make.weaken(1)) else make)
        val unpackedCallback = callback(sized(bound(0)), bound(3))
        val prefix = if (dependent) 1 else 0
        val loop = SirValue.Call(recursive, listOf(universe), listOf(bound(4 + prefix)),
            listOf(SirValue.Local(3), SirValue.Local(4 + prefix)))
        val loopTerm = apply(LymTerm.Const(recursive, listOf(universe)), bound(4 + prefix), bound(1 + prefix), bound(0))
        val branch = if (dependent) SirValue.Lambda(listOf(unpackedCallback.weaken(1)), loop) else loop
        val branchTerm = if (dependent) LymTerm.Lam(unpackedCallback.weaken(1), loopTerm) else loopTerm
        val unpack = SirValue.Match(size.name, levels, emptyList(), emptyList(), sizeMotive, SirValue.Local(1),
            listOf(SirCase(sizeConstructor, listOf(nat), SirValue.Lambda(listOf(unpackedCallback), branch))))
        val sizeCase = LymTerm.Lam(nat, LymTerm.Lam(unpackedCallback, branchTerm))
        val unpackTerm = apply(LymTerm.Const(sizeRec, levels), sizeMotive, sizeCase, bound(1))
        val resultSir: SirValue
        val resultTerm: LymTerm
        if (dependent) {
            val closureType = LymTerm.Pi(callback(bound(1), bound(2)), array(bound(3), bound(2)))
            val strictArgument = wrapper == TabulationWrapper.DEPENDENT_WITH_STRICT_ARGUMENT
            val forwarded = if (strictArgument) SirValue.Let(size,
                SirValue.Constructor(size.name, sizeConstructor, fields = listOf(SirValue.Natural(overflow))), SirValue.Local(2))
                else SirValue.Local(2)
            val forwardedTerm = if (strictArgument) LymTerm.Let(size, sized(CorePrelude.natLiteral(overflow)), bound(1)) else bound(0)
            resultSir = SirValue.Let(closureType, SirValue.Apply(unpack, listOf(forwarded)),
                SirValue.Apply(SirValue.Local(3), listOf(SirValue.Local(2))))
            resultTerm = LymTerm.Let(closureType, LymTerm.App(unpackTerm, forwardedTerm), LymTerm.App(bound(0), bound(1)))
        } else {
            resultSir = SirValue.Apply(unpack, listOf(SirValue.Local(2)))
            resultTerm = LymTerm.App(unpackTerm, bound(0))
        }
        publish(SirFunction(name, universeParameters, listOf(elementSort, size, callback(bound(0), bound(1))),
            array(bound(2), bound(1)), resultSir, 1), resultTerm, operation)
    }

    private fun InstallationTransaction.slots(increasingLength: Boolean = true, arrayFamily: LName = family) {
        inductive(UncheckedInductive(nat.name, type(0), listOf(
            UncheckedConstructor(zero, nat), UncheckedConstructor(successor, LymTerm.Pi(nat, nat)),
        )))
        bindNaturalLiterals()
        inductive(UncheckedRecordClass(size.name, type(0),
            listOf(UncheckedConstructor(sizeConstructor, LymTerm.Pi(nat, size))), listOf("toNat")))
        val toNat = checkNotNull(queryRecordAccessor(size.name.child("toNat"))).accessor
        val nilType = lccTerm { pi("A", elementSort) { const(arrayFamily, universe)("A".v, const(sizeConstructor)(const(zero))) } }
        val consType = lccTerm {
            pi("A", elementSort) {
                pi("k", size) {
                    pi("head", "A".v) {
                        pi("tail", const(arrayFamily, universe)("A".v, "k".v)) {
                            val length = if (increasingLength) const(sizeConstructor)(const(successor)(const(toNat)("k".v))) else "k".v
                            const(arrayFamily, universe)("A".v, length)
                        }
                    }
                }
            }
        }
        inductive(UncheckedInductive(arrayFamily, LymTerm.Pi(elementSort, LymTerm.Pi(size, elementSort)), listOf(
            UncheckedConstructor(arrayFamily.child("nil"), nilType), UncheckedConstructor(arrayFamily.child("cons"), consType),
        ), universeParameters, parameterCount = 1))
    }

    private fun InstallationTransaction.publish(sir: SirFunction, body: LymTerm, intrinsic: String? = null) {
        val domains = sir.parameterTypes
        val definition = UncheckedDeclaration(sir.name, domains.foldRight(sir.returnType, LymTerm::Pi),
            domains.foldRight(body, LymTerm::Lam), universeParameters = sir.universeParameters)
        program(sir, definition, intrinsic = intrinsic)
    }
}
