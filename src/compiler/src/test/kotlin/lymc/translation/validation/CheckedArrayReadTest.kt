package lymc.translation.validation

import java.math.BigInteger
import lymc.core.CoreLevel
import lymc.core.CorePrelude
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
import lymc.erasure.lowerEffectToMir
import lymc.erasure.lowerToMir
import lymc.installation.CheckedModule
import lymc.installation.ModuleInstallation
import lymc.installation.InstallationTransaction
import lymc.mir.MirDataType
import lymc.mir.MirEffectBlock
import lymc.mir.MirEffectTerminator
import lymc.mir.MirFunction
import lymc.mir.MirProgram
import lymc.mir.MirValue
import lymc.sir.SirCase
import lymc.sir.EffectCore
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectTerminator
import lymc.sir.SirFunction
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertSame

class CheckedArrayReadTest {
    private val slots = LName("fixture.Slots")
    private val empty = slots.child("empty")
    private val cons = slots.child("cons")
    private val read = LName("fixture.read")
    private val first = LName("fixture.first")
    private val inBounds = LymTerm.Const(LName("fixture.InBounds"))
    private val allowed = LymTerm.Const(LName("fixture.Allowed"))
    private val witness = LymTerm.Const(allowed.name.child("intro"))
    private val impossible = LymTerm.Const(CorePrelude.FALSE_PROP)
    private val nat = LymTerm.Const(CorePrelude.NAT)
    private val zero = LymTerm.Const(nat.name.child("Zero"))
    private val succ = LymTerm.Const(nat.name.child("Succ"))
    private val size = LymTerm.Const(CorePrelude.SIZE)
    private val sizeIntro = LymTerm.Const(size.name.child("intro"))
    private val universe = CoreLevel.Param(0)
    private val element = type(universe)

    @Test fun anInBoundsLiteralCannotReplaceTheCheckedArrayIndex() {
        val entry = checkNotNull(installReadModule().programOf(first)).prepare()
        val mir = lowerToMir(entry)
        val original = mir.functions.single()
        val arrayRead = assertIs<MirValue.ReadArray>(original.returnExpression)
        assertEquals(MirValue.Parameter(0), arrayRead.receiver)
        val index = MirDataType(CorePrelude.NAT.value)
        assertEquals(MirValue.Natural(index, BigInteger.ZERO), arrayRead.index)
        assertSame(mir, CheckedMir.verifyErasure(entry, mir).program)

        val tampered = arrayRead.copy(index = MirValue.Natural(index, BigInteger.ONE))
        val candidate = MirProgram(listOf(MirFunction(original.name, original.ordinaryParameterTypes, original.ordinaryReturnType, tampered)))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, candidate)
        }.message.orEmpty(), "changes a natural literal")
    }

    @Test fun pureAndEffectBodiesConstructTheSameNativeArrayInOperandOrder() {
        val pureName = LName("fixture.pureArray")
        val effectName = LName("fixture.effectArray")
        val concrete = listOf(level(0))
        val zeroSize = sized(zero)
        val oneSize = sized(app(succ, zero))
        val twoSize = sized(app(succ, app(succ, zero)))
        val result = app(LymTerm.Const(slots, concrete), nat, twoSize)
        val emptyValue = SirValue.Constructor(slots, empty, concrete, listOf(nat))
        fun cell(length: LymTerm, head: SirValue, tail: SirValue) =
            SirValue.Constructor(slots, cons, concrete, listOf(nat, length), listOf(head, tail))
        fun sourceValue(first: Int) = cell(oneSize, SirValue.Local(first),
            cell(zeroSize, SirValue.Local(first + 1), emptyValue))
        val coreArray = app(LymTerm.Const(cons, concrete), nat, oneSize, bound(1),
            app(LymTerm.Const(cons, concrete), nat, zeroSize, bound(0), app(LymTerm.Const(empty, concrete), nat)))
        val domains = listOf(nat, nat)
        val module = ModuleInstallation().install("fixture") {
            installStorage()
            publish(SirFunction(LName("fixture.length"), listOf(universe.id), listOf(element, size, array(bound(1), bound(0))),
                size, SirValue.IndexUse(1, "n"), 2), bound(1), intrinsic = "array.length")
            computationFixture()
            publish(SirFunction(pureName, emptyList(), domains, result, sourceValue(0), 0), coreArray)
            val signature = app(LymTerm.Const(EffectCore.computation, concrete), bound(3), bound(2), result)
            val body = app(LymTerm.Const(EffectCore.done, concrete), bound(3), bound(2), result, coreArray)
            val workerDomains = listOf(type(0), type(0)) + domains
            val blocks = listOf(SirEffectBlock(null, SirEffectTerminator.Return(sourceValue(EffectCore.ambientBinders))))
            effectProgram(SirEffectFunction(effectName, domains, result, blocks), UncheckedDeclaration(effectName,
                workerDomains.foldRight(signature, LymTerm::Pi), workerDomains.foldRight(body, LymTerm::Lam)), exported = true)
        }
        val pure = checkNotNull(module.programOf(pureName)).prepare()
        val pureProgram = lowerToMir(pure)
        val pureBody = pureProgram.functions.single()
        val pureFirst = assertIs<MirValue.PrependArray>(pureBody.returnExpression)
        val pureSecond = assertIs<MirValue.PrependArray>(pureFirst.tail)
        assertEquals(MirValue.Parameter(0), pureFirst.head)
        assertEquals(MirValue.Parameter(1), pureSecond.head)
        assertEquals(MirValue.EmptyArray(pureFirst.type), pureSecond.tail)
        assertSame(pureProgram, CheckedMir.verifyErasure(pure, pureProgram).program)
        val pureSwapped = pureFirst.copy(head = pureSecond.head, tail = pureSecond.copy(head = pureFirst.head))
        val changedPure = MirProgram(listOf(MirFunction(pureBody.name, pureBody.ordinaryParameterTypes, pureBody.ordinaryReturnType, pureSwapped)))
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedMir.verifyErasure(pure, changedPure) }.message.orEmpty(),
            "changes the returned operand")

        val effect = checkNotNull(module.effectExecutionEntryOf(effectName))
        val effectProgram = lowerEffectToMir(effect)
        val worker = effectProgram.functions.single()
        val block = worker.blocks.single()
        val first = assertIs<MirValue.PrependArray>(assertIs<MirEffectTerminator.Return>(block.terminator).value)
        val second = assertIs<MirValue.PrependArray>(first.tail)
        assertEquals(pureFirst.type, first.type)
        assertEquals(MirValue.BlockLocal(0), first.head)
        assertEquals(MirValue.BlockLocal(1), second.head)
        assertEquals(pureSecond.tail, second.tail)
        assertSame(effectProgram, CheckedEffectMir.verifyErasure(effect, effectProgram).program)

        val swapped = first.copy(head = second.head, tail = second.copy(head = first.head))
        val changedBlock = MirEffectBlock(block.id, block.parameters, block.instructions, MirEffectTerminator.Return(swapped))
        val changed = MirProgram(listOf(MirFunction(worker.name, worker.parameterTypes, worker.returnType, listOf(changedBlock))))
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(effect, changed) }.message.orEmpty(),
            "changed return operand")
    }

    private fun installReadModule(): CheckedModule {
        val bool = CorePrelude.boolType()
        val concrete = listOf(level(0))
        val zeroLiteral = CorePrelude.natLiteral(BigInteger.ZERO)
        val length = sized(app(succ, app(succ, zero)))
        val array = app(LymTerm.Const(slots, concrete), bool, length)
        return ModuleInstallation().install("fixture") {
            inductive(UncheckedInductive(CorePrelude.BOOL, type(0), listOf(
                UncheckedConstructor(CorePrelude.FALSE, bool), UncheckedConstructor(CorePrelude.TRUE, bool),
            )))
            val toNat = installStorage()
            installReader(toNat)
            val call = SirValue.Call(read, concrete, listOf(bool, length),
                listOf(SirValue.Local(0), SirValue.Natural(BigInteger.ZERO)))
            val body = SirValue.Apply(call, listOf(SirValue.Proof(witness)))
            publish(SirFunction(first, emptyList(), listOf(array), bool, body, 0),
                app(LymTerm.Const(read, concrete), bool, length, bound(0), zeroLiteral, witness))
        }
    }

    private fun InstallationTransaction.installStorage(): LymTerm.Const {
        inductive(UncheckedInductive(nat.name, type(0), listOf(
            UncheckedConstructor(zero.name, nat), UncheckedConstructor(succ.name, LymTerm.Pi(nat, nat)),
        )))
        bindNaturalLiterals()
        inductive(UncheckedRecordClass(size.name, type(0),
            listOf(UncheckedConstructor(sizeIntro.name, LymTerm.Pi(nat, size))), listOf("toNat")))
        val toNat = LymTerm.Const(checkNotNull(queryRecordAccessor(size.name.child("toNat"))).accessor)
        val tail = array(bound(2), bound(1))
        val cell = array(bound(3), sized(app(succ, app(toNat, bound(2)))))
        inductive(UncheckedInductive(slots, LymTerm.Pi(element, LymTerm.Pi(size, element)), listOf(
            UncheckedConstructor(empty, LymTerm.Pi(element, array(bound(0), sized(zero)))),
            UncheckedConstructor(cons, LymTerm.Pi(element, LymTerm.Pi(size, LymTerm.Pi(bound(1), LymTerm.Pi(tail, cell))))),
        ), universeParameters = listOf(universe.id), parameterCount = 1))
        return toNat
    }

    private fun InstallationTransaction.installReader(toNat: LymTerm.Const) {
        inductive(UncheckedInductive(impossible.name, prop(), emptyList()))
        inductive(UncheckedInductive(allowed.name, prop(), listOf(UncheckedConstructor(witness.name, allowed))))
        val natRec = checkNotNull(environment.lookupInductive(nat.name)).recursor.recursorName

        installBounds(natRec)

        fun valid(length: LymTerm, index: LymTerm) = app(inBounds, app(toNat, length), index)
        fun nextSize(length: LymTerm) = sized(app(succ, app(toNat, length)))
        fun reader(length: LymTerm, result: LymTerm) = LymTerm.Pi(nat,
            LymTerm.Pi(valid(length.weaken(1), bound(0)), result.weaken(2)))

        val motiveLevel = CoreLevel.Succ(universe)
        val arrayRec = checkNotNull(environment.lookupInductive(slots)).recursor
        val arrayLevels = arrayRec.universeParameters.map { if (it == universe.id) universe else motiveLevel }
        val arrayMotive = LymTerm.Lam(size, LymTerm.Lam(array(bound(4), bound(0)), reader(bound(1), bound(5))))
        val absurd = checkNotNull(environment.lookupInductive(impossible.name)).recursor.recursorName
        val absurdMotive = LymTerm.Lam(impossible, bound(6))
        val emptyTerm = LymTerm.Lam(nat, LymTerm.Lam(impossible,
            app(LymTerm.Const(absurd, listOf(motiveLevel)), absurdMotive, bound(0))))
        val eliminateImpossible = SirValue.RecursorCall(absurd, listOf(motiveLevel),
            listOf(SirValue.TypeValue(absurdMotive), SirValue.Proof(bound(0))))
        val emptyCase = SirValue.Lambda(listOf(nat), SirValue.Lambda(listOf(impossible), eliminateImpossible))

        // The cons branch binds k, head, tail, the tail reader and the requested index.
        val cellBinders = listOf(size, bound(4), array(bound(5), bound(1)), reader(bound(2), bound(6)))
        val predecessorReader = LymTerm.Pi(valid(nextSize(bound(5)), bound(0)), bound(10))
        val indexMotive = LymTerm.Lam(nat, predecessorReader)
        val predecessorProof = valid(bound(6), bound(1))
        val nextTerm = listOf(nat, predecessorReader, predecessorProof)
            .foldRight(app(bound(4), bound(2), bound(0)), LymTerm::Lam)
        val indexTerm = app(LymTerm.Const(natRec, listOf(motiveLevel)), indexMotive,
            LymTerm.Lam(allowed, bound(4)), nextTerm, bound(0))
        val cellTerm = (cellBinders + nat).foldRight(indexTerm, LymTerm::Lam)
        val indexCase = SirValue.Match(nat.name, listOf(motiveLevel), emptyList(), emptyList(), indexMotive,
            SirValue.Local(8), listOf(
                SirCase(zero.name, emptyList(), SirValue.Lambda(listOf(allowed), SirValue.Local(5))),
                SirCase(succ.name, listOf(nat, predecessorReader), SirValue.Lambda(listOf(predecessorProof),
                    SirValue.Apply(SirValue.RecursiveCall(0, 6, listOf(SirValue.Local(9))), listOf(SirValue.Proof(bound(0)))))),
            ))
        val matched = SirValue.Match(slots, arrayLevels, listOf(bound(3)), listOf(bound(2)), arrayMotive, SirValue.Local(2),
            listOf(SirCase(empty, emptyList(), emptyCase), SirCase(cons, cellBinders, SirValue.Lambda(listOf(nat), indexCase))),
            structuralReturn = true)
        val domains = listOf(element, size, array(bound(1), bound(0)), nat)
        val result = LymTerm.Pi(valid(bound(2), bound(0)), bound(4))
        val body = app(LymTerm.Const(arrayRec.recursorName, arrayLevels), bound(3), arrayMotive, emptyTerm, cellTerm,
            bound(2), bound(1), bound(0))
        publish(SirFunction(read, listOf(universe.id), domains, result, SirValue.Apply(matched, listOf(SirValue.Local(3))), 2),
            body, intrinsic = "array.read")
    }

    private fun InstallationTransaction.installBounds(natRec: LName) {
        // Zero length is impossible. A successor length admits position zero and
        // checks each successor position against the preceding length.
        val predicate = LymTerm.Pi(nat, prop())
        val body = lccTerm {
            val recurse = const(natRec, level(1))
            val empty = lam("i", nat) { impossible }
            val nonempty = lam("k", nat) { lam("valid", predicate) { lam("i", nat) {
                val predecessor = lam("j", nat) { lam("unused", prop) { "valid".v("j".v) } }
                recurse(lam("j", nat) { prop }, allowed, predecessor, "i".v)
            } } }
            lam("n", nat) { recurse(lam("k", nat) { predicate }, empty, nonempty, "n".v) }
        }
        define(UncheckedDeclaration(inBounds.name, LymTerm.Pi(nat, predicate), body))
    }

    private fun app(function: LymTerm, vararg arguments: LymTerm): LymTerm = arguments.fold(function, LymTerm::App)
    private fun array(value: LymTerm, length: LymTerm): LymTerm = app(LymTerm.Const(slots, listOf(universe)), value, length)
    private fun sized(value: LymTerm): LymTerm = app(sizeIntro, value)

    private fun InstallationTransaction.publish(sir: SirFunction, body: LymTerm, intrinsic: String? = null) {
        val domains = sir.parameterTypes
        program(sir, UncheckedDeclaration(sir.name, domains.foldRight(sir.returnType, LymTerm::Pi),
            domains.foldRight(body, LymTerm::Lam), universeParameters = sir.universeParameters), intrinsic = intrinsic)
    }
}
