package lymc.translation.validation

import java.math.BigInteger
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.UncheckedRecordClass
import lymc.core.bound
import lymc.core.level
import lymc.core.prop
import lymc.core.type
import lymc.erasure.lowerPureToMir
import lymc.erasure.lowerToMir
import lymc.installation.ModuleInstallation
import lymc.installation.InstallationTransaction
import lymc.mir.MirCase
import lymc.mir.MirConstructor
import lymc.mir.MirDataType
import lymc.mir.MirFunction
import lymc.mir.MirProgram
import lymc.mir.MirValue
import lymc.mir.MirVariant
import lymc.mir.MirVariantConstructor
import lymc.mir.reachableFrom
import lymc.sir.SirCase
import lymc.sir.SirFunction
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertSame
import kotlin.test.assertTrue

class CheckedMirTest {
    @Test fun ghostLocalsEraseWithoutChangingTheRetainedSlot() {
        val name = LName("m.choose")
        val tag = LymTerm.Const(LName("m.Tag"))
        val parameters = listOf(tag, tag)
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(tag.name.child("tag"), tag))))
            val retained = SirValue.Let(tag, SirValue.Local(1), SirValue.Local(3))
            val ghost = SirValue.Let(tag, SirValue.Ghost(bound(1)), retained)
            val body = LymTerm.Let(tag, bound(1), LymTerm.Let(tag, bound(1), bound(0)))
            publish(SirFunction(name, emptyList(), parameters, tag, ghost, 0), body)
        }

        val entry = checkNotNull(installed.programOf(name)).prepare()
        val program = lowerToMir(entry)
        val function = program.functions.single()
        assertEquals(MirValue.Let(function.ordinaryReturnType, MirValue.Parameter(1), MirValue.Local(0)), function.returnExpression)
        assertSame(program, CheckedMir.verifyErasure(entry, program).program)
    }

    @Test fun anEmptyProofEliminationCannotExchangePlacesWithAValue() {
        val tag = LymTerm.Const(LName("m.Tag"))
        val impossible = LymTerm.Const(LName("m.Impossible"))
        val absurd = LName("m.absurd")
        val identity = LName("m.identity")
        val motive = LymTerm.Lam(impossible, tag)
        val universes = listOf(level(1))
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(tag.name.child("tag"), tag))))
            inductive(UncheckedInductive(impossible.name, prop(), emptyList()))
            val recursor = LymTerm.Const(impossible.name.child("rec"), universes)
            val match = SirValue.Match(impossible.name, universes, emptyList(), emptyList(), motive, SirValue.Local(1), emptyList())
            publish(SirFunction(absurd, emptyList(), listOf(tag, impossible), tag, match, 0),
                LymTerm.App(LymTerm.App(recursor, motive), bound(0)))
            publish(SirFunction(identity, emptyList(), listOf(tag), tag, SirValue.Local(0), 0), bound(0))
        }
        val emptyEntry = checkNotNull(installed.programOf(absurd)).prepare()
        val erased = lowerToMir(emptyEntry)
        val body = erased.functions.single()
        val impossibleValue = MirValue.Unreachable(assertIs<MirDataType>(body.ordinaryReturnType))
        assertEquals(1, body.ordinaryParameterTypes.size)
        assertEquals(impossibleValue, body.returnExpression)
        CheckedMir.verifyErasure(emptyEntry, erased)

        fun candidate(name: LName, value: MirValue): MirProgram =
            MirProgram(listOf(MirFunction(name.value, body.ordinaryParameterTypes, body.ordinaryReturnType, value)))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(emptyEntry, candidate(absurd, MirValue.Parameter(0)))
        }.message.orEmpty(), "changes the checked empty elimination")
        val valueEntry = checkNotNull(installed.programOf(identity)).prepare()
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(valueEntry, candidate(identity, impossibleValue))
        }.message.orEmpty(), "changes the returned operand")
    }

    @Test fun anImportedPureSlotCannotBeReplacedByALocalBody() {
        val tag = LymTerm.Const(LName("library.Tag"))
        val target = LName("library.choose")
        val supplier = ModuleInstallation().install("library") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(tag.name.child("tag"), tag))))
            publish(SirFunction(target, emptyList(), listOf(tag, tag), tag, SirValue.Local(0), 0), bound(1))
        }
        val installer = ModuleInstallation()
        val library = installer.installInterface("library", emptyList(), emptySet(), supplier.exports, supplier.publicationInterface())
        val name = LName("client.entry")
        val client = installer.install("client", listOf(library)) {
            val call = SirValue.Call(target, emptyList(), emptyList(), listOf(SirValue.Local(0), SirValue.Local(1)))
            publish(SirFunction(name, emptyList(), listOf(tag, tag), tag, call, 0),
                LymTerm.App(LymTerm.App(LymTerm.Const(target), bound(1)), bound(0)))
        }
        val entry = checkNotNull(client.programOf(name)).prepare()
        val program = lowerToMir(entry)
        CheckedMir.verifyErasure(entry, program)
        val (caller, slot) = program.functions
        assertTrue(slot.importedInterface)
        val replacement = MirFunction(slot.name, slot.ordinaryParameterTypes, slot.ordinaryReturnType, MirValue.Parameter(1))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, MirProgram(listOf(caller, replacement)))
        }.message.orEmpty(), "changes the imported interface status")
    }

    @Test fun importedGenericCallsRetainTheirCheckedTypeArguments() {
        val tag = LymTerm.Const(LName("library.Tag"))
        val other = LymTerm.Const(LName("library.Other"))
        val target = LName("library.choose")
        val constructor = tag.name.child("tag")
        val supplier = ModuleInstallation().install("library") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(constructor, tag))))
            inductive(UncheckedInductive(other.name, type(0), listOf(UncheckedConstructor(other.name.child("other"), other))))
            publish(SirFunction(target, emptyList(), listOf(type(0), type(0), bound(1), bound(1)), tag,
                SirValue.Constructor(tag.name, constructor, fields = emptyList()), 2), LymTerm.Const(constructor))
        }
        val installer = ModuleInstallation()
        val library = installer.installInterface("library", emptyList(), emptySet(), supplier.exports, supplier.publicationInterface())
        val name = LName("client.entry")
        val client = installer.install("client", listOf(library)) {
            val call = SirValue.Call(target, emptyList(), listOf(tag, other), listOf(SirValue.Local(0), SirValue.Local(1)))
            val body = listOf(tag, other, bound(1), bound(0)).fold(LymTerm.Const(target) as LymTerm, LymTerm::App)
            publish(SirFunction(name, emptyList(), listOf(tag, other), tag, call, 0), body)
        }
        val entry = checkNotNull(client.programOf(name)).prepare()
        val program = lowerToMir(entry)
        val checked = CheckedMir.verifyErasure(entry, program)
        val (caller, callee) = program.functions
        val call = assertIs<MirValue.Call>(caller.returnExpression)
        assertEquals(caller.ordinaryParameterTypes.withIndex().associate { it.index to it.value }, call.typeArguments)
        assertEquals(call.typeArguments, assertIs<MirValue.Call>(checked.rootedAt(0).program.functions.first().returnExpression).typeArguments)

        val reversed = mapOf(0 to call.typeArguments.getValue(1), 1 to call.typeArguments.getValue(0))
        val altered = MirFunction(caller.name, caller.ordinaryParameterTypes, caller.ordinaryReturnType,
            MirValue.Call(call.target, call.arguments.reversed(), reversed))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, MirProgram(listOf(altered, callee)))
        }.message.orEmpty(), "changes the checked type arguments")
    }

    @Test fun multiplePureRootsShareOnlyTheExactCheckedCallee() {
        val selector = LName("m.select")
        val first = LName("m.first")
        val second = LName("m.second")
        val tag = LymTerm.Const(LName("m.Tag"))
        val domains = listOf(tag, tag)
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(tag.name.child("tag"), tag))))
            publish(SirFunction(selector, emptyList(), domains, tag, SirValue.Local(0), 0), bound(1))
            for ((name, order) in listOf(first to listOf(0, 1), second to listOf(1, 0))) {
                val call = SirValue.Call(selector, emptyList(), emptyList(), order.map { SirValue.Local(it) })
                val body = order.map { bound(1 - it) }.fold(LymTerm.Const(selector) as LymTerm, LymTerm::App)
                publish(SirFunction(name, emptyList(), domains, tag, call, 0), body)
            }
        }
        val roots = listOf(first, second).map { checkNotNull(installed.programOf(it)).prepare().function }
        val bindings = roots.withIndex().associate { it.index to it.value }
        val candidate = lowerPureToMir(roots)
        val checked = CheckedMir.verifyErasure(bindings, candidate)
        assertEquals(listOf(0, 1), checked.roots)
        assertEquals(listOf(first.value, second.value, selector.value), candidate.functions.map { it.name })
        assertEquals(listOf(0, 1, 2), candidate.reachableFrom(checked.roots))
        assertEquals(listOf(2, 2), candidate.functions.take(2).map { assertIs<MirValue.Call>(it.returnExpression).target })
        assertEquals(listOf(second.value, selector.value), checked.rootedAt(1).program.functions.map { it.name })

        val function = candidate.functions.first()
        val original = assertIs<MirValue.Call>(function.returnExpression)
        val wrong = MirFunction(function.name, function.ordinaryParameterTypes, function.ordinaryReturnType, MirValue.Call(1, original.arguments))
        val replaced = MirProgram(listOf(wrong) + candidate.functions.drop(1))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(bindings, replaced)
        }.message.orEmpty(), "changes a call specialization")
    }

    @Test fun nominalConstructionKeepsOnlyTheCheckedDataFields() {
        val name = LName("m.pack")
        val tag = LymTerm.Const(LName("m.Tag"))
        val truth = LymTerm.Const(LName("m.Truth"))
        val evidence = LymTerm.Const(truth.name.child("intro"))
        val result = LymTerm.Const(LName("m.Container"))
        val stored = result.name.child("stored")
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(tag.name.child("tag"), tag))))
            inductive(UncheckedInductive(truth.name, prop(), listOf(UncheckedConstructor(evidence.name, truth))))
            inductive(UncheckedInductive(result.name, type(0), listOf(
                UncheckedConstructor(result.name.child("empty"), result),
                UncheckedConstructor(stored, LymTerm.Pi(truth, LymTerm.Pi(tag, result))),
            )))
            val returned = SirValue.Constructor(result.name, stored, fields = listOf(SirValue.Proof(evidence), SirValue.Local(1)))
            val body = LymTerm.App(LymTerm.App(LymTerm.Const(stored), evidence), bound(0))
            publish(SirFunction(name, emptyList(), listOf(tag, tag), result, returned, 0), body)
        }
        val entry = checkNotNull(installed.programOf(name)).prepare()
        val mir = lowerToMir(entry)
        CheckedMir.verifyErasure(entry, mir)
        val function = mir.functions.single()
        val construction = assertIs<MirValue.Constructor>(function.returnExpression)
        val tagType = MirDataType(tag.name.value, MirVariant(listOf(MirVariantConstructor(tag.name.child("tag").value, emptyList()))))
        assertEquals(MirConstructor(stored.value, listOf(tagType)), construction.constructor)
        assertEquals(listOf(MirValue.Parameter(1)), construction.fields)

        fun candidate(value: MirValue): MirProgram =
            MirProgram(listOf(MirFunction(function.name, function.ordinaryParameterTypes, function.ordinaryReturnType, value)))

        val missingField = MirValue.Constructor(construction.type, MirConstructor(stored.value))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, candidate(missingField))
        }.message.orEmpty(), "exact nominal constructor")
        val differentOperand = MirValue.Constructor(construction.type, construction.constructor, listOf(MirValue.Parameter(0)))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, candidate(differentOperand))
        }.message.orEmpty(), "changes the returned operand")
    }

    @Test fun recursiveErasureKeepsTheSmallerOperandAndBothCalls() {
        val name = LName("m.recurse")
        val wrapper = LName("m.forward")
        val nat = LymTerm.Const(CorePrelude.NAT)
        val zero = nat.name.child("Zero")
        val next = nat.name.child("Succ")
        val levels = listOf(level(1))
        val tail = LymTerm.Pi(nat, nat)
        val motive = LymTerm.Lam(nat, tail)
        val first = SirValue.RecursiveCall(0, 3, listOf(SirValue.Local(5)))
        val again = SirValue.RecursiveCall(0, 3, listOf(SirValue.Local(6)))
        val selected = SirValue.Match(nat.name, levels, emptyList(), emptyList(), motive, SirValue.Local(2), listOf(
            SirCase(zero, emptyList(), SirValue.Lambda(listOf(nat), SirValue.IndexUse(0, "fixed"))),
            SirCase(next, listOf(nat, tail), SirValue.Lambda(listOf(nat), SirValue.Let(nat, first, again))),
        ), structuralReturn = true)
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(nat.name, type(0), listOf(
                UncheckedConstructor(zero, nat), UncheckedConstructor(next, tail),
            )))
            bindNaturalLiterals()
            val recursor = checkNotNull(environment.lookupInductive(nat.name)).recursor
            val calls = LymTerm.Let(nat, LymTerm.App(bound(1), bound(0)), LymTerm.App(bound(2), bound(0)))
            val successor = LymTerm.Lam(nat, LymTerm.Lam(tail, LymTerm.Lam(nat, calls)))
            val term = listOf(motive, LymTerm.Lam(nat, bound(3)), successor, bound(0), bound(1))
                .fold(LymTerm.Const(recursor.recursorName, levels) as LymTerm, LymTerm::App)
            val result = SirValue.Apply(selected, listOf(SirValue.Local(1)))
            publish(SirFunction(name, emptyList(), listOf(nat, nat, nat), nat, result, 1), term)

            val call = SirValue.Call(name, emptyList(), listOf(bound(1)), listOf(SirValue.Local(1), SirValue.Local(0)))
            val core = listOf(bound(1), bound(0), bound(1)).fold(LymTerm.Const(name) as LymTerm, LymTerm::App)
            publish(SirFunction(wrapper, emptyList(), listOf(nat, nat), nat, call, 0), core)
        }
        val entry = checkNotNull(installed.programOf(wrapper)).prepare()
        val mir = lowerToMir(entry)
        val verified = CheckedMir.verifyErasure(entry, mir)
        val isolated = verified.rootedAt(1).program.functions.single()
        assertEquals(name.value, isolated.name)
        val isolatedBody = assertIs<MirValue.Let>(assertIs<MirValue.Match>(isolated.returnExpression).cases[1].body)
        assertEquals(0, assertIs<MirValue.Call>(isolatedBody.initializer).target)
        assertEquals(0, assertIs<MirValue.Call>(isolatedBody.body).target)
        val outer = mir.functions[0]
        val function = mir.functions[1]
        val forwarded = assertIs<MirValue.Call>(outer.returnExpression)
        assertEquals(listOf(MirValue.Parameter(1), MirValue.Parameter(0), MirValue.Parameter(0)), forwarded.arguments)
        val match = assertIs<MirValue.Match>(function.returnExpression)
        assertEquals(MirValue.Parameter(1), match.subject)
        val successor = match.cases[1]
        val body = assertIs<MirValue.Let>(successor.body)
        val firstCall = assertIs<MirValue.Call>(body.initializer)
        val secondCall = assertIs<MirValue.Call>(body.body)
        assertEquals(1, firstCall.target)
        assertEquals(1, secondCall.target)
        assertEquals(listOf(MirValue.Parameter(0), MirValue.Local(1), MirValue.Parameter(2)), firstCall.arguments)
        assertEquals(listOf(MirValue.Local(2), MirValue.Local(1), MirValue.Parameter(2)), secondCall.arguments)

        fun candidate(branch: MirValue): MirProgram {
            val cases = listOf(match.cases[0], MirCase(successor.constructor, branch))
            val replaced = MirValue.Match(match.subjectType, match.subject, match.result, cases)
            return MirProgram(listOf(outer, MirFunction(function.name, function.ordinaryParameterTypes, function.ordinaryReturnType, replaced)))
        }
        val originalSubject = MirValue.Call(1, listOf(MirValue.Parameter(0), MirValue.Parameter(1), MirValue.Parameter(2)))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, candidate(body.copy(initializer = originalSubject)))
        }.message.orEmpty(), "changes the returned operand")
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, candidate(body.copy(initializer = MirValue.Parameter(1))))
        }.message.orEmpty(), "drops a call")
    }

    @Test fun wellTypedCasesCannotExchangeTheirBodies() {
        val name = LName("m.select")
        val tag = LName("m.Tag")
        val tagType = LymTerm.Const(tag)
        val domains = listOf(tagType, tagType, tagType)
        val first = tag.child("first")
        val second = tag.child("second")
        val motive = LymTerm.Lam(tagType, tagType)
        val levels = listOf(level(1))
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(tag, type(0), listOf(
                UncheckedConstructor(first, tagType), UncheckedConstructor(second, tagType),
            )))
            val recursor = checkNotNull(environment.lookupInductive(tag)).recursor
            val selected = SirValue.Match(tag, levels, emptyList(), emptyList(), motive, SirValue.Local(0), listOf(
                SirCase(first, emptyList(), SirValue.Local(1)),
                SirCase(second, emptyList(), SirValue.Local(2)),
            ))
            val term = listOf(motive, bound(1), bound(0), bound(2))
                .fold(LymTerm.Const(recursor.recursorName, levels) as LymTerm, LymTerm::App)
            publish(SirFunction(name, emptyList(), domains, tagType, selected, 0), term)
        }
        val entry = checkNotNull(installed.programOf(name)).prepare()
        val mir = lowerToMir(entry)
        val function = mir.functions.single()
        val match = assertIs<MirValue.Match>(function.returnExpression)
        CheckedMir.verifyErasure(entry, mir)
        val exchanged = match.cases.zip(match.cases.reversed()).map { (branch, other) ->
            MirCase(branch.constructor, other.body)
        }
        val wrongBody = MirValue.Match(match.subjectType, match.subject, match.result, exchanged)
        val candidate = MirProgram(listOf(MirFunction(function.name, function.ordinaryParameterTypes, function.ordinaryReturnType, wrongBody)))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, candidate)
        }.message.orEmpty(), "changes the returned operand")
    }

    @Test fun aWellTypedClosureCannotCaptureAnotherParameter() {
        val name = LName("m.capture")
        val tag = LName("m.Tag")
        val tagType = LymTerm.Const(tag)
        val parameters = listOf(tagType, tagType)
        val closure = SirValue.Lambda(listOf(tagType), SirValue.Local(1))
        val sir = SirFunction(name, emptyList(), parameters, LymTerm.Pi(tagType, tagType), closure, 0)
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(tag, type(0), listOf(UncheckedConstructor(tag.child("tag"), tagType))))
            publish(sir, LymTerm.Lam(tagType, bound(1)))
        }
        val entry = checkNotNull(installed.programOf(name)).prepare()
        val lowered = lowerToMir(entry)
        val function = lowered.functions.single()
        val lambda = assertIs<MirValue.Lambda>(function.returnExpression)
        CheckedMir.verifyErasure(entry, lowered)

        val replaced = lambda.copy(body = MirValue.Parameter(0))
        val candidate = MirProgram(listOf(MirFunction(function.name, function.ordinaryParameterTypes, function.ordinaryReturnType, replaced)))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, candidate)
        }.message.orEmpty(), "changes the returned operand")
    }

    @Test fun aWellTypedCandidateCannotDropAnUnusedLocalInitializer() {
        val name = LName("m.keep")
        val tag = LName("m.Tag")
        val tagType = LymTerm.Const(tag)
        val domains = listOf(tagType, tagType)
        val sir = SirFunction(name, emptyList(), domains, tagType,
            SirValue.Let(tagType, SirValue.Local(0), SirValue.Local(1)), 0)
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(tag, type(0), listOf(UncheckedConstructor(tag.child("tag"), tagType))))
            publish(sir, LymTerm.Let(tagType, bound(1), bound(1)))
        }
        val entry = checkNotNull(installed.programOf(name)).specialize(emptyList(), emptyList())
        val correct = lowerToMir(entry)
        val function = correct.functions.single()
        val binding = assertIs<MirValue.Let>(function.returnExpression)
        CheckedMir.verifyErasure(entry, correct)

        fun candidate(value: MirValue) = MirProgram(listOf(MirFunction(name.value, function.ordinaryParameterTypes, function.ordinaryReturnType, value)))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, candidate(binding.body))
        }.message.orEmpty(), "drops or changes a local binding")
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, candidate(binding.copy(initializer = binding.body)))
        }.message.orEmpty(), "changes the returned operand")
    }

    @Test fun aWellTypedCandidateCannotReplaceTheActualReturnedValue() {
        val name = LName("m.keep")
        val tag = LName("m.Tag")
        val tagType: LymTerm = LymTerm.Const(tag)
        val domains = listOf(tagType, tagType)
        val sir = SirFunction(name, emptyList(), domains, tagType, SirValue.Local(1), genericParameterCount = 0)
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(tag, type(0), listOf(UncheckedConstructor(tag.child("tag"), tagType))))
            publish(sir, bound(0))
        }
        val entry = checkNotNull(installed.programOf(name)).specialize(emptyList(), emptyList())
        val data = MirDataType(tag.value, MirVariant(listOf(MirVariantConstructor(tag.child("tag").value, emptyList()))))
        fun candidate(first: MirDataType, slot: Int) =
            MirProgram(listOf(MirFunction(name.value, listOf(first, data), data, MirValue.Parameter(slot))))
        val actual = candidate(data, 1)
        val checked = CheckedMir.verifyErasure(entry, actual)
        assertSame(entry.function, checked.entry)
        assertSame(actual, checked.program)

        val wrongOperand = assertFailsWith<IllegalArgumentException> { CheckedMir.verifyErasure(entry, candidate(data, 0)) }
        assertContains(wrongOperand.message.orEmpty(), "changes the returned operand")

        val wrongSignature = assertFailsWith<IllegalArgumentException> { CheckedMir.verifyErasure(entry, candidate(MirDataType("m.Other"), 1)) }
        assertContains(wrongSignature.message.orEmpty(), "changes the type of runtime parameter 1")
    }

    @Test fun aSingleReturnDoesNotDetermineTheCallConvention() {
        val name = LName("m.flag")
        val bool = LymTerm.Const(CorePrelude.BOOL)
        val positive = CorePrelude.BOOL.child("true")
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(bool.name, type(0), listOf(
                UncheckedConstructor(positive, bool), UncheckedConstructor(CorePrelude.BOOL.child("false"), bool),
            )))
            publish(SirFunction(name, emptyList(), emptyList(), bool, SirValue.Constructor(bool.name, positive), 0),
                LymTerm.Const(positive))
        }
        val entry = checkNotNull(installed.programOf(name)).prepare()
        val ordinary = lowerToMir(entry).functions.single()
        val switched = MirProgram(listOf(MirFunction(ordinary.name, ordinary.parameterTypes, ordinary.returnType, ordinary.blocks)))
        assertEquals(ordinary.returnExpression, switched.functions.single().returnExpression)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, switched)
        }.message.orEmpty(), "changes the call convention")
    }

    @Test fun aWellTypedCallCannotCoalesceDistinctSpecializationsOrReorderLiterals() {
        val choose = LName("m.choose")
        val wrapper = LName("m.wrapper")
        val nat = LymTerm.Const(CorePrelude.NAT)
        val zero = nat.name.child("Zero")
        val next = nat.name.child("Succ")
        val tag = LymTerm.Const(LName("m.Tag"))
        val truth = LymTerm.Const(LName("m.Truth"))
        val proof = LymTerm.Const(truth.name.child("intro"))
        fun literal(value: Long) = SirValue.Natural(BigInteger.valueOf(value))
        fun invoke(type: LymTerm, first: LymTerm, second: LymTerm): LymTerm {
            val callee: LymTerm = LymTerm.Const(choose)
            return listOf(type, first, proof, second).fold(callee, LymTerm::App)
        }
        fun call(type: LymTerm, first: SirValue, second: SirValue): SirValue.Call {
            return SirValue.Call(choose, emptyList(), listOf(type), listOf(first, SirValue.Proof(proof), second))
        }
        val inner = call(nat, literal(7), literal(8))
        val outer = call(tag, inner, literal(9))
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(nat.name, type(0), listOf(
                UncheckedConstructor(zero, nat), UncheckedConstructor(next, LymTerm.Pi(nat, nat)),
            )))
            bindNaturalLiterals()
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(tag.name.child("tag"), tag))))
            inductive(UncheckedInductive(truth.name, prop(), listOf(UncheckedConstructor(proof.name, truth))))
            publish(SirFunction(choose, emptyList(), listOf(type(0), nat, truth, nat), nat, SirValue.Local(3), 1), bound(0))
            val call = invoke(nat, CorePrelude.natLiteral(literal(7).value), CorePrelude.natLiteral(literal(8).value))
            publish(SirFunction(wrapper, emptyList(), emptyList(), nat, outer, 0), invoke(tag, call, CorePrelude.natLiteral(literal(9).value)))
        }
        val entry = checkNotNull(installed.programOf(wrapper)).specialize(emptyList(), emptyList())
        val type = MirDataType(nat.name.value)
        fun value(number: Long) = MirValue.Natural(type, BigInteger.valueOf(number))
        fun candidate(innerTarget: Int, first: Long, second: Long): MirProgram {
            val select = MirFunction(choose.value, listOf(type, type), type, MirValue.Parameter(1))
            val nested = MirValue.Call(innerTarget, listOf(value(first), value(second)))
            val returned = MirValue.Call(1, listOf(nested, value(9)))
            return MirProgram(listOf(MirFunction(wrapper.value, emptyList(), type, returned), select, select))
        }
        val actual = candidate(2, 7, 8)
        assertSame(actual, CheckedMir.verifyErasure(entry, actual).program)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, candidate(1, 7, 8))
        }.message.orEmpty(), "changes a call specialization")
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, candidate(2, 8, 7))
        }.message.orEmpty(), "changes a natural literal")
    }

    @Test fun erasingAProofFieldPreservesTheOrderAndIdentityOfDataFields() {
        val selected = LName("m.selected")
        val tag = LymTerm.Const(LName("m.Tag"))
        val left = tag.name.child("left")
        val right = tag.name.child("right")
        val pair = LymTerm.Const(LName("m.Pair"))
        val intro = pair.name.child("intro")
        val truth = LymTerm.Const(LName("m.Truth"))
        val evidence = LymTerm.Const(truth.name.child("trivial"))
        val fieldTypes = listOf(tag, truth, tag)
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(left, tag), UncheckedConstructor(right, tag))))
            inductive(UncheckedInductive(truth.name, prop(), listOf(UncheckedConstructor(evidence.name, truth))))
            inductive(UncheckedRecordClass(pair.name, type(0),
                listOf(UncheckedConstructor(intro, fieldTypes.foldRight(pair as LymTerm, LymTerm::Pi))),
                listOf("left", "proof", "right")))
            val accessor = checkNotNull(queryRecordAccessor(pair.name.child("right")))
            val record = SirValue.Constructor(pair.name, intro, fields = listOf(
                SirValue.Constructor(tag.name, left), SirValue.Proof(evidence), SirValue.Constructor(tag.name, right),
            ))
            val returned = SirValue.Projection(accessor, emptyList(), emptyList(), record)
            val head: LymTerm = LymTerm.Const(intro)
            val instance = listOf(LymTerm.Const(left), evidence, LymTerm.Const(right)).fold(head, LymTerm::App)
            publish(SirFunction(selected, emptyList(), emptyList(), tag, returned, 0), LymTerm.App(LymTerm.Const(accessor.accessor), instance))
        }
        val entry = checkNotNull(installed.programOf(selected)).specialize(emptyList(), emptyList())
        val actual = lowerToMir(entry)
        val read = assertIs<MirValue.ReadField>(actual.functions.single().returnExpression)
        assertEquals(1, read.slot)
        val record = assertIs<MirValue.ConstructRecord>(read.receiver)
        assertEquals(listOf(left.value, right.value), record.fields.map { assertIs<MirValue.Constructor>(it).constructor.name })
        assertSame(actual, CheckedMir.verifyErasure(entry, actual).program)
        val type = MirDataType(tag.name.value, MirVariant(listOf(left, right).map { MirVariantConstructor(it.value, emptyList()) }))
        val wrongField = MirProgram(listOf(MirFunction(selected.value, emptyList(), type, read.copy(slot = 0))))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, wrongField)
        }.message.orEmpty(), "changes the selected record field")
    }

    @Test fun anIndexUsesTheExactOrdinaryOperandOrItsOwnClosedConstant() {
        val select = LName("m.readBound")
        val dynamic = LName("m.dynamic")
        val constant = LName("m.constant")
        val nat = LymTerm.Const(CorePrelude.NAT)
        val domains = listOf<LymTerm>(nat, nat)
        val two = CorePrelude.natLiteral(BigInteger.TWO)
        fun coreCall(index: LymTerm): LymTerm =
            listOf(index, bound(0), bound(1)).fold(LymTerm.Const(select) as LymTerm, LymTerm::App)
        fun wrapper(name: LName, index: LymTerm) = SirFunction(name, emptyList(), domains, nat,
            SirValue.Call(select, emptyList(), listOf(index), listOf(SirValue.Local(1), SirValue.Local(0))), 0)
        val installed = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(nat.name, type(0), listOf(
                UncheckedConstructor(nat.name.child("Zero"), nat),
                UncheckedConstructor(nat.name.child("Succ"), LymTerm.Pi(nat, nat)),
            )))
            bindNaturalLiterals()
            publish(SirFunction(select, emptyList(), listOf(nat) + domains, nat, SirValue.IndexUse(0, "n"), 1), bound(2))
            publish(wrapper(dynamic, bound(1)), coreCall(bound(1)))
            publish(wrapper(constant, two), coreCall(two))
        }
        val type = MirDataType(nat.name.value)
        val one = MirValue.Natural(type, BigInteger.ONE)
        val cases = listOf(
            Triple(dynamic, MirValue.Parameter(1), MirValue.Parameter(0)),
            Triple(constant, MirValue.Natural(type, BigInteger.TWO), one),
        )
        for ((name, value, changedValue) in cases) {
            val entry = checkNotNull(installed.programOf(name)).prepare()
            val candidate = lowerToMir(entry)
            val helper = candidate.functions[1]
            assertEquals(listOf(type, type), helper.ordinaryParameterTypes)
            assertEquals(value, helper.returnExpression)
            CheckedMir.verifyErasure(entry, candidate)
            val changed = MirFunction(helper.name, helper.ordinaryParameterTypes, helper.ordinaryReturnType, changedValue)
            assertContains(assertFailsWith<IllegalArgumentException> {
                CheckedMir.verifyErasure(entry, MirProgram(listOf(candidate.functions[0], changed)))
            }.message.orEmpty(), "index")
        }
    }

    @Test fun aComputedIndexUsesTheAlreadyEvaluatedOrdinaryArgument() {
        val read = LName("bound.read")
        val entryName = LName("bound.entry")
        val nat = LymTerm.Const(CorePrelude.NAT)
        val successor = nat.name.child("Succ")
        val successorTerm = LymTerm.App(LymTerm.Const(successor), bound(0))
        val successorValue = SirValue.Constructor(nat.name, successor, fields = listOf(SirValue.Local(0)))
        val installed = ModuleInstallation().install("bound") {
            inductive(UncheckedInductive(nat.name, type(0), listOf(
                UncheckedConstructor(nat.name.child("Zero"), nat), UncheckedConstructor(successor, LymTerm.Pi(nat, nat)),
            )))
            val loadIndex = SirValue.IndexUse(0, "n")
            publish(SirFunction(read, emptyList(), listOf(nat, nat, nat), nat, loadIndex, 1), bound(2))
            val call = SirValue.Call(read, emptyList(), listOf(successorTerm), listOf(SirValue.Local(0), successorValue))
            val term = listOf(successorTerm, bound(0), successorTerm).fold(LymTerm.Const(read) as LymTerm, LymTerm::App)
            publish(SirFunction(entryName, emptyList(), listOf(nat), nat, call, 0), term)
        }
        val entry = checkNotNull(installed.programOf(entryName)).prepare()
        val program = lowerToMir(entry)
        CheckedMir.verifyErasure(entry, program)

        val (outer, inner) = program.functions
        val type = MirDataType(nat.name.value)
        val call = assertIs<MirValue.Call>(outer.returnExpression)
        assertEquals(2, call.arguments.size)
        assertEquals(MirValue.Parameter(0), call.arguments.first())
        val computed = assertIs<MirValue.Constructor>(call.arguments.last())
        assertEquals(type, computed.type)
        assertEquals(MirConstructor(successor.value, listOf(type)), computed.constructor)
        assertEquals(listOf(MirValue.Parameter(0)), computed.fields)
        assertEquals(listOf(type, type), inner.ordinaryParameterTypes)
        assertEquals(MirValue.Parameter(1), inner.returnExpression)

        val wrongSlot = MirFunction(inner.name, inner.ordinaryParameterTypes, inner.ordinaryReturnType, MirValue.Parameter(0))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, MirProgram(listOf(outer, wrongSlot)))
        }.message.orEmpty(), "changes the supplied runtime index")
    }

    private fun InstallationTransaction.publish(sir: SirFunction, returned: LymTerm) {
        val domains = sir.parameterTypes
        val definition = UncheckedDeclaration(sir.name, domains.foldRight(sir.returnType, LymTerm::Pi),
            domains.foldRight(returned, LymTerm::Lam))
        program(sir, definition)
    }
}
