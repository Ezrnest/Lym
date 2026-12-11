package lymc.translation.validation

import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedRecordClass
import lymc.core.bound
import lymc.core.lccInductive
import lymc.core.lccTerm
import lymc.core.level
import lymc.core.weaken
import lymc.core.prop
import lymc.core.type
import lymc.erasure.lowerEffectLibraryToMir
import lymc.erasure.lowerEffectToMir
import lymc.installation.CheckedExecutable
import lymc.installation.ModuleInstallation
import lymc.installation.InstallationTransaction
import lymc.installation.RuntimeCallable
import lymc.installation.RuntimeDataType
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirCallable
import lymc.mir.MirEffectBinding
import lymc.mir.MirEffectBlock
import lymc.mir.MirEffectInstruction
import lymc.mir.MirEffectTerminator
import lymc.mir.MirEffectType
import lymc.mir.MirFunction
import lymc.mir.MirProgram
import lymc.mir.MirValue
import lymc.sir.EffectCore
import lymc.sir.EffectEvaluationObservation
import lymc.sir.EffectValueRefinement
import lymc.sir.EffectRequirement
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectCase
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectRegion
import lymc.sir.SirEffectTerminator
import lymc.sir.SirFunction
import lymc.sir.SirNormalEdge
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertSame

class CheckedEffectConstructionTest {
    @Test fun anObservedMatchChecksItsExactSubjectAndFieldsBeforeErasingEvidence() {
        val name = LName("fixture.observe")
        val take = LName("fixture.take")
        val pull = LName("fixture.Pull")
        val end = pull.child("end")
        val item = pull.child("item")
        val result = LymTerm.Const(pull)
        val bool = CorePrelude.boolType()
        fun install(subject: String = "evaluated", field: String = "value", argument: String = "first",
                    forgedWitness: Boolean = false, ignoresPacket: Boolean = false) = ModuleInstallation().install("fixture") {
            inductive(lccInductive(CorePrelude.BOOL.value, type(0)) {
                constructor(CorePrelude.BOOL.child("true").value, bool)
                constructor(CorePrelude.BOOL.child("false").value, bool)
            })
            val eqType = lccTerm { pi("A", sort(universe(0))) { pi("x", "A".v) { pi("y", "A".v) { prop } } } }
            inductive(lccInductive(CorePrelude.EQ.value, eqType, parameterCount = 1, universeParameters = listOf(0)) {
                constructor(CorePrelude.EQ_REFL.value,
                    pi("A", sort(universe(0))) { pi("x", "A".v) { eq("A".v, "x".v, "x".v, universe(0)) } })
            })
            inductive(lccInductive(pull.value, type(0)) {
                constructor(end.value, result)
                constructor(item.value, pi("value", bool) { pi("next", bool) { result } })
            })
            val subtype = EffectValueRefinement.family
            val subtypeType = lccTerm { pi("A", sort(universe(0))) { pi("P", pi("chosen", "A".v) { prop }) {
                sort(CoreLevel.Max(level(1), universe(0)))
            } } }
            val constructor = lccTerm { pi("A", sort(universe(0))) { pi("P", pi("chosen", "A".v) { prop }) {
                pi("chosen", "A".v) { pi("evidence", "P".v("chosen".v)) { const(subtype, universe(0))("A".v, "P".v) } }
            } } }
            inductive(UncheckedRecordClass(subtype, subtypeType, listOf(UncheckedConstructor(subtype.child("intro"), constructor)),
                listOf("value", "property"), universeParameters = listOf(0), parameterCount = 2))
            program(SirFunction(take, emptyList(), listOf(result), result, SirValue.Local(0), 0),
                UncheckedDeclaration(take, LymTerm.Pi(result, result), LymTerm.Lam(result, bound(0))))
            computationFixture()
            val done = lccTerm { const(EffectCore.done, level(0)) }
            val signature = lccTerm { pi("S", type(0)) { pi("E", type(0)) { pi("first", result) { pi("other", result) {
                const(EffectCore.computation, level(0))("S".v, "E".v, bool)
            } } } } }
            val body = lccTerm { lam("S", type(0)) { lam("E", type(0)) { lam("first", result) { lam("other", result) {
                val observation = EffectEvaluationObservation(result, const(take)(argument.v))
                val witness = if (!forgedWitness) observation.witness else LymTerm.Let(
                    CorePrelude.eqType(result, observation.initializer, observation.initializer), observation.witness, bound(0))
                val packed = const(subtype.child("intro"), level(1))(
                    result, observation.predicate, observation.initializer, witness)
                val continuation = lam("evaluated", result) { lam("receipt", observation.equality) {
                    val motive = lam("seen", result) { pi("proof", CorePrelude.eqType(result, subject.v, "seen".v)) {
                        const(EffectCore.computation, level(0))("S".v, "E".v, bool)
                    } }
                    val stopped = lam("proof", CorePrelude.eqType(result, subject.v, const(end))) {
                        done("S".v, "E".v, bool, const(CorePrelude.BOOL.child("false")))
                    }
                    val yielded = lam("value", bool) { lam("next", bool) {
                        lam("proof", CorePrelude.eqType(result, subject.v, const(item)("value".v, "next".v))) {
                            done("S".v, "E".v, bool, field.v)
                        }
                    } }
                    const(pull.child("rec"), level(2))(motive, stopped, yielded, subject.v, CorePrelude.eqRefl(result, subject.v))
                } }
                val operands = if (ignoresPacket) listOf(observation.initializer.weaken(1), observation.witness.weaken(1)) else observation.projections {
                    checkNotNull(queryRecordAccessor(it)).accessor
                }
                val next = LymTerm.Lam(observation.reply, operands.fold(continuation.weaken(1), LymTerm::App))
                val actual = done("S".v, "E".v, observation.reply, packed)
                const(EffectCore.bind, level(0))("S".v, "E".v, observation.reply, bool, actual, next)
            } } } } }
            fun branch(constructor: LName, fields: List<LymTerm>, value: SirValue) = SirEffectCase(constructor, fields,
                SirEffectRegion(listOf(SirEffectBlock(null, SirEffectTerminator.Return(value)))))
            val cases = listOf(branch(end, emptyList(), SirValue.Constructor(CorePrelude.BOOL, CorePrelude.BOOL.child("false"))),
                branch(item, listOf(bool, bool), SirValue.Local(EffectCore.ambientBinders + 4)))
            val evaluated = SirEffectTerminator.Evaluate(SirValue.Call(take, emptyList(), emptyList(),
                listOf(SirValue.Local(EffectCore.ambientBinders))), result, SirNormalEdge(1), observesResult = true)
            val match = SirEffectTerminator.Match(SirValue.Local(EffectCore.ambientBinders + 2), result, cases, observesSubject = true)
            val sir = SirEffectFunction(name, listOf(result, result), bool,
                listOf(SirEffectBlock(null, evaluated), SirEffectBlock(result, match)))
            effectProgram(sir, UncheckedDeclaration(name, signature, body), exported = true)
        }
        assertContains(assertFailsWith<CoreKernelException> { install(subject = "other") }.message.orEmpty(),
            "changes the SIR lexical operand")
        assertContains(assertFailsWith<CoreKernelException> { install(field = "next") }.message.orEmpty(),
            "changes the SIR lexical operand")
        assertContains(assertFailsWith<CoreKernelException> { install(argument = "other") }.message.orEmpty(),
            "pure call changes")
        assertContains(assertFailsWith<CoreKernelException> { install(forgedWitness = true) }.message.orEmpty(),
            "reflexive witness")
        assertContains(assertFailsWith<CoreKernelException> { install(ignoresPacket = true) }.message.orEmpty(),
            "changes the carried unpacking order")
        val source = checkNotNull(install().effectExecutionEntryOf(name))
        val candidate = lowerEffectToMir(source)
        val entry = CheckedEffectMir.verifyErasure(source, candidate).entry
        val first = entry.blocks.first()
        assertIs<MirValue.Call>(assertIs<MirEffectInstruction.Bind>(first.instructions.single()).value)
        val match = assertIs<MirEffectTerminator.Match>(first.terminator)
        val branch = entry.blocks.single { it.id == match.cases[1].target }
        assertEquals(2, branch.parameters.size)
        fun change(block: MirEffectBlock, replacement: MirEffectTerminator) = MirProgram(listOf(MirFunction(entry.name,
            entry.parameterTypes, entry.returnType, entry.blocks.map {
                if (it.id == block.id) MirEffectBlock(it.id, it.parameters, it.instructions, replacement) else it
            })) + candidate.functions.drop(1))
        val other = MirEffectTerminator.Match(match.subjectType, MirValue.BlockLocal(first.parameters[1].slot), match.cases, match.join)
        val next = MirEffectTerminator.Return(MirValue.BlockLocal(branch.parameters[1].slot))
        val wrongSubject = change(first, other)
        val wrongField = change(branch, next)
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(source, wrongSubject) }.message.orEmpty(),
            "changed constructor match operand")
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(source, wrongField) }.message.orEmpty(),
            "changed return operand")
    }

    @Test fun libraryWorkerErasesItsStaticPremiseButCannotBecomeAnApplicationEntry() {
        val name = LName("fixture.guarded")
        val truth = LName("fixture.Truth")
        val bool = CorePrelude.boolType()
        val sir = SirEffectFunction(name, listOf(bool), bool, listOf(
            SirEffectBlock(null, SirEffectTerminator.Return(SirValue.Local(EffectCore.ambientBinders))),
        ), requirements = listOf(EffectRequirement("valid", LymTerm.Const(truth))))
        val module = ModuleInstallation().install("fixture") {
            inductive(lccInductive(CorePrelude.BOOL.value, type(0)) {
                constructor(CorePrelude.BOOL.child("true").value, bool)
                constructor(CorePrelude.BOOL.child("false").value, bool)
            })
            inductive(lccInductive(truth.value, prop()) { constructor(truth.child("intro").value, const(truth)) })
            computationFixture()
            val signature = lccTerm { pi("S", type(0)) { pi("E", type(0)) {
                pi("flag", bool) { pi("valid", const(truth)) {
                    const(EffectCore.computation, level(0))("S".v, "E".v, bool)
                } }
            } } }
            val body = lccTerm { lam("S", type(0)) { lam("E", type(0)) {
                lam("flag", bool) { lam("valid", const(truth)) {
                    const(EffectCore.done, level(0))("S".v, "E".v, bool, "flag".v)
                } }
            } } }
            effectProgram(sir, UncheckedDeclaration(name, signature, body), exported = true)
        }
        val source = assertIs<CheckedExecutable.Effect>(module.libraryExecutablesOf(listOf(name)).getValue(name)).entry
        val program = lowerEffectLibraryToMir(source)
        val entry = CheckedEffectMir.verifyLibraryErasure(source, program).entry
        assertEquals(listOf(MirEffectType.Data(MirBuiltinScalars.booleanType)), entry.parameterTypes)
        assertEquals(MirEffectTerminator.Return(MirValue.BlockLocal(0)), entry.blocks.single().terminator)
        assertFailsWith<CoreKernelException> { module.effectExecutionEntryOf(name) }
        assertContains(assertFailsWith<IllegalArgumentException> { lowerEffectToMir(source) }.message.orEmpty(),
            "static preconditions")
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(source, program) }.message.orEmpty(),
            "static preconditions")
    }

    @Test fun erasesAnInterleavedProofAndRejectsSwappedDataFields() {
        val name = LName("fixture.finish")
        val bool = CorePrelude.boolType()
        val yes = CorePrelude.BOOL.child("true")
        val no = CorePrelude.BOOL.child("false")
        val truth = LName("fixture.Truth")
        val witness = truth.child("intro")
        val record = LName("fixture.Record")
        val intro = record.child("intro")
        val recordType = LymTerm.Const(record)
        val value = SirValue.Constructor(record, intro, fields = listOf(
            SirValue.Constructor(CorePrelude.BOOL, yes),
            SirValue.Proof(LymTerm.Const(witness)),
            SirValue.Constructor(CorePrelude.BOOL, no),
        ))
        val returned = SirEffectTerminator.Return(value)
        val sir = SirEffectFunction(name, emptyList(), recordType, listOf(SirEffectBlock(null, returned)))
        val installed = ModuleInstallation().install("fixture") {
            inductive(lccInductive(CorePrelude.BOOL.value, type(0)) {
                constructor(yes.value, bool)
                constructor(no.value, bool)
            })
            inductive(lccInductive(truth.value, prop()) { constructor(witness.value, const(truth)) })
            inductive(UncheckedRecordClass(record, type(0), listOf(UncheckedConstructor(intro,
                listOf(bool, LymTerm.Const(truth), bool).foldRight(recordType as LymTerm, LymTerm::Pi))),
                listOf("left", "proof", "right")))
            computationFixture()
            val signature = lccTerm { pi("S", type(0)) { pi("E", type(0)) {
                const(EffectCore.computation, level(0))("S".v, "E".v, const(record))
            } } }
            val body = lccTerm { lam("S", type(0)) { lam("E", type(0)) {
                val result = const(intro)(const(yes), const(witness), const(no))
                const(EffectCore.done, level(0))("S".v, "E".v, const(record), result)
            } } }
            effectProgram(sir, UncheckedDeclaration(name, signature, body), exported = true)
        }
        val source = checkNotNull(installed.effectExecutionEntryOf(name))
        val construction = checkNotNull(source.constructionOf(returned, value))
        assertEquals(listOf(0, 2), construction.constructor.fields.map { it.sourceIndex })
        val program = lowerEffectToMir(source)
        val entry = program.functions.single()
        val block = entry.blocks.single()
        val actual = assertIs<MirValue.ConstructRecord>(assertIs<MirEffectTerminator.Return>(block.terminator).value)
        assertEquals(listOf(MirBuiltinScalars.trueConstructor, MirBuiltinScalars.falseConstructor),
            actual.fields.map { assertIs<MirValue.Constructor>(it).constructor.name })
        assertSame(program, CheckedEffectMir.verifyErasure(source, program).program)

        val swapped = MirValue.ConstructRecord(actual.type, actual.fields.reversed())
        val changedBlock = MirEffectBlock(block.id, block.parameters, block.instructions, MirEffectTerminator.Return(swapped))
        val changed = MirProgram(listOf(MirFunction(entry.name, entry.parameterTypes, entry.returnType, listOf(changedBlock))))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedEffectMir.verifyErasure(source, changed)
        }.message.orEmpty(), "changed return operand")
    }

    @Test fun projectsTheCheckedFieldFromTheActualReceiver() {
        val name = LName("fixture.selectField")
        val bool = CorePrelude.boolType()
        val truth = LName("fixture.Truth")
        val record = LName("fixture.Record")
        val recordType = LymTerm.Const(record)
        fun install(coreField: String, coreReceiver: String) = ModuleInstallation().install("fixture") {
            inductive(lccInductive(CorePrelude.BOOL.value, type(0)) {
                constructor(CorePrelude.BOOL.child("true").value, bool)
                constructor(CorePrelude.BOOL.child("false").value, bool)
            })
            inductive(lccInductive(truth.value, prop()) { constructor(truth.child("intro").value, const(truth)) })
            inductive(UncheckedRecordClass(record, type(0), listOf(UncheckedConstructor(record.child("intro"),
                listOf(bool, LymTerm.Const(truth), bool).foldRight(recordType as LymTerm, LymTerm::Pi))),
                listOf("left", "proof", "right")))
            computationFixture()
            val field = checkNotNull(queryRecordAccessor(record.child("right")))
            val actualAccessor = checkNotNull(queryRecordAccessor(record.child(coreField)))
            val projection = SirValue.Projection(field, emptyList(), emptyList(), SirValue.Local(EffectCore.ambientBinders))
            val sir = SirEffectFunction(name, listOf(recordType, recordType), bool, listOf(
                SirEffectBlock(null, SirEffectTerminator.Evaluate(projection, bool, SirNormalEdge(1))),
                SirEffectBlock(bool, SirEffectTerminator.Return(SirValue.Local(EffectCore.ambientBinders + 2))),
            ))
            val signature = lccTerm { pi("S", type(0)) { pi("E", type(0)) { pi("first", recordType) { pi("second", recordType) {
                const(EffectCore.computation, level(0))("S".v, "E".v, bool)
            } } } } }
            val body = lccTerm { lam("S", type(0)) { lam("E", type(0)) { lam("first", recordType) { lam("second", recordType) {
                val done = const(EffectCore.done, level(0))
                val projection = done("S".v, "E".v, bool, const(actualAccessor.accessor)(coreReceiver.v))
                val finish = lam("result", bool) { done("S".v, "E".v, bool, "result".v) }
                const(EffectCore.bind, level(0))("S".v, "E".v, bool, bool, projection, finish)
            } } } } }
            effectProgram(sir, UncheckedDeclaration(name, signature, body), exported = true)
        }
        assertContains(assertFailsWith<CoreKernelException> { install("left", "first") }.message.orEmpty(), "different SIR target")
        assertContains(assertFailsWith<CoreKernelException> { install("right", "second") }.message.orEmpty(),
            "record projection changes its checked local receiver")
        val source = checkNotNull(install("right", "first").effectExecutionEntryOf(name))
        val program = lowerEffectToMir(source)
        val entry = CheckedEffectMir.verifyErasure(source, program).entry
        val block = entry.blocks.single()
        val binding = assertIs<MirEffectInstruction.Bind>(block.instructions.single())
        val projection = assertIs<MirValue.ReadField>(binding.value)
        assertEquals(1, projection.slot)
        assertEquals(MirValue.BlockLocal(0), projection.receiver)

        val changed = MirEffectBlock(block.id, block.parameters,
            listOf(MirEffectInstruction.Bind(binding.target, MirValue.ReadField(projection.receiverType, 0, projection.receiver))),
            block.terminator)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedEffectMir.verifyErasure(source, MirProgram(listOf(MirFunction(entry.name, entry.parameterTypes,
                entry.returnType, listOf(changed)))))
        }.message.orEmpty(), "changed checked value binding")
    }

    @Test fun unitApplicationsAreOrderedAndHaveNoRuntimeReply() {
        val name = LName("fixture.finish")
        val produce = LName("fixture.produce")
        val consume = LName("fixture.consume")
        val bool = CorePrelude.boolType()
        val unit = LymTerm.Const(CorePrelude.UNIT)
        val singleton = CorePrelude.UNIT.child("unit")
        val callable = LymTerm.Pi(bool, unit)
        val left = SirValue.Local(EffectCore.ambientBinders)
        val right = SirValue.Local(EffectCore.ambientBinders + 1)
        fun call(target: LName, argument: SirValue) = SirValue.Call(target, emptyList(), emptyList(), listOf(argument))
        val apply = SirEffectTerminator.Evaluate(SirValue.Apply(SirValue.Local(EffectCore.ambientBinders + 2), listOf(left)),
            unit, SirNormalEdge(3))
        val sir = SirEffectFunction(name, listOf(bool, bool), unit, listOf(
            SirEffectBlock(null, SirEffectTerminator.Evaluate(call(produce, left), callable, SirNormalEdge(1))),
            SirEffectBlock(callable, SirEffectTerminator.Evaluate(call(produce, right), callable, SirNormalEdge(2))),
            SirEffectBlock(callable, apply),
            SirEffectBlock(unit, SirEffectTerminator.Evaluate(call(consume, right), unit, SirNormalEdge(4))),
            SirEffectBlock(unit, SirEffectTerminator.ReturnUnit),
        ))
        val module = ModuleInstallation().install("fixture") {
            inductive(lccInductive(CorePrelude.BOOL.value, type(0)) {
                constructor(CorePrelude.BOOL.child("true").value, bool)
                constructor(CorePrelude.BOOL.child("false").value, bool)
            })
            inductive(lccInductive(unit.name.value, type(0)) { constructor(singleton.value, unit) })
            computationFixture()
            program(SirFunction(consume, emptyList(), listOf(bool), unit, SirValue.Constructor(unit.name, singleton), 0),
                UncheckedDeclaration(consume, callable, LymTerm.Lam(bool, LymTerm.Const(singleton))))
            program(SirFunction(produce, emptyList(), listOf(bool), callable,
                SirValue.Lambda(listOf(bool), call(consume, SirValue.Local(0))), 0),
                UncheckedDeclaration(produce, LymTerm.Pi(bool, callable),
                    LymTerm.Lam(bool, LymTerm.Lam(bool, LymTerm.App(LymTerm.Const(consume), bound(1))))))

            val signature = lccTerm { pi("S", type(0)) { pi("E", type(0)) { pi("left", bool) { pi("right", bool) {
                const(EffectCore.computation, level(0))("S".v, "E".v, unit)
            } } } } }
            val body = lccTerm { lam("S", type(0)) { lam("E", type(0)) { lam("left", bool) { lam("right", bool) {
                val done = const(EffectCore.done, level(0))
                val bind = const(EffectCore.bind, level(0))
                val afterFirst = lam("first", callable) {
                    val afterSecond = lam("second", callable) {
                        val named = lam("applied", unit) {
                            val returned = lam("ignored", unit) { done("S".v, "E".v, unit, const(singleton)) }
                            bind("S".v, "E".v, unit, unit, done("S".v, "E".v, unit, const(consume)("right".v)), returned)
                        }
                        bind("S".v, "E".v, unit, unit, done("S".v, "E".v, unit, "first".v("left".v)), named)
                    }
                    bind("S".v, "E".v, callable, unit, done("S".v, "E".v, callable, const(produce)("right".v)), afterSecond)
                }
                bind("S".v, "E".v, callable, unit, done("S".v, "E".v, callable, const(produce)("left".v)), afterFirst)
            } } } } }
            effectProgram(sir, UncheckedDeclaration(name, signature, body), exported = true)
        }
        val source = checkNotNull(module.effectExecutionEntryOf(name))
        assertEquals(RuntimeDataType(CorePrelude.UNIT), source.applicationOf(apply)?.result)
        val program = lowerEffectToMir(source)
        val entry = program.functions.first()
        val block = entry.blocks.single()
        val (first, second, evaluation, named) = block.instructions
        val firstBinding = assertIs<MirEffectInstruction.Bind>(first)
        val firstSlot = firstBinding.target.slot
        val secondSlot = assertIs<MirEffectInstruction.Bind>(second).target.slot
        val applied = assertIs<MirValue.Invoke>(assertIs<MirEffectInstruction.Evaluate>(evaluation).value)
        assertEquals(MirValue.BlockLocal(firstSlot), applied.function)
        assertIs<MirValue.Call>(assertIs<MirEffectInstruction.Evaluate>(named).value)
        assertEquals(MirEffectTerminator.ReturnUnit, block.terminator)
        assertSame(program, CheckedEffectMir.verifyErasure(source, program).program)

        fun candidate(instructions: List<MirEffectInstruction>) = MirProgram(listOf(MirFunction(entry.name,
            entry.parameterTypes, entry.returnType, listOf(MirEffectBlock(block.id, block.parameters, instructions, block.terminator)))) +
            program.functions.drop(1))
        val changed = MirEffectInstruction.Evaluate(MirValue.Invoke(applied.type, applied.steps,
            MirValue.BlockLocal(secondSlot), applied.arguments))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedEffectMir.verifyErasure(source, candidate(listOf(first, second, changed, named)))
        }.message.orEmpty(), "changed callable operand")
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedEffectMir.verifyErasure(source, candidate(listOf(first, second, named)))
        }.message.orEmpty(), "changed callable application")
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedEffectMir.verifyErasure(source, candidate(listOf(first, second, evaluation)))
        }.message.orEmpty(), "missing pure call")
        assertFailsWith<IllegalArgumentException> {
            val direct = assertIs<MirValue.Call>(firstBinding.value)
            val wronglyRegistered = MirEffectInstruction.Call(firstBinding.target, direct.target, direct.arguments)
            candidate(listOf(wronglyRegistered, second, evaluation, named))
        }
        val invented = MirEffectInstruction.Bind(MirEffectBinding(secondSlot + 1, MirEffectType.Data(MirBuiltinScalars.unitType)), applied)
        val retainedReply = candidate(listOf(first, second, invented, named))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedEffectMir.verifyErasure(source, retainedReply)
        }.message.orEmpty(), "changed callable application reply type")
    }

    @Test fun callableNormalRepliesKeepTheSelectedFunction() {
        val name = LName("fixture.select")
        val bool = CorePrelude.boolType()
        val callable = LymTerm.Pi(bool, bool)
        val firstParameter = EffectCore.ambientBinders
        fun arm(slot: Int) = SirEffectRegion(listOf(SirEffectBlock(null, SirEffectTerminator.Return(SirValue.Local(slot)))))
        val branch = SirEffectTerminator.Branch(SirValue.Local(firstParameter), callable,
            arm(firstParameter + 1), arm(firstParameter + 2), SirNormalEdge(1))
        val sir = SirEffectFunction(name, listOf(bool, callable, callable), callable, listOf(
            SirEffectBlock(null, branch),
            SirEffectBlock(callable, SirEffectTerminator.Return(SirValue.Local(firstParameter + 3))),
        ))
        val module = ModuleInstallation().install("fixture") {
            inductive(lccInductive(CorePrelude.BOOL.value, type(0)) {
                constructor(CorePrelude.BOOL.child("true").value, bool)
                constructor(CorePrelude.BOOL.child("false").value, bool)
            })
            computationFixture()
            val signature = lccTerm { pi("S", type(0)) { pi("E", type(0)) {
                pi("choose", bool) { pi("left", callable) { pi("right", callable) {
                    const(EffectCore.computation, level(0))("S".v, "E".v, callable)
                } } }
            } } }
            val body = lccTerm { lam("S", type(0)) { lam("E", type(0)) {
                lam("choose", bool) { lam("left", callable) { lam("right", callable) {
                    val done = const(EffectCore.done, level(0))
                    val motive = lam("guard", bool) { const(EffectCore.computation, level(0))("S".v, "E".v, callable) }
                    val chosen = const(CorePrelude.BOOL.child("rec"), level(2))(motive,
                        done("S".v, "E".v, callable, "left".v), done("S".v, "E".v, callable, "right".v), "choose".v)
                    val next = lam("result", callable) { done("S".v, "E".v, callable, "result".v) }
                    const(EffectCore.bind, level(0))("S".v, "E".v, callable, callable, chosen, next)
                } } }
            } } }
            effectProgram(sir, UncheckedDeclaration(name, signature, body), exported = true)
        }
        val source = checkNotNull(module.effectExecutionEntryOf(name))
        val runtimeBool = RuntimeDataType(CorePrelude.BOOL)
        val runtimeCallable = RuntimeCallable(runtimeBool, runtimeBool)
        assertEquals(runtimeCallable, source.runtimeReturnType())
        assertEquals(runtimeCallable, source.runtimeReplyTypeOf(branch))
        val program = lowerEffectToMir(source)
        val entry = program.functions.single()
        val physicalType = MirCallable(MirBuiltinScalars.booleanType, MirBuiltinScalars.booleanType)
        assertEquals(physicalType, entry.returnType)
        val branchMir = assertIs<MirEffectTerminator.Branch>(entry.blocks.first().terminator)
        val join = entry.blocks.single { it.id == branchMir.join }
        val target = join.parameters.single()
        assertEquals(MirEffectType.Callable(physicalType), target.type)
        assertEquals(MirEffectTerminator.Return(MirValue.BlockLocal(target.slot)), join.terminator)
        assertSame(program, CheckedEffectMir.verifyErasure(source, program).program)

        val blocks = entry.blocks.map { block ->
            if (block.id != branchMir.whenTrue) block else MirEffectBlock(block.id, block.parameters, block.instructions,
                MirEffectTerminator.Jump(join.id, listOf(MirValue.BlockLocal(2))))
        }
        val changed = MirProgram(listOf(MirFunction(entry.name, entry.parameterTypes, entry.returnType, blocks)))
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(source, changed) }.message.orEmpty(),
            "changed arm exit operand")
    }
}

internal fun InstallationTransaction.computationFixture() {
    // These workers never raise, so only the public bound's type is needed.
    inductive(lccInductive("lym.core.RuntimeException", type(0)) {})
    val universe = CoreLevel.Param(0)
    val sort = type(universe)
    val family = lccTerm { pi("S", type(0)) { pi("E", type(0)) { pi("A", sort) { type(CoreLevel.Succ(universe)) } } } }
    inductive(lccInductive(EffectCore.computation.value, family, parameterCount = 2, universeParameters = listOf(universe.id)) {
        val computation = const(EffectCore.computation, universe)
        constructor(EffectCore.done.value, pi("S", type(0)) { pi("E", type(0)) { pi("A", sort) {
            pi("value", "A".v) { computation("S".v, "E".v, "A".v) }
        } } })
        constructor(EffectCore.bind.value, pi("S", type(0)) { pi("E", type(0)) { pi("X", sort) { pi("A", sort) {
            pi("first", computation("S".v, "E".v, "X".v)) {
                val next = pi("reply", "X".v) { computation("S".v, "E".v, "A".v) }
                pi("next", next) { computation("S".v, "E".v, "A".v) }
            }
        } } } })
    })
}
