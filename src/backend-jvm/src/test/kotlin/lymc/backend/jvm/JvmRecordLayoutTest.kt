package lymc.backend.jvm

import java.lang.reflect.InvocationTargetException
import java.math.BigInteger
import java.net.URLClassLoader
import java.nio.file.Path
import lymc.backend.jvm.application.GeneratedJvmApplication
import lymc.backend.jvm.application.CompiledJvmApplication
import lymc.backend.jvm.application.defaultJvmTarget
import lymc.backend.jvm.ir.JvmDataLayout
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmTargetConfig
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.canonicalValueLayout
import lymc.backend.jvm.validation.CheckedJvmCommandLine
import lymc.backend.jvm.ir.JvmCommandResult
import lymc.backend.jvm.lowering.lowerJvmCommandResult
import lymc.backend.jvm.validation.CheckedJvmReturn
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
import lymc.erasure.lowerToMir
import lymc.installation.ModuleInstallation
import lymc.installation.InstallationTransaction
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirCallable
import lymc.mir.MirConstructor
import lymc.mir.MirDataType
import lymc.mir.MirFunction
import lymc.mir.MirProgram
import lymc.mir.MirRecord
import lymc.mir.MirTypeParameter
import lymc.mir.MirValue
import lymc.sir.SirCase
import lymc.sir.SirFunction
import lymc.sir.SirValue
import lymc.translation.validation.CheckedMir
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class JvmRecordLayoutTest {
    @TempDir lateinit var directory: Path

    private val nat = LymTerm.Const(CorePrelude.NAT)
    private val size = LymTerm.Const(CorePrelude.SIZE)
    private val sizeIntro = size.name.child("intro")
    private val mirNat = MirDataType(nat.name.value)
    private val mirSize = MirDataType(size.name.value, MirRecord(MirConstructor(sizeIntro.value, listOf(mirNat))))

    @Test fun aSingleGenericPayloadCannotAcquireAnExtraSlotOrASpecializedCarrier() {
        val type = MirDataType("fixture.Box", MirRecord(MirConstructor("fixture.Box.intro", listOf(MirTypeParameter(0)))))
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val payload = assertIs<JvmDataLayout.SingleField>(config.canonicalValueLayout(type))
        assertEquals(JvmValueType.Erased, payload.type)
        val two = listOf(JvmValueType.Erased, JvmValueType.Erased)
        for (invalid in listOf(
            JvmDataLayout.Product(JvmValueType.Product(two), two),
            JvmDataLayout.SingleField(JvmValueType.Scalar.BOOLEAN, payload.field),
        )) {
            val wrong = JvmTargetConfig(config.method, config.layouts + (type to invalid))
            val failure = assertFailsWith<IllegalArgumentException> { wrong.canonicalValueLayout(type) }
            assertContains(failure.message.orEmpty(), "JVM record layout changes")
        }
    }

    @Test fun anInstantiatedFieldCannotReplaceItsDeclaredStorageCarrier() {
        val flag = MirBuiltinScalars.booleanType
        val parameter = MirTypeParameter(0)
        val field = MirCallable(flag, flag)
        val record = MirRecord(MirConstructor("fixture.Methods.mk", listOf(field)),
            listOf(MirCallable(parameter, parameter)))
        val type = MirDataType("fixture.Methods", record)
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val specialized = JvmDataLayout.SingleField(config.layoutOf(field).type)
        val wrong = JvmTargetConfig(config.method, config.layouts + (type to specialized))
        val failure = assertFailsWith<IllegalArgumentException> { wrong.canonicalValueLayout(type) }
        assertContains(failure.message.orEmpty(), "changes the declared field storage")
    }

    @Test fun nestedCallableStorageDoesNotPermitSpecializingTheAdjacentOperand() {
        val flag = MirBuiltinScalars.booleanType
        val parameter = MirTypeParameter(0)
        val operation = MirCallable(parameter, parameter)
        fun parent(method: MirCallable) = MirDataType("fixture.Parent",
            MirRecord(MirConstructor("fixture.Parent.mk", listOf(method)), listOf(operation)))
        val dictionary = MirDataType("fixture.Child", MirRecord(
            MirConstructor("fixture.Child.mk", listOf(parent(MirCallable(flag, flag)), flag)),
            listOf(parent(operation), parameter)))
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val layout = assertIs<JvmDataLayout.Product>(config.canonicalValueLayout(dictionary))
        assertEquals(JvmValueType.Scalar.BOOLEAN, layout.fields.last())
        assertEquals(JvmValueType.Erased, layout.storageFields.last())
        val specialized = JvmDataLayout.Product(
            JvmValueType.Product(listOf(layout.storageFields.first(), JvmValueType.Scalar.BOOLEAN)), layout.fields)
        val changed = JvmTargetConfig(config.method, config.layouts + (dictionary to specialized))
        val failure = assertFailsWith<IllegalArgumentException> { changed.canonicalValueLayout(dictionary) }
        assertContains(failure.message.orEmpty(), "changes the declared field storage")
    }

    @Test fun aGhostFieldHasNoJvmSlotOrCapacityCheck() {
        val record = LymTerm.Const(LName("fixture.Stamped"))
        val intro = record.name.child("intro")
        val entry = LName("fixture.main")
        val seven = BigInteger.valueOf(7)
        val stamp = LymTerm.App(LymTerm.Const(sizeIntro), CorePrelude.natLiteral(BigInteger.ONE.shiftLeft(100)))
        val module = ModuleInstallation().install("fixture") {
            sizes()
            inductive(UncheckedRecordClass(record.name, type(0),
                listOf(UncheckedConstructor(intro, LymTerm.Pi(size, LymTerm.Pi(nat, record)))), listOf("stamp", "value")),
                ghostParameters = mapOf(intro to setOf(0)))
            val accessor = checkNotNull(queryRecordAccessor(record.name.child("value")))
            val value = SirValue.Constructor(record.name, intro, fields = listOf(SirValue.Ghost(stamp), SirValue.Natural(seven)))
            val read = SirValue.Projection(accessor, emptyList(), emptyList(), value)
            publish(SirFunction(entry, emptyList(), emptyList(), nat, read, 0),
                lccTerm { const(accessor.accessor)(const(intro)(stamp, CorePrelude.natLiteral(seven))) })
        }
        val checkedEntry = checkNotNull(module.programOf(entry)).prepare()
        val layout = MirDataType(record.name.value, MirRecord(MirConstructor(intro.value, listOf(mirNat))))
        val constructed = MirValue.ConstructRecord(layout, listOf(MirValue.Natural(mirNat, seven)))
        val program = MirProgram(listOf(MirFunction(entry.value, emptyList(), mirNat, MirValue.ReadField(layout, 0, constructed))))
        val checked = CheckedMir.verifyErasure(checkedEntry, program)
        withEntry(generateJvmFixture(checked).compile()) { owner ->
            assertEquals(seven, owner.fixtureWorker().invoke(null))
        }
    }

    @Test fun anIndexedSingleFieldRecordUsesThePrimitiveSizeCarrier() {
        val index = LName("fixture.Index")
        val intro = index.child("intro")
        val witness = LName("fixture.Witness")
        val witnessIntro = witness.child("at")
        val select = LName("fixture.select")
        val entry = LName("fixture.main")
        val zero = CorePrelude.natLiteral(BigInteger.ZERO)
        val indexValue = LymTerm.App(LymTerm.Const(sizeIntro), zero)
        val upper = BigInteger.ONE.shiftLeft(100)
        val upperValue = LymTerm.App(LymTerm.Const(sizeIntro), CorePrelude.natLiteral(upper))
        val proof = LymTerm.App(LymTerm.Const(witnessIntro), CorePrelude.natLiteral(upper - BigInteger.ONE))
        val mirIndex = MirDataType(index.value, MirRecord(MirConstructor(intro.value, listOf(mirSize))))
        val installed = ModuleInstallation().install("fixture") {
            sizes()
            inductive(UncheckedInductive(witness, LymTerm.Pi(size, LymTerm.Pi(size, prop())), listOf(
                UncheckedConstructor(witnessIntro, lccTerm { pi("n", nat) {
                    const(witness)(const(sizeIntro)(const(nat.name.child("Succ"))("n".v)), indexValue)
                } }),
            )))
            val indexType = lccTerm { pi("n", size) { pi("value", size) {
                pi("valid", const(witness)("n".v, "value".v)) { const(index)("n".v) }
            } } }
            inductive(UncheckedRecordClass(index, LymTerm.Pi(size, type(0)), listOf(UncheckedConstructor(intro, indexType)),
                listOf("value", "valid"), parameterCount = 1))
            val accessor = checkNotNull(queryRecordAccessor(index.child("value")))
            val domains = listOf(size, LymTerm.App(LymTerm.Const(index), bound(0)))
            val returned = SirValue.Projection(accessor, emptyList(), listOf(bound(1)), SirValue.Local(1))
            publish(SirFunction(select, emptyList(), domains, size, returned, 1), lccTerm { const(accessor.accessor)(bound(1), bound(0)) })

            val sizeConstructed = SirValue.Constructor(size.name, sizeIntro, fields = listOf(SirValue.Natural(BigInteger.ZERO)))
            val data = SirValue.Constructor(index, intro, genericArguments = listOf(upperValue), fields = listOf(sizeConstructed, SirValue.Proof(proof)))
            val invocation = SirValue.Call(select, emptyList(), listOf(upperValue), listOf(data))
            publish(SirFunction(entry, emptyList(), emptyList(), size, invocation, 0),
                lccTerm { const(select)(upperValue, const(intro)(upperValue, indexValue, proof)) })
        }
        val checkedEntry = checkNotNull(installed.programOf(entry)).specialize(emptyList(), emptyList())
        val actualSize = MirValue.ConstructRecord(mirSize, listOf(MirValue.Natural(mirNat, BigInteger.ZERO)))
        val argument = MirValue.ConstructRecord(mirIndex, listOf(actualSize))
        val input = CheckedMir.verifyErasure(checkedEntry, MirProgram(listOf(
            MirFunction(entry.value, emptyList(), mirSize, MirValue.Call(1, listOf(argument))),
            MirFunction(select.value, listOf(mirIndex), mirSize, MirValue.ReadField(mirIndex, 0, MirValue.Parameter(0))),
        )))
        withEntry(generateJvmFixture(input).compile()) { owner ->
            val helper = owner.getDeclaredMethod("lymEntry_lym_1", Int::class.javaPrimitiveType)
            assertEquals(Int::class.javaPrimitiveType, helper.returnType)
            assertEquals(0, owner.fixtureWorker().invoke(null))
        }
        val indexedEntry = checkNotNull(installed.programOf(select)).specialize(emptyList(), listOf(upperValue))
        val publicIndex = CheckedMir.verifyErasure(indexedEntry, MirProgram(listOf(input.program.functions[1])))
        assertContains(assertFailsWith<IllegalArgumentException> {
            GeneratedJvmApplication.generate(publicIndex)
        }.message.orEmpty(), "must take no arguments or a single List<String>")
    }

    @Test fun localRecordsPreserveRetainedFieldOrderAndStrictEvaluation() {
        val record = LName("fixture.Record")
        val recordType = LymTerm.Const(record)
        val intro = record.child("intro")
        val build = LName("fixture.build")
        val entry = LName("fixture.main")
        val stamp = LymTerm.App(LymTerm.Const(sizeIntro), CorePrelude.natLiteral(BigInteger.ONE.shiftLeft(100)))
        val installed = ModuleInstallation().install("fixture") {
            sizes()
            inductive(UncheckedRecordClass(record, type(0),
                listOf(UncheckedConstructor(intro, listOf(size, size, size).foldRight(recordType, LymTerm::Pi))),
                listOf("left", "stamp", "right")), ghostParameters = mapOf(intro to setOf(1)))
            val right = checkNotNull(queryRecordAccessor(record.child("right")))
            val toNat = checkNotNull(queryRecordAccessor(size.name.child("toNat")))
            fun sized(value: SirValue) = SirValue.Constructor(size.name, sizeIntro, fields = listOf(value))
            fun construct(left: SirValue, rightField: SirValue) =
                SirValue.Constructor(record, intro, fields = listOf(left, SirValue.Ghost(stamp), rightField))
            fun readRight(value: SirValue) = SirValue.Projection(right, emptyList(), emptyList(), value)
            publish(SirFunction(build, emptyList(), listOf(nat, nat), recordType,
                construct(sized(SirValue.Local(0)), sized(SirValue.Local(1))), 0),
                lccTerm { const(intro)(const(sizeIntro)(bound(1)), stamp, const(sizeIntro)(bound(0))) })

            val subject = SirValue.Call(build, emptyList(), emptyList(), listOf(SirValue.Local(0), SirValue.Local(1)))
            val swapped = construct(readRight(SirValue.MatchedValue(0)), SirValue.Local(2))
            val selected = SirValue.Projection(toNat, emptyList(), emptyList(), readRight(swapped))
            val motive = LymTerm.Lam(recordType, nat)
            val levels = listOf(level(1))
            val returned = SirValue.Match(record, levels, emptyList(), emptyList(), motive, subject,
                listOf(SirCase(intro, listOf(size, size, size), selected)))
            val branch = lccTerm {
                val original = const(intro)(bound(2), bound(1), bound(0))
                val result = const(intro)(const(right.accessor)(original), stamp, bound(2))
                const(toNat.accessor)(const(right.accessor)(result))
            }
            val recursor = checkNotNull(environment.lookupInductive(record)).recursor.recursorName
            publish(SirFunction(entry, emptyList(), listOf(nat, nat), nat, returned, 0), lccTerm {
                const(recursor, levels.single())(motive, LymTerm.Lam(size, LymTerm.Lam(size, LymTerm.Lam(size, branch))),
                    const(build)(bound(1), bound(0)))
            })
        }
        val prepared = checkNotNull(installed.programOf(entry)).prepare()
        val input = CheckedMir.verifyErasure(prepared, lowerToMir(prepared))
        val application = generateJvmFixture(input)
        val verified = assertIs<CheckedJvmReturn>(application.checked)
        val functions = verified.target.functions
        val (entryMethod, builder) = functions
        val built = assertIs<JvmValue.ConstructRecord>(builder.returnExpression)
        val match = assertIs<JvmValue.RecordMatch>(entryMethod.returnExpression)
        val converted = assertIs<JvmValue.SizeToNatural>(match.body)
        val read = assertIs<JvmValue.ReadRecordField>(converted.operand)

        fun checkedReplacement(index: Int, returned: JvmValue, message: String) {
            val target = functions[index]
            val changed = functions.toMutableList()
            changed[index] = target.withReturnExpression(returned)
            val typed = JvmProgram(changed)
            assertContains(assertFailsWith<IllegalArgumentException> {
                CheckedJvmReturn.verify(input, typed, verified.config)
            }.message.orEmpty(), message)
        }
        checkedReplacement(1, JvmValue.ConstructRecord(built.type, built.fields.reversed()), "changes the returned operand")
        checkedReplacement(0, match.copy(body = converted.copy(operand = read.copy(slot = 0))), "changes the projected record field")
        val swapped = assertIs<JvmValue.ConstructRecord>(read.receiver)
        val wrongBinder = JvmValue.ConstructRecord(swapped.type, listOf(swapped.fields.first(), JvmValue.Local(2)))
        checkedReplacement(0, match.copy(body = converted.copy(operand = read.copy(receiver = wrongBinder))), "changes the local operand")

        assertEquals(2, Regex("`lymEntry_lym_1`\\(").findAll(application.source).count()) // declaration and one receiver evaluation

        withEntry(application.compile()) { owner ->
            val invoke = owner.fixtureWorker(BigInteger::class.java, BigInteger::class.java)
            assertEquals(BigInteger.TWO, invoke.invoke(null, BigInteger.TWO, BigInteger.TEN))
            val overflow = BigInteger.valueOf(Int.MAX_VALUE.toLong()) + BigInteger.ONE
            val first = assertFailsWith<InvocationTargetException> {
                invoke.invoke(null, overflow, overflow + BigInteger.ONE)
            }.targetException
            assertContains(first.message.orEmpty(), "Size $overflow exceeds native capacity")
            val second = assertFailsWith<InvocationTargetException> {
                invoke.invoke(null, BigInteger.TWO, overflow)
            }.targetException
            assertContains(second.message.orEmpty(), "Size $overflow exceeds native capacity")
        }
    }

    @Test fun cliCanDisplayNestedRecordsWithoutExportingTheirJvmCarriers() {
        val pair = LName("lym.core.Pair")
        val pairIntro = pair.child("intro")
        val payload = LName("fixture.Payload")
        val payloadIntro = payload.child("intro")
        val payloadType = LymTerm.Const(payload)
        val entry = LName("fixture.main")
        val nested = lccTerm { const(pair)(size, size) }
        val returned = lccTerm { const(pair)(nested, payloadType) }
        val installed = ModuleInstallation().install("fixture") {
            sizes()
            val pairSort = LymTerm.Pi(type(0), LymTerm.Pi(type(0), type(0)))
            val pairTelescope = lccTerm {
                pi("A", type(0)) { pi("B", type(0)) { pi("left", "A".v) { pi("right", "B".v) {
                    const(pair)("A".v, "B".v)
                } } } }
            }
            inductive(UncheckedRecordClass(pair, pairSort, listOf(UncheckedConstructor(pairIntro, pairTelescope)),
                listOf("first", "second"), parameterCount = 2))
            inductive(UncheckedRecordClass(payload, type(0), listOf(UncheckedConstructor(payloadIntro,
                LymTerm.Pi(size, LymTerm.Pi(size, payloadType)))), listOf("first", "second")))
            fun sized(value: Long) = SirValue.Constructor(size.name, sizeIntro,
                fields = listOf(SirValue.Natural(BigInteger.valueOf(value))))
            val left = SirValue.Constructor(pair, pairIntro, genericArguments = listOf(size, size), fields = listOf(sized(8), sized(3)))
            val right = SirValue.Constructor(payload, payloadIntro, fields = listOf(sized(2), sized(1)))
            val body = SirValue.Constructor(pair, pairIntro, genericArguments = listOf(nested, payloadType), fields = listOf(left, right))
            fun sizedTerm(value: Long) = LymTerm.App(LymTerm.Const(sizeIntro), CorePrelude.natLiteral(BigInteger.valueOf(value)))
            publish(SirFunction(entry, emptyList(), emptyList(), returned, body, 0), lccTerm {
                const(pairIntro)(nested, payloadType,
                    const(pairIntro)(size, size, sizedTerm(8), sizedTerm(3)),
                    const(payloadIntro)(sizedTerm(2), sizedTerm(1)))
            })
        }
        val prepared = checkNotNull(installed.programOf(entry)).prepare()
        val input = CheckedMir.verifyErasure(prepared, lowerToMir(prepared))
        val application = GeneratedJvmApplication.generate(input)
        val verified = assertIs<CheckedJvmReturn>(application.checked)
        val plan = assertIs<JvmCommandResult.Record>(lowerJvmCommandResult(verified.input, verified.config))
        // A plan with the right physical carrier can still drop both checked reads.
        val product = assertIs<JvmDataLayout.Product>(plan.layout)
        val unadapted = JvmCommandResult.Record(JvmDataLayout.Product(product.type), plan.format, plan.fields)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmCommandLine.verify(verified, unadapted)
        }.message.orEmpty(), "changes the checked record layout")
        val altered = JvmCommandResult.Record(JvmDataLayout.EmptyRecord, plan.format, plan.fields)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmCommandLine.verify(verified, altered)
        }.message.orEmpty(), "changes the checked record layout")
        val reversed = JvmCommandResult.Record(plan.layout, plan.format, plan.fields.reversed())
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmCommandLine.verify(verified, reversed)
        }.message.orEmpty(), "changes the retained field order")
        val wrongFormat = JvmCommandResult.Record(plan.layout, JvmCommandResult.RecordFormat.Constructor("Pair.intro"), plan.fields)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmCommandLine.verify(verified, wrongFormat)
        }.message.orEmpty(), "changes the constructor format")
        assertContains(application.source, "private fun `lymEntry`")
        withEntry(application.compile()) { owner ->
            assertEquals("result: ((8, 3), Payload.intro(2, 1))", owner.runJvmMain())
        }
    }

    @Test fun projectingAConstructedSizeStillChecksNativeCapacity() {
        val entry = LName("fixture.roundTrip")
        val installed = ModuleInstallation().install("fixture") {
            sizes()
            val accessor = checkNotNull(queryRecordAccessor(size.name.child("toNat")))
            val constructed = SirValue.Constructor(size.name, sizeIntro, fields = listOf(SirValue.Local(0)))
            val returned = SirValue.Projection(accessor, emptyList(), emptyList(), constructed)
            publish(SirFunction(entry, emptyList(), listOf(nat), nat, returned, 0),
                lccTerm { const(accessor.accessor)(const(sizeIntro)(bound(0))) })
        }
        val checkedEntry = checkNotNull(installed.programOf(entry)).specialize(emptyList(), emptyList())
        val receiver = MirValue.ConstructRecord(mirSize, listOf(MirValue.Parameter(0)))
        val input = CheckedMir.verifyErasure(checkedEntry, MirProgram(listOf(
            MirFunction(entry.value, listOf(mirNat), mirNat, MirValue.ReadField(mirSize, 0, receiver)),
        )))
        val application = generateJvmFixture(input)
        val verified = assertIs<CheckedJvmReturn>(application.checked)
        val actual = verified.target.functions.single()
        val patched = actual.withReturnExpression(JvmValue.Parameter(0))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmReturn.verify(input, JvmProgram(listOf(patched)), verified.config)
        }.message.orEmpty(), "changes the Size projection")
        withEntry(application.compile()) { owner ->
            val invoke = owner.fixtureWorker(BigInteger::class.java)
            assertEquals(Int.MAX_VALUE.toBigInteger(), invoke.invoke(null, Int.MAX_VALUE.toBigInteger()))
            val failed = assertFailsWith<InvocationTargetException> {
                invoke.invoke(null, Int.MAX_VALUE.toBigInteger() + BigInteger.ONE)
            }.targetException
            assertContains(failed.message.orEmpty(), "exceeds native capacity")
        }
    }

    @Test fun anUnusedLocalSizeStillChecksNativeCapacity() {
        val entry = LName("fixture.bindSize")
        val installed = ModuleInstallation().install("fixture") {
            sizes()
            val initializer = SirValue.Constructor(size.name, sizeIntro, fields = listOf(SirValue.Local(0)))
            val binding = SirValue.Let(size, initializer, SirValue.Local(0))
            val checkedRhs = LymTerm.App(LymTerm.Const(sizeIntro), bound(0))
            publish(SirFunction(entry, emptyList(), listOf(nat), nat, binding, 0), LymTerm.Let(size, checkedRhs, bound(1)))
        }
        val checkedEntry = checkNotNull(installed.programOf(entry)).specialize(emptyList(), emptyList())
        val value = MirValue.Parameter(0)
        val binding = MirValue.Let(mirSize, MirValue.ConstructRecord(mirSize, listOf(value)), value)
        val input = CheckedMir.verifyErasure(checkedEntry, MirProgram(listOf(
            MirFunction(entry.value, listOf(mirNat), mirNat, binding),
        )))
        val application = generateJvmFixture(input)
        val verified = assertIs<CheckedJvmReturn>(application.checked)
        val actual = verified.target.functions.single()
        val patched = actual.withReturnExpression(JvmValue.Parameter(0))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmReturn.verify(input, JvmProgram(listOf(patched)), verified.config)
        }.message.orEmpty(), "drops or changes a local binding")
        withEntry(application.compile()) { owner ->
            val invoke = owner.fixtureWorker(BigInteger::class.java)
            assertEquals(BigInteger.valueOf(7), invoke.invoke(null, BigInteger.valueOf(7)))
            val failure = assertFailsWith<InvocationTargetException> {
                invoke.invoke(null, Int.MAX_VALUE.toBigInteger() + BigInteger.ONE)
            }.targetException
            assertContains(failure.message.orEmpty(), "exceeds native capacity")
        }
    }

    @Test fun aGroupedClosureCallEvaluatesItsArgumentsBeforeEnteringTheFirstBody() {
        val entry = LName("fixture.grouped")
        val installed = ModuleInstallation().install("fixture") {
            sizes()
            val toNat = checkNotNull(queryRecordAccessor(size.name.child("toNat")))
            fun sized(value: SirValue) = SirValue.Constructor(size.name, sizeIntro, fields = listOf(value))
            val closure = SirValue.Lambda(listOf(nat), SirValue.Let(size, sized(SirValue.Local(2)),
                SirValue.Lambda(listOf(nat), SirValue.Local(2))))
            val second = SirValue.Projection(toNat, emptyList(), emptyList(), sized(SirValue.Local(1)))
            val returned = SirValue.Apply(closure, listOf(SirValue.Local(0), second))
            val constructor = LymTerm.Const(sizeIntro)
            val coreClosure = LymTerm.Lam(nat, LymTerm.Let(size, LymTerm.App(constructor, bound(0)),
                LymTerm.Lam(nat, bound(2))))
            val coreSecond = LymTerm.App(LymTerm.Const(toNat.accessor), LymTerm.App(constructor, bound(0)))
            publish(SirFunction(entry, emptyList(), listOf(nat, nat), nat, returned, 0),
                LymTerm.App(LymTerm.App(coreClosure, bound(1)), coreSecond))
        }
        val checkedEntry = checkNotNull(installed.programOf(entry)).prepare()
        val inner = MirCallable(mirNat, mirNat)
        val outer = MirCallable(mirNat, inner)
        val first = MirValue.Local(0)
        val closure = MirValue.Lambda(outer, MirValue.Let(mirSize, MirValue.ConstructRecord(mirSize, listOf(first)),
            MirValue.Lambda(inner, first)))
        val second = MirValue.ReadField(mirSize, 0, MirValue.ConstructRecord(mirSize, listOf(MirValue.Parameter(1))))
        val mir = MirValue.Invoke(outer, 2, closure, listOf(MirValue.Parameter(0), second))
        val input = CheckedMir.verifyErasure(checkedEntry, MirProgram(listOf(MirFunction(entry.value, listOf(mirNat, mirNat), mirNat, mir))))
        val application = generateJvmFixture(input)
        val verified = assertIs<CheckedJvmReturn>(application.checked)
        val actual = verified.target.functions.single()
        val batch = assertIs<JvmValue.Invoke>(actual.returnExpression)
        val early = JvmValue.Invoke(batch.type, 1, batch.function, batch.arguments.take(1))
        val changed = JvmValue.Invoke(batch.type.result as JvmValueType.Callable, 1, early, batch.arguments.drop(1))
        val candidate = actual.withReturnExpression(changed)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmReturn.verify(input, JvmProgram(listOf(candidate)), verified.config)
        }.message.orEmpty(), "changes the function application")
        withEntry(application.compile()) { owner ->
            val invoke = owner.fixtureWorker(BigInteger::class.java, BigInteger::class.java)
            assertEquals(BigInteger.valueOf(7), invoke.invoke(null, BigInteger.valueOf(7), BigInteger.valueOf(9)))
            val firstOverflow = Int.MAX_VALUE.toBigInteger() + BigInteger.ONE
            val secondOverflow = firstOverflow + BigInteger.ONE
            val failure = assertFailsWith<InvocationTargetException> {
                invoke.invoke(null, firstOverflow, secondOverflow)
            }.targetException
            assertContains(failure.message.orEmpty(), "Size $secondOverflow exceeds native capacity")
        }
    }

    private fun withEntry(application: CompiledJvmApplication, test: (Class<*>) -> Unit) {
        val jar = directory.resolve("entry.jar")
        application.writeJar(jar)
        URLClassLoader(arrayOf(jar.toUri().toURL()), javaClass.classLoader).use { test(it.loadClass(JVM_ENTRY_CLASS)) }
    }

    private fun InstallationTransaction.sizes() {
        inductive(UncheckedInductive(nat.name, type(0), listOf(
            UncheckedConstructor(nat.name.child("Zero"), nat), UncheckedConstructor(nat.name.child("Succ"), LymTerm.Pi(nat, nat)),
        )))
        bindNaturalLiterals()
        inductive(UncheckedRecordClass(size.name, type(0), listOf(UncheckedConstructor(sizeIntro, LymTerm.Pi(nat, size))), listOf("toNat")))
    }

    private fun InstallationTransaction.publish(sir: SirFunction, returned: LymTerm) {
        val domains = sir.parameterTypes
        val definition = UncheckedDeclaration(sir.name, domains.foldRight(sir.returnType, LymTerm::Pi), domains.foldRight(returned, LymTerm::Lam))
        program(sir, definition)
    }
}
