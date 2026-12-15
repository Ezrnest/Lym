package lymc.backend.jvm

import java.math.BigInteger
import java.net.URLClassLoader
import java.nio.file.Path
import java.util.Base64
import lymc.backend.jvm.abi.JvmValueAbi
import lymc.backend.jvm.application.JvmNativeBinding
import lymc.translation.validation.CheckedNativeReference
import lymc.backend.jvm.application.checkedNativeBridges
import lymc.backend.jvm.application.defaultJvmTarget
import lymc.backend.jvm.ir.JvmDataLayout
import lymc.backend.jvm.ir.JvmEffectBlock
import lymc.backend.jvm.ir.JvmEffectInstruction
import lymc.backend.jvm.ir.JvmEffectTerminator
import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmFunctionSlot
import lymc.backend.jvm.ir.JvmMethodSignature
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmTargetConfig
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.JvmValueAdaptation
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.canonicalValueLayout
import lymc.backend.jvm.ir.linkage
import lymc.backend.jvm.kotlin.KotlinIntegerConstants
import lymc.backend.jvm.kotlin.KotlinValues
import lymc.backend.jvm.kotlin.renderKotlin
import lymc.backend.jvm.lowering.JvmValueLowering
import lymc.backend.jvm.lowering.lowerJvmProgram
import lymc.backend.jvm.lowering.lowerJvmReturn
import lymc.backend.jvm.validation.CheckedJvmEffect
import lymc.backend.jvm.validation.CheckedJvmReturn
import lymc.backend.jvm.validation.JvmValueVerification
import lymc.compiler.backend.compileKotlinJvmSources
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.bound
import lymc.core.level
import lymc.core.prop
import lymc.core.type
import lymc.installation.ModuleInstallation
import lymc.installation.InstallationTransaction
import lymc.intrinsic.BuiltinIntrinsic
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.mir.MirCallConvention
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirCallable
import lymc.mir.MirCase
import lymc.mir.MirConstructor
import lymc.mir.MirDataType
import lymc.mir.MirErasedType
import lymc.mir.instantiateTypeParameters
import lymc.mir.MirEffectBinding
import lymc.mir.MirEffectBlock
import lymc.mir.MirEffectInstruction
import lymc.mir.MirEffectTerminator
import lymc.mir.MirEffectType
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

class JvmReturnTest {
    @TempDir lateinit var output: Path

    private val bit = CorePrelude.BOOL

    private val number = CorePrelude.NAT

    private val clear = bit.child("false")

    private val set = bit.child("true")

    private val zero = number.child("Zero")

    private val next = number.child("Succ")

    @Test fun signatureOnlyOrdinaryCallRequiresAnExternalImplementation() {
        val nat = MirDataType(number.value)
        val entry = MirFunction("client.run", listOf(nat), nat, MirValue.Call(1, listOf(MirValue.Parameter(0))))
        val library = MirFunction("library.select", listOf(MirEffectType.Data(nat)), nat, emptyList(),
            convention = MirCallConvention.ORDINARY, importedInterface = true)
        val program = MirProgram(listOf(entry, library))
        val method = JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry")
        val failure = assertFailsWith<IllegalArgumentException> { defaultJvmTarget(method).linkage(program, listOf(0)) }
        assertContains(failure.message.orEmpty(), "no selected JVM implementation for 'library.select'")

        val physical = JvmValueType.Scalar.BIG_INTEGER
        val signature = JvmMethodSignature(JvmStaticMethod("library.Worker", "invoke"), listOf(physical), physical)
        val linkage = defaultJvmTarget(method, mapOf(1 to signature)).linkage(program, listOf(0))
        assertEquals(listOf(0), linkage.locals)
        assertEquals(JvmFunctionSlot.PureImport(signature), linkage.imports.getValue(1))
    }

    @Test fun naturalIntrinsicsUseExactJvmValuesAndTheCheckedProduct() {
        val nat = MirBuiltinScalars.naturalType
        val pair = MirDataType(MirBuiltinScalars.pairClassifier,
            MirRecord(MirConstructor(MirBuiltinScalars.pairConstructor, listOf(nat, nat))))
        val wide = BigInteger.ONE.shiftLeft(260)
        val predecessor = MirValue.Intrinsic(BuiltinIntrinsic.NAT_PREDECESSOR, nat, listOf(MirValue.Parameter(0)))
        val minimum = MirValue.Intrinsic(BuiltinIntrinsic.NAT_MINIMUM, nat, listOf(predecessor, MirValue.Natural(nat, wide)))
        fun source(result: MirDataType) = MirValue.Intrinsic(BuiltinIntrinsic.NAT_DIVREM, result,
            listOf(minimum, MirValue.Parameter(1)))
        fun program(result: MirDataType) = MirProgram(listOf(MirFunction("example.divide", listOf(nat, nat), result, source(result))))
        val input = program(pair)
        val method = JvmStaticMethod("test.NaturalArithmetic", "run")
        val config = defaultJvmTarget(method)
        val lowered = lowerJvmProgram(input, config, input.roots, emptyMap())
        val returned = assertIs<JvmValue.Intrinsic>(lowered.entry.returnExpression)
        val verifier = JvmValueVerification(config::canonicalValueLayout, { method })
        verifier.check(source(pair), returned)
        val shared = pair.copy(shape = MirRecord(MirConstructor(MirBuiltinScalars.pairConstructor, listOf(nat, nat)),
            listOf(MirTypeParameter(0), MirTypeParameter(1))))
        val generic = program(shared)
        val boxed = assertIs<JvmValue.Intrinsic>(
            lowerJvmProgram(generic, config, generic.roots, emptyMap()).entry.returnExpression)
        assertEquals(JvmValueType.Product(listOf(JvmValueType.Erased, JvmValueType.Erased)), boxed.type)
        verifier.check(source(shared), boxed)
        assertContains(assertFailsWith<IllegalArgumentException> {
            verifier.check(source(shared), returned)
        }.message.orEmpty(), "changes the checked layout")
        val wrongComponents = shared.copy(shape = MirRecord(MirConstructor(MirBuiltinScalars.pairConstructor,
            listOf(nat, MirBuiltinScalars.booleanType)), listOf(MirTypeParameter(0), MirTypeParameter(1))))
        assertContains(assertFailsWith<IllegalArgumentException> {
            verifier.check(source(wrongComponents), boxed)
        }.message.orEmpty(), "changes the checked layout")
        val integers = KotlinIntegerConstants()
        val values = KotlinValues(method.className, JvmValueAbi.forProgram(lowered), integers = integers)
        val rendered = values.render(returned)
        assertContains(rendered, ".subtract(java.math.BigInteger.ONE).max(java.math.BigInteger.ZERO)")
        assertContains(rendered, ".min(${values.render(JvmValue.Natural(wide))})")
        val declarations = buildString { integers.writeDeclarations(method.className, this) }
        assertContains(declarations, Base64.getEncoder().encodeToString(wide.toByteArray()))
        assertContains(rendered, ".divideAndRemainder(p1)")
        assertContains(assertFailsWith<IllegalArgumentException> {
            verifier.check(MirValue.Natural(nat, wide), JvmValue.Natural(wide + BigInteger.ONE))
        }.message.orEmpty(), "changes a natural literal")
        assertContains(assertFailsWith<IllegalArgumentException> {
            verifier.check(source(pair), JvmValue.Intrinsic(returned.operation, returned.type, returned.operands.reversed()))
        }.message.orEmpty(), "changes the intrinsic operation")
        assertContains(assertFailsWith<IllegalArgumentException> {
            program(pair.copy(classifier = "example.TwoNaturals"))
        }.message.orEmpty(), "has an ill-typed result")
    }

    @Test fun aNativeEntryUsesItsPinnedHelperAndCutsOnlyTheReferenceBody() {
        val input = fixture(bit, wrap = true)
        val method = JvmStaticMethod("test.Native", "invoke")
        val unbound = defaultJvmTarget(method)
        val digest = "a".repeat(64)
        fun binding(descriptor: String, reference: CheckedMir = input) =
            JvmNativeBinding(CheckedNativeReference.from(reference.entry), digest, "host.Worker", "entry", listOf(descriptor))
        val bridges = checkedNativeBridges(input, listOf(binding("()Z")))
        val config = unbound.withNativeBridges(bridges)
        val lowered = lowerJvmReturn(input, config)
        val checked = CheckedJvmReturn.verify(input, lowered, config)

        assertEquals(setOf(0), checked.target.slots.keys)
        assertEquals(method, checked.target.entry.method)
        val source = renderKotlin(checked, JvmValueAbi.forProgram(checked.target))
        assertContains(source, "JvmNativeHost.bool(`test`.`Native`::class.java, " +
            "\"$digest\", \"host.Worker\", \"entry\", \"()Z\", arrayOf<kotlin.Any?>())")
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmReturn.verify(input, lowerJvmReturn(input, unbound), config)
        }.message.orEmpty(), "changes the executable function slots")
        assertContains(assertFailsWith<IllegalArgumentException> {
            checkedNativeBridges(input, listOf(binding("()I")))
        }.message.orEmpty(), "descriptor ()Z")
        assertContains(assertFailsWith<IllegalArgumentException> {
            checkedNativeBridges(input, listOf(binding("()Z", fixture(bit, wrap = true))))
        }.message.orEmpty(), "installed declaration")
    }

    @Test fun erasedCallAdaptersKeepTheCheckedOperandsAndResultCarrier() {
        val parameter = MirTypeParameter(0)
        val worker = MirFunction("library.choose", listOf(parameter, parameter), parameter, MirValue.Parameter(0))
        val source = MirValue.Call(1, listOf(MirValue.Parameter(0), MirValue.Parameter(1)),
            mapOf(0 to MirBuiltinScalars.booleanType))
        val method = JvmStaticMethod("library.Worker", "choose")
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val lowered = JvmValueLowering(config::layoutOf, { method }, functionAt = { worker }).lower(source)
        val verifier = JvmValueVerification(config::canonicalValueLayout, { method }, functionAt = { worker })
        verifier.check(source, lowered)

        val result = assertIs<JvmValue.FromErased>(lowered)
        val call = assertIs<JvmValue.Call>(result.value)
        assertContains(assertFailsWith<IllegalArgumentException> {
            verifier.check(source, result.copy(value = JvmValue.Call(method, call.arguments.reversed())))
        }.message.orEmpty(), "changes the returned operand")
        assertContains(assertFailsWith<IllegalArgumentException> {
            verifier.check(source, result.copy(to = JvmValueType.Scalar.INT))
        }.message.orEmpty(), "changes the erased call result adapter")

        val leaf = MirCallable(parameter, parameter)
        val callback = MirCallable(leaf, leaf)
        val callbackWorker = MirFunction("library.chooseCallback", listOf(callback, callback), callback, MirValue.Parameter(0))
        val callbackLowering = JvmValueLowering(config::layoutOf, { method }, functionAt = { callbackWorker })
        val callbackVerifier = JvmValueVerification(config::canonicalValueLayout, { method }, functionAt = { callbackWorker })
        val adapted = assertIs<JvmValue.Adapt>(callbackLowering.lower(source))
        callbackVerifier.check(source, adapted)
        val invocation = assertIs<JvmValue.Call>(adapted.value)
        val first = assertIs<JvmValue.Adapt>(invocation.arguments.first())
        val reversed = assertIs<JvmValueAdaptation.Callable>(first.adaptation.reverse())
        assertContains(assertFailsWith<IllegalArgumentException> {
            val wrong = JvmValue.Adapt(reversed, first.value)
            val changed = JvmValue.Call(method, listOf(wrong, invocation.arguments.last()))
            callbackVerifier.check(source, JvmValue.Adapt(adapted.adaptation, changed))
        }.message.orEmpty(), "changes the erased call argument adapter")
        assertContains(assertFailsWith<IllegalArgumentException> {
            val changed = JvmValue.Call(method, invocation.arguments.reversed())
            callbackVerifier.check(source, JvmValue.Adapt(adapted.adaptation, changed))
        }.message.orEmpty(), "changes the returned operand")
    }

    @Test fun proofReturningEffectCallbackKeepsInvocation() {
        val proof = MirTypeParameter(0)
        val nat = MirBuiltinScalars.naturalType
        val data = MirEffectType.Data(nat)
        val targetParameters = listOf(data, MirEffectType.TypeParameter(proof), data)
        val target = MirFunction("example.write", targetParameters, proof, listOf(
            MirEffectBlock(0, targetParameters.mapIndexed(::MirEffectBinding), emptyList(),
                MirEffectTerminator.Return(MirValue.BlockLocal(1))),
        ))
        val genericCallback = MirCallable.effect(listOf(nat, proof, nat), proof)
        val callable = assertIs<MirCallable>(genericCallback.instantiateTypeParameters(mapOf(0 to MirErasedType)))
        val callback = MirEffectBinding(2, MirEffectType.Callable(callable))
        val forwarded = MirEffectBinding(3, callback.type)
        val formal = MirEffectType.Callable(genericCallback)
        val forward = MirFunction("example.forward", listOf(formal), genericCallback, listOf(
            MirEffectBlock(0, listOf(MirEffectBinding(0, formal)), emptyList(), MirEffectTerminator.Return(MirValue.BlockLocal(0))),
        ))
        val entry = MirFunction("example.run", listOf(data, data), MirBuiltinScalars.unitType, listOf(
            MirEffectBlock(0, listOf(MirEffectBinding(0, data), MirEffectBinding(1, data)), listOf(
                MirEffectInstruction.BindCallable(callback, 1, mapOf(0 to MirErasedType)),
                MirEffectInstruction.Call(forwarded, 2, listOf(MirValue.BlockLocal(2)), typeArguments = mapOf(0 to MirErasedType)),
                MirEffectInstruction.Evaluate(MirValue.Invoke(callable, 2, MirValue.BlockLocal(3),
                    listOf(MirValue.BlockLocal(0), MirValue.BlockLocal(1)))),
            ), MirEffectTerminator.ReturnUnit),
        ))
        val source = MirProgram(listOf(entry, target, forward))
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val lowered = lowerJvmProgram(source, config, source.roots, emptyMap())
        CheckedJvmEffect.verifyProgram(source, null, lowered, config, emptyMap())
        val (binding, forwarding, application) = lowered.entry.blocks.single().instructions
        val outer = assertIs<JvmValue.Lambda>(assertIs<JvmEffectInstruction.Bind>(binding).value)
        val inner = assertIs<JvmValue.Lambda>(outer.body)
        val call = assertIs<JvmValue.Call>(assertIs<JvmValue.Adapt>(inner.body).value)
        assertEquals(JvmValue.Local(0), call.arguments[0])
        assertEquals(JvmValue.UnitValue, assertIs<JvmValue.Adapt>(call.arguments[1]).value)
        assertEquals(JvmValue.Local(1), call.arguments[2])
        val forwardCall = assertIs<JvmEffectInstruction.Call>(forwarding)
        val bridged = assertIs<JvmValue.Adapt>(forwardCall.arguments.single())
        val adapter = assertIs<JvmValueAdaptation.Callable>(bridged.adaptation)
        assertEquals(listOf(0 to 0, null to 1, 1 to 2), adapter.arguments.map { it.source to it.destination })
        assertEquals(adapter.reverse(), forwardCall.resultAdapter)
        assertEquals(JvmValue.Local(2), bridged.value)
        val callThrough = assertIs<JvmValue.Invoke>(assertIs<JvmEffectInstruction.Evaluate>(application).value)
        assertEquals(JvmValue.Local(3), callThrough.function)

        val abi = JvmValueAbi.forSignatures(emptyList(), storedTypes = listOf(adapter.from, adapter.to))
        val values = KotlinValues("CallbackRoundTrip", abi)
        val selected = values.closure(adapter.from, "left") {
            values.closure(adapter.from.result as JvmValueType.Callable, "right") {
                """kotlin.run { trace += left.toString() + "," + right.toString() + ";"; kotlin.Unit }"""
            }
        }
        val hostSource = """
            object CallbackRoundTrip {
                @JvmStatic fun check(): String {
                    var trace = ""
                    val callback = $selected
                    val generic = ${values.adapt("callback", adapter)}
                    val closed = ${values.adapt("generic", adapter.reverse())}
                    closed.invoke(java.math.BigInteger.valueOf(31)).invoke(java.math.BigInteger.valueOf(97))
                    return trace
                }
            }
        """.trimIndent()
        val classes = abi.classes + compileKotlinJvmSources(mapOf("CallbackRoundTrip.kt" to hostSource), listOf(abi.classes))
        val loader = object : ClassLoader(javaClass.classLoader) {
            override fun findClass(name: String): Class<*> {
                val bytes = classes[name.replace('.', '/') + ".class"] ?: throw ClassNotFoundException(name)
                return defineClass(name, bytes, 0, bytes.size)
            }
        }
        assertEquals("31,97;", loader.loadClass("CallbackRoundTrip").getMethod("check").invoke(null))
    }

    @Test fun anErasedSortCallCannotReplaceTheActualDataOrCallback() {
        val parameter = MirTypeParameter(0)
        val natural = MirBuiltinScalars.naturalType
        val callable = MirCallable(parameter, natural)
        val worker = MirFunction("library.apply", listOf(parameter, callable), natural,
            MirValue.Invoke(callable, 1, MirValue.Parameter(1), listOf(MirValue.Parameter(0))))
        val method = JvmStaticMethod("library.Worker", "apply")
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val lower = JvmValueLowering(config::layoutOf, { method }, functionAt = { worker })
        val verify = JvmValueVerification(config::canonicalValueLayout, { method }, functionAt = { worker })

        val data = MirValue.Call(1, listOf(MirValue.Parameter(0), MirValue.Parameter(1)), mapOf(0 to natural))
        val dataCall = assertIs<JvmValue.Call>(lower.lower(data))
        verify.check(data, dataCall)
        val closed = MirCallable(null, natural)
        val selected = MirValue.Lambda(closed, MirValue.Natural(natural, BigInteger.valueOf(7)))
        val replacement = MirValue.Lambda(closed, MirValue.Natural(natural, BigInteger.valueOf(11)))
        val proof = MirValue.Call(1, listOf(MirValue.ErasedOperand, selected), mapOf(0 to MirErasedType))
        val proofCall = assertIs<JvmValue.Call>(lower.lower(proof))
        verify.check(proof, proofCall)
        assertContains(assertFailsWith<IllegalArgumentException> {
            verify.check(data, JvmValue.Call(method, listOf(proofCall.arguments[0], dataCall.arguments[1])))
        }.message.orEmpty(), "changes the erased call argument adapter")
        val bridge = assertIs<JvmValue.Adapt>(proofCall.arguments[1])
        assertContains(assertFailsWith<IllegalArgumentException> {
            val wrong = JvmValue.Adapt(bridge.adaptation, lower.lower(replacement))
            verify.check(proof, JvmValue.Call(method, listOf(proofCall.arguments[0], wrong)))
        }.message.orEmpty(), "changes a natural literal")
    }

    private val layouts = mapOf(
        MirDataType(bit.value) to JvmDataLayout.BooleanData(clear.value, set.value),
        MirDataType(number.value) to JvmDataLayout.NaturalData(zero.value, next.value),
    )

    @Test fun aScalarHostLayoutCannotInventAnErasedConstructorField() {
        val name = LName("fixture.select")
        val boolean = LymTerm.Const(bit)
        val empty = LymTerm.Const(LName("fixture.Empty"))
        val installed = ModuleInstallation().install("fixture") {
            inductive(UncheckedInductive(empty.name, prop(), emptyList()))
            inductive(UncheckedInductive(bit, type(0), listOf(
                UncheckedConstructor(clear, LymTerm.Pi(empty, boolean)), UncheckedConstructor(set, boolean),
            )))
            publish(SirFunction(name, emptyList(), listOf(boolean), boolean, SirValue.Local(0), 0), bound(0))
        }
        val entry = checkNotNull(installed.programOf(name)).prepare()
        val data = MirDataType(bit.value)
        val input = CheckedMir.verifyErasure(entry, MirProgram(listOf(MirFunction(name.value, listOf(data), data, MirValue.Parameter(0)))))
        assertContains(assertFailsWith<IllegalArgumentException> {
            generateJvmFixture(input)
        }.message.orEmpty(), "requires all constructor fields")
    }

    @Test fun naturalSuccessorUsesTheCheckedOperandInTheNativeCarrier() {
        val name = LName("fixture.successor")
        val natural = LymTerm.Const(number)
        val installed = ModuleInstallation().install("fixture") {
            inductive(UncheckedInductive(number, type(0), listOf(
                UncheckedConstructor(zero, natural), UncheckedConstructor(next, LymTerm.Pi(natural, natural)),
            )))
            bindNaturalLiterals()
            val value = SirValue.Constructor(number, next, fields = listOf(SirValue.Local(1)))
            publish(SirFunction(name, emptyList(), listOf(natural, natural), natural, value, 0), LymTerm.App(LymTerm.Const(next), bound(0)))
        }
        val entry = checkNotNull(installed.programOf(name)).prepare()
        val type = MirDataType(number.value)
        val value = MirValue.Constructor(type, MirConstructor(next.value, listOf(type)), listOf(MirValue.Parameter(1)))
        val input = CheckedMir.verifyErasure(entry, MirProgram(listOf(MirFunction(name.value, listOf(type, type), type, value))))
        val application = generateJvmFixture(input)
        val verified = assertIs<CheckedJvmReturn>(application.checked)
        val target = verified.target.functions.single()
        assertEquals(JvmValue.NaturalSuccessor(JvmValue.Parameter(1)), target.returnExpression)

        val changed = target.withReturnExpression(JvmValue.NaturalSuccessor(JvmValue.Parameter(0)))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmReturn.verify(input, JvmProgram(listOf(changed)), verified.config)
        }.message.orEmpty(), "changes the returned operand")

        val jar = output.resolve("successor.jar")
        application.compile().writeJar(jar)
        URLClassLoader(arrayOf(jar.toUri().toURL()), javaClass.classLoader).use { loader ->
            val invoke = loader.loadClass(JVM_ENTRY_CLASS).fixtureWorker(BigInteger::class.java, BigInteger::class.java)
            val large = BigInteger.ONE.shiftLeft(260)
            assertEquals(large + BigInteger.ONE, invoke.invoke(null, BigInteger.ZERO, large))
        }
    }

    @Test fun aNaturalCaseBindsItsPredecessorWithoutEvaluatingTheRecursiveHypothesis() {
        val name = LName("fixture.previous")
        val natural = LymTerm.Const(number)
        val levels = listOf(level(1))
        val motive = LymTerm.Lam(natural, natural)
        val installed = ModuleInstallation().install("fixture") {
            inductive(UncheckedInductive(number, type(0), listOf(
                UncheckedConstructor(zero, natural), UncheckedConstructor(next, LymTerm.Pi(natural, natural)),
            )))
            bindNaturalLiterals()
            val recursor = checkNotNull(environment.lookupInductive(number)).recursor
            val selection = SirValue.Match(number, levels, emptyList(), emptyList(), motive, SirValue.Local(0), listOf(
                SirCase(zero, emptyList(), SirValue.Natural(BigInteger.ZERO)),
                SirCase(next, listOf(natural, natural), SirValue.Local(1)),
            ))
            val successor = LymTerm.Lam(natural, LymTerm.Lam(natural, bound(1)))
            val term = listOf(motive, CorePrelude.natLiteral(BigInteger.ZERO), successor, bound(0))
                .fold(LymTerm.Const(recursor.recursorName, levels) as LymTerm, LymTerm::App)
            publish(SirFunction(name, emptyList(), listOf(natural), natural, selection, 0), term)
        }
        val entry = checkNotNull(installed.programOf(name)).prepare()
        val type = MirDataType(number.value)
        val result = MirValue.Match(type, MirValue.Parameter(0), type, listOf(
            MirCase(MirConstructor(zero.value), MirValue.Natural(type, BigInteger.ZERO)),
            MirCase(MirConstructor(next.value, listOf(type)), MirValue.Local(1)),
        ))
        val input = CheckedMir.verifyErasure(entry, MirProgram(listOf(MirFunction(name.value, listOf(type), type, result))))
        val application = generateJvmFixture(input)
        val verified = assertIs<CheckedJvmReturn>(application.checked)
        val actual = verified.target.functions.single()
        val match = assertIs<JvmValue.NaturalMatch>(actual.returnExpression)
        val wrongBody = match.copy(successor = JvmValue.Local(0))
        val replacement = actual.withReturnExpression(wrongBody)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmReturn.verify(input, JvmProgram(listOf(replacement)), verified.config)
        }.message.orEmpty(), "changes the local operand")

        val jar = output.resolve("case.jar")
        application.compile().writeJar(jar)
        URLClassLoader(arrayOf(jar.toUri().toURL()), javaClass.classLoader).use { loader ->
            val invoke = loader.loadClass(JVM_ENTRY_CLASS).fixtureWorker(BigInteger::class.java)
            assertEquals(BigInteger.ZERO, invoke.invoke(null, BigInteger.ZERO))
            val large = BigInteger.ONE.shiftLeft(260)
            assertEquals(large - BigInteger.ONE, invoke.invoke(null, large))
        }
    }

    @Test fun tailRecursionUsesTheNewArgumentsWithoutGrowingTheJvmStack() {
        val name = LName("fixture.lastPositive")
        val natural = LymTerm.Const(number)
        val tail = LymTerm.Pi(natural, natural)
        val motive = LymTerm.Lam(natural, tail)
        val levels = listOf(level(1))
        val selected = SirValue.Match(number, levels, emptyList(), emptyList(), motive, SirValue.Local(0), listOf(
            SirCase(zero, emptyList(), SirValue.Lambda(listOf(natural), SirValue.Local(2))),
            SirCase(next, listOf(natural, tail), SirValue.Lambda(listOf(natural),
                SirValue.RecursiveCall(0, 2, listOf(SirValue.MatchedValue(0))))),
        ), structuralReturn = true)
        val installed = ModuleInstallation().install("fixture") {
            inductive(UncheckedInductive(number, type(0), listOf(
                UncheckedConstructor(zero, natural), UncheckedConstructor(next, tail),
            )))
            bindNaturalLiterals()
            val recursor = checkNotNull(environment.lookupInductive(number)).recursor
            val subject = LymTerm.App(LymTerm.Const(next), bound(2))
            val successor = LymTerm.Lam(natural, LymTerm.Lam(tail, LymTerm.Lam(natural, LymTerm.App(bound(1), subject))))
            val term = listOf(motive, LymTerm.Lam(natural, bound(0)), successor, bound(1), bound(0))
                .fold(LymTerm.Const(recursor.recursorName, levels) as LymTerm, LymTerm::App)
            val returned = SirValue.Apply(selected, listOf(SirValue.Local(1)))
            publish(SirFunction(name, emptyList(), listOf(natural, natural), natural, returned, 0), term)
        }
        val entry = checkNotNull(installed.programOf(name)).prepare()
        val type = MirDataType(number.value)
        val result = MirValue.Match(type, MirValue.Parameter(0), type, listOf(
            MirCase(MirConstructor(zero.value), MirValue.Parameter(1)),
            MirCase(MirConstructor(next.value, listOf(type)), MirValue.Call(0, listOf(MirValue.Local(1), MirValue.Local(0)))),
        ))
        val input = CheckedMir.verifyErasure(entry, MirProgram(listOf(MirFunction(name.value, listOf(type, type), type, result))))
        val application = generateJvmFixture(input)
        val verified = assertIs<CheckedJvmReturn>(application.checked)
        val target = verified.target.entry
        val loop = assertIs<JvmEffectTerminator.Loop>(target.blocks.single { it.id == 0 }.terminator)
        val back = target.blocks.single { (it.terminator as? JvmEffectTerminator.Jump)?.target == loop.enter.target }
        val transfer = assertIs<JvmEffectTerminator.Jump>(back.terminator)
        assertEquals(2, transfer.arguments.size)
        val changedBlocks = target.blocks.map {
            if (it !== back) it else JvmEffectBlock(it.id, it.parameters, it.instructions,
                JvmEffectTerminator.Jump(transfer.target, transfer.arguments.reversed()))
        }
        val changed = JvmFunction(target.sourceName, target.method, target.parameters, target.result, changedBlocks)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmReturn.verify(input, JvmProgram(listOf(changed)), verified.config)
        }.message.orEmpty(), "changes an operand of jump")

        val jar = output.resolve("tail.jar")
        application.compile().writeJar(jar)
        URLClassLoader(arrayOf(jar.toUri().toURL()), javaClass.classLoader).use { loader ->
            val invoke = loader.loadClass(JVM_ENTRY_CLASS).fixtureWorker(BigInteger::class.java, BigInteger::class.java)
            assertEquals(BigInteger.TWO, invoke.invoke(null, BigInteger.ZERO, BigInteger.TWO))
            assertEquals(BigInteger.ONE, invoke.invoke(null, BigInteger.valueOf(50_000), BigInteger.TWO))
        }
    }

    @Test fun kernelCheckedLayoutAndReturnedOperandAreBothRequired() {
        val input = fixture(bit)
        val config = JvmTargetConfig(JvmStaticMethod("test.BitReturn", "select"), layouts)
        val valid = lowerJvmReturn(input, config).functions.single()
        val swapped = valid.withReturnExpression(JvmValue.Parameter(0))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmReturn.verify(input, JvmProgram(listOf(swapped)), config)
        }.message.orEmpty(), "changes the returned operand")

        val wrongType = JvmFunction(valid.sourceName, valid.method,
            listOf(JvmValueType.Scalar.BIG_INTEGER, JvmValueType.Scalar.BOOLEAN),
            checkNotNull(valid.valueSignature()).result, checkNotNull(valid.returnExpression))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmReturn.verify(input, JvmProgram(listOf(wrongType)), config)
        }.message.orEmpty(), "changes the physical type of parameter 1")

        val original = valid.blocks.single()
        val extra = JvmEffectBlock(original.id, original.parameters,
            listOf(JvmEffectInstruction.Bind(valid.parameters.size, JvmValue.Parameter(0))), original.terminator)
        val wrongShape = JvmFunction(valid.sourceName, valid.method, valid.parameters, valid.result, listOf(extra))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmReturn.verify(input, JvmProgram(listOf(wrongShape)), config)
        }.message.orEmpty(), "entry block must return the checked expression")

        val forgedLayouts = layouts + (MirDataType(bit.value) to JvmDataLayout.NaturalData(clear.value, set.value))
        val forgedConfig = JvmTargetConfig(config.method, forgedLayouts)
        val forged = lowerJvmReturn(input, forgedConfig)
        assertEquals(JvmValueType.Scalar.BIG_INTEGER, forged.functions.single().result)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmReturn.verify(input, forged, forgedConfig)
        }.message.orEmpty(), "does not match the checked constructors")
    }

    @Test fun aWellTypedJvmCandidateCannotDropTheCallOrChangeAConstructorTag() {
        val input = fixture(bit, wrap = true)
        val config = JvmTargetConfig(JvmStaticMethod("test.BitReturn", "select"), layouts)
        val valid = lowerJvmReturn(input, config)
        val wrongRoot = JvmProgram(listOf(1), valid.slots)
        assertEquals(valid.functions[1], wrongRoot.entry)
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedJvmReturn.verify(input, wrongRoot, config) }
            .message.orEmpty(), "changes the checked function roots")
        val entry = valid.functions.first()
        val call = assertIs<JvmValue.Call>(entry.returnExpression)
        fun candidate(value: JvmValue) = JvmProgram(listOf(
            entry.withReturnExpression(value),
            valid.functions[1],
        ))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmReturn.verify(input, candidate(JvmValue.BooleanValue(false)), config)
        }.message.orEmpty(), "changes a call target")
        assertContains(assertFailsWith<IllegalArgumentException> {
            val newOperands = JvmValue.Call(call.method, listOf(JvmValue.BooleanValue(true), JvmValue.BooleanValue(true)))
            CheckedJvmReturn.verify(input, candidate(newOperands), config)
        }.message.orEmpty(), "changes a constructor tag")
    }

    @Test fun anApplicationEntryRequiresAnExplicitLymCallerForProofArguments() {
        val name = LName("m.confirm")
        val truth = LymTerm.Const(LName("m.Truth"))
        val boolean = LymTerm.Const(bit)
        val module = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(bit, type(0), listOf(
                UncheckedConstructor(clear, boolean), UncheckedConstructor(set, boolean),
            )))
            inductive(UncheckedInductive(truth.name, prop(), listOf(UncheckedConstructor(truth.name.child("intro"), truth))))
            val sir = SirFunction(name, emptyList(), listOf(truth), boolean, SirValue.Constructor(bit, set), 0)
            publish(sir, LymTerm.Const(set))
        }
        val entry = checkNotNull(module.programOf(name)).specialize(emptyList(), emptyList())
        val type = MirDataType(bit.value)
        val mir = MirProgram(listOf(MirFunction(name.value, emptyList(), type, MirValue.Constructor(type, MirConstructor(set.value)))))
        val checked = CheckedMir.verifyErasure(entry, mir)
        assertContains(assertFailsWith<IllegalArgumentException> {
            generateJvmFixture(checked)
        }.message.orEmpty(), "requires proof arguments supplied by Lym")
    }

    private fun fixture(data: LName, wrap: Boolean = false): CheckedMir {
        val name = LName("fixture.select")
        val wrapper = LName("fixture.wrapper")
        val domain = LymTerm.Const(data)
        val generic = SirFunction(name, emptyList(), listOf(type(0), bound(0), bound(1)), bound(2), SirValue.Local(2), 1)
        val mir = MirDataType(data.value)
        val mirSelect = MirFunction(name.value, listOf(mir, mir), mir, MirValue.Parameter(1))
        val operands = when (data) {
            bit -> listOf(set, clear).map { symbol ->
                Operand(LymTerm.Const(symbol), SirValue.Constructor(bit, symbol), MirValue.Constructor(mir, MirConstructor(symbol.value)))
            }
            number -> listOf(BigInteger.ONE.shiftLeft(100), BigInteger.valueOf(7)).map { value ->
                Operand(CorePrelude.natLiteral(value), SirValue.Natural(value), MirValue.Natural(mir, value))
            }
            else -> error("unexpected fixture type '$data'")
        }
        val installed = ModuleInstallation().install("fixture") {
            val bitType = LymTerm.Const(bit)
            inductive(UncheckedInductive(bit, type(0), listOf(UncheckedConstructor(clear, bitType), UncheckedConstructor(set, bitType))))
            val naturalType = LymTerm.Const(number)
            inductive(UncheckedInductive(number, type(0), listOf(
                UncheckedConstructor(zero, naturalType), UncheckedConstructor(next, LymTerm.Pi(naturalType, naturalType)),
            )))
            bindNaturalLiterals()
            publish(generic, bound(0))
            if (wrap) {
                val call = SirValue.Call(name, emptyList(), listOf(domain), operands.map { it.sir })
                val callee: LymTerm = LymTerm.App(LymTerm.Const(name), domain)
                val applied = operands.fold(callee) { function, operand ->
                    LymTerm.App(function, operand.core)
                }
                publish(SirFunction(wrapper, emptyList(), emptyList(), domain, call, 0), applied)
            }
        }
        val program = checkNotNull(installed.programOf(if (wrap) wrapper else name))
        val entry = program.specialize(emptyList(), if (wrap) emptyList() else listOf(domain))
        val functions = if (wrap) {
            val call = MirValue.Call(1, operands.map { it.mir })
            listOf(MirFunction(wrapper.value, emptyList(), mir, call), mirSelect)
        } else listOf(mirSelect)
        return CheckedMir.verifyErasure(entry, MirProgram(functions))
    }

    private fun InstallationTransaction.publish(sir: SirFunction, returned: LymTerm) {
        val domains = sir.parameterTypes
        val definition = UncheckedDeclaration(sir.name, domains.foldRight(sir.returnType, LymTerm::Pi),
            domains.foldRight(returned, LymTerm::Lam))
        program(sir, definition)
    }

    private data class Operand(val core: LymTerm, val sir: SirValue, val mir: MirValue)
}
