package lymc.backend.jvm

import java.lang.reflect.Modifier
import java.math.BigInteger
import java.net.URLClassLoader
import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarFile
import lymc.backend.jvm.application.GeneratedJvmApplication
import lymc.backend.jvm.application.LibrarySnapshot
import lymc.backend.jvm.ir.JvmValue
import lymc.core.type
import lymc.erasure.lowerToMir
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.launcher.JVM_METADATA_FILE
import lymc.mir.MirCase
import lymc.mir.MirFunction
import lymc.mir.MirLoopCase
import lymc.mir.MirLoopRegion
import lymc.mir.MirLoopStep
import lymc.mir.MirProgram
import lymc.mir.MirValue
import lymc.runtime.LymExecutionError
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedMir
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class JvmReturnIntegrationTest {
    @TempDir lateinit var output: Path

    @Test fun structuralCallsFollowTheRetainedChildAtItsOwnErasedIndex() {
        val source = Files.writeString(output.resolve("Trace.lymx"), """
            import lym.core.*
            private inductive class Fork<A: Type,n: Nat>: Type {
                case leaf(value: A): Fork<A,0>
                case split<m: Nat>(left: Fork<A,m>, right: Fork<A,m>): Fork<A,Nat.Succ(m)>
            }
            private fun trace<A: Type,n: Nat>(tree: Fork<A,n>, goLeft: Bool): A = when (tree) {
                case Fork.leaf(item) => item
                case Fork.split(m,left,right) =>
                    if (goLeft) trace(left,false) else trace(right,true)
            }
            public fun entry(goLeft: Bool): Nat {
                val left = Fork.split<Nat,0>(Fork.leaf<Nat>(1),Fork.leaf<Nat>(2))
                val right = Fork.split<Nat,0>(Fork.leaf<Nat>(3),Fork.leaf<Nat>(4))
                return trace(Fork.split<Nat,1>(left,right),goLeft)
            }
        """.trimIndent())
        val entry = CompilationSession().use { it.check(listOf(source)).program("entry").prepare() }
        val lowered = lowerToMir(entry)
        val checked = CheckedMir.verifyErasure(entry, lowered)
        assertEquals(listOf(1, 2), lowered.functions.map { it.ordinaryParameterTypes.size }.sorted())
        val jar = output.resolve("trace.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("2", runtime.display(true))
            assertEquals("3", runtime.display(false))
        }
    }

    @Test fun pureLoopErasesItsProofStateAndPreservesOrderedBackedgeOperands() {
        val source = Files.writeString(output.resolve("Loop.lym"), """
            import lym.core.*
            import lym.logic.*
            import lym.math.nat.*
            import lym.math.nat.compare.natEqual
            import lym.math.nat.compare.natEqualSound
            import lym.math.nat.order.*
            import lym.program.loop.*

            public fun entry(input: Nat): Nat #total {
                var rounds: Nat = 1
                var value: Nat = input
                while (natEqual(rounds, 1)) #decreases { rounds } {
                    check { Lt<0, rounds> } by proof {
                        @have(active, natEqual(rounds, 1) == true) { @assumption() }
                        @have(one, rounds == 1) { @exact(natEqualSound(rounds)(1)(active)) }
                        @rewrite(one)
                        @exact(ltSucc(0))
                    }
                    rounds = 0
                    value = Nat.Succ(value)
                }
                return value
            }
        """.trimIndent())
        val entry = CompilationSession().use { it.check(listOf(source)).program("entry").prepare() }
        val candidate = lowerToMir(entry)
        assertTrue(candidate.functions.none { it.name.endsWith(".runCheckedWhileStep") })
        val checked = CheckedMir.verifyErasure(entry, candidate)
        val function = candidate.functions.first()
        var substitutions = 0
        fun exchange(step: MirLoopStep): MirLoopStep = when (step) {
            is MirLoopStep.Let -> step.copy(body = exchange(step.body))
            is MirLoopStep.Match -> MirLoopStep.Match(step.subjectType, step.subject,
                step.cases.map { MirLoopCase(it.constructor, exchange(it.body)) })
            is MirLoopStep.Repeat -> MirLoopStep.Repeat(step.arguments.reversed()).also { substitutions++ }
            else -> step
        }
        fun replace(value: MirValue): MirValue = when (value) {
            is MirValue.Let -> value.copy(body = replace(value.body))
            is MirValue.While -> MirValue.While(value.captures, value.parameterCount,
                MirLoopRegion(value.loop.carried, value.loop.initial, exchange(value.loop.step)), value.continuation, value.result)
            else -> error("expected the checked source loop")
        }
        val wrong = MirFunction(function.name, function.ordinaryParameterTypes, function.ordinaryReturnType,
            replace(checkNotNull(function.returnExpression)), function.typeBinders)
        assertEquals(1, substitutions)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedMir.verifyErasure(entry, MirProgram(listOf(wrong) + candidate.functions.drop(1), candidate.layouts))
        }.message.orEmpty(), "changes the returned operand")

        val application = generateJvmFixture(checked)
        assertContains(application.source, "while (true)")
        assertFalse(application.source.contains(".subtract("))
        val jar = output.resolve("loop.jar")
        application.compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("42", it.display(41)) }
    }

    @Test fun booleanConnectivesEvaluateOnlyTheSelectedBranch() {
        val source = output.resolve("ShortCircuit.lym")
        Files.writeString(source, """
            package sc
            import lym.core.*
            private fun checkedSize(value: Nat): Bool #total {
                val size: Size = Size(value)
                return true
            }
            private fun afterTrue(flag: Bool, value: Nat): Bool #total
                #requires static { flag == true } = checkedSize(value)
            private fun afterFalse(flag: Bool, value: Nat): Bool #total
                #requires static { flag == false } = checkedSize(value)
            public fun both(flag: Bool, value: Nat): Bool #total = flag && afterTrue(flag, value)
            public fun either(flag: Bool, value: Nat): Bool #total = flag || afterFalse(flag, value)
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source)) }
        val overflow = BigInteger.valueOf(2147483648L)
        for ((name, bypass) in listOf("both" to false, "either" to true)) {
            val entry = compilation.program("sc.$name").prepare()
            val application = generateJvmFixture(CheckedMir.verifyErasure(entry, lowerToMir(entry)))
            assertFalse(application.source.contains("object : Closure"), "the erased branch equation should not create a callable")
            val archive = output.resolve("$name.jar")
            application.compile().writeJar(archive)
            withJvmFixture(archive) { executable ->
                assertEquals(bypass, executable.call(bypass, overflow))
                assertEquals(true, executable.call(!bypass, BigInteger.valueOf(7)))
                assertFailsWith<LymExecutionError> { executable.call(!bypass, overflow) }
            }
        }
    }

    @Test fun ordinaryBooleanCallsEvaluateBothArgumentsInSourceOrder() {
        val source = Files.writeString(output.resolve("StrictArguments.lym"), """
            package strictarguments
            import lym.core.*
            import lym.logic.bool.boolAnd
            import lym.math.nat.compare.natEqual

            private fun isZero(value: Nat): Bool #total {
                val size: Size = Size(value)
                return natEqual(size.toNat, 0)
            }
            public fun entry(first: Nat, second: Nat): Bool #total = boolAnd(isZero(first), isZero(second))
        """.trimIndent())
        val entry = CompilationSession().use { it.check(listOf(source)).program("strictarguments.entry").prepare() }
        val application = generateJvmFixture(CheckedMir.verifyErasure(entry, lowerToMir(entry)))
        val archive = output.resolve("strict-arguments.jar")
        application.compile().writeJar(archive)
        val firstOverflow = BigInteger.valueOf(2147483648L)
        val secondOverflow = firstOverflow + BigInteger.ONE
        withJvmFixture(archive) { executable ->
            assertEquals(false, executable.call(BigInteger.ONE, BigInteger.ZERO))
            assertEquals(true, executable.call(BigInteger.ZERO, BigInteger.ZERO))
            val right = assertFailsWith<LymExecutionError> { executable.call(BigInteger.ONE, secondOverflow) }
            assertContains(right.message.orEmpty(), secondOverflow.toString())
            val left = assertFailsWith<LymExecutionError> { executable.call(firstOverflow, secondOverflow) }
            assertContains(left.message.orEmpty(), firstOverflow.toString())
        }
    }

    private fun recursionSource(owner: String, file: String = "Countdown.lymx"): Path {
        val source = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
            .map { it.resolve("tests/installed-toolchain/recursion/$owner/$file") }
            .first { Files.isRegularFile(it) }
        return Files.copy(source, Files.createDirectories(output.resolve(owner)).resolve(source.fileName))
    }

    @Test fun wellFoundedSourceUsesTheSelectedIndexAndEvaluatesTheNextSeed() {
        val provider = recursionSource("step", "Series.lymx")
        val client = recursionSource("client", "Series.lymx")
        val entry = CompilationSession().use {
            it.check(listOf(provider, client), listOf(output)).program("client.runSeries").prepare()
        }
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        val jar = output.resolve("series.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            for (n in listOf(0, 1, 2, 5, 10)) {
                assertEquals((8 until 8 + n).toList().toString(), executable.display(8, n))
            }
        }
    }

    @Test fun measuredBlocksPreserveEachSegmentAcrossChangesOfEitherIndex() {
        val files = listOf(recursionSource("step", "Series.lymx"), recursionSource("fill", "Blocks.lymx"),
            recursionSource("client", "Series.lymx"), recursionSource("client", "Blocks.lymx"))
        val entry = CompilationSession().use {
            it.check(files, listOf(output)).program("client.runs").prepare()
        }
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        val jar = output.resolve("blocks.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            for (left in listOf(0, 1, 4)) for (right in listOf(0, 1, 3)) {
                assertEquals((List(left) { 3 } + List(right) { 7 }).toString(), executable.display(left, right))
            }
        }
    }

    @Test fun wellFoundedSourceErasesTheCustomWitnessAndEvaluatesTheOriginalExample() {
        val source = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
            .map { it.resolve("tests/fixtures/language/checked-well-founded-recursion.lym") }.first { Files.isRegularFile(it) }
        val file = Files.copy(source, Files.createDirectories(output.resolve("examples/wellfounded")).resolve("Depth.lym"))
        val entry = CompilationSession().use {
            it.check(listOf(file), listOf(output)).program("examples.wellfounded.surfaceDepth").prepare()
        }
        val candidate = lowerToMir(entry)
        val checked = CheckedMir.verifyErasure(entry, candidate)
        assertFalse(candidate.functions.any { it.name.substringAfterLast('.').substringBefore('$') == "access" })
        val jar = output.resolve("depth.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            for (n in listOf(0, 1, 8, 41)) assertEquals((40 + n).toString(), executable.display(n))
        }
    }

    @Test fun measuredSourceErasesTheGhostDistanceAndKeepsTheRebuiltCursor() {
        val source = recursionSource("route", "Trail.lymx")
        val entry = CompilationSession().use {
            it.check(listOf(source), listOf(output)).program("route.route").prepare()
        }
        val candidate = lowerToMir(entry)
        val checked = CheckedMir.verifyErasure(entry, candidate)
        assertFalse(candidate.functions.any { it.name.contains("height") || it.name.contains("measureAccessibility") })
        val jar = output.resolve("route.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            for (n in listOf(0, 1, 2, 9, 20)) for (start in listOf(false, true)) {
                assertEquals((start xor (n % 2 == 1)).toString(), executable.display(n, start))
            }
        }
    }

    @Test fun wellFoundedCountdownReturnsEveryIndexInOrderAcrossTwoStepCalls() {
        val provider = recursionSource("stride")
        val entry = CompilationSession().use {
            it.check(listOf(provider), listOf(output)).program("stride.countdown").prepare()
        }
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        val jar = output.resolve("countdown.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            for (n in listOf(0, 1, 2, 5, 10)) {
                val expected = (0 until n).fold("Chain.empty") { tail, k -> "Chain.push($k, $tail)" }
                assertEquals(expected, executable.display(n))
            }
        }
    }

    @Test fun changingErasedIndicesUseTheCheckedTailAtEachStructuralCall() {
        val provider = recursionSource("stride")
        val client = recursionSource("client")
        val entry = CompilationSession().use {
            it.check(listOf(provider, client), listOf(output)).program("client.run").prepare()
        }
        val candidate = lowerToMir(entry)
        val checked = CheckedMir.verifyErasure(entry, candidate)
        val (position, reader) = candidate.functions.withIndex().first { it.value.name.contains("values") }
        val selection = assertIs<MirValue.Match>(reader.returnExpression)
        val (empty, push) = selection.cases
        val cons = assertIs<MirValue.Constructor>(push.body)
        val tail = assertIs<MirValue.Call>(cons.fields.last())
        assertEquals(1, tail.arguments.size)
        assertIs<MirValue.Local>(tail.arguments.single())
        val wrong = MirValue.Call(tail.target, listOf(MirValue.Parameter(0)), tail.typeArguments)
        val wrongCons = MirValue.Constructor(cons.type, cons.constructor, listOf(cons.fields.first(), wrong))
        val changed = candidate.functions.toMutableList()
        val invalid = MirValue.Match(selection.subjectType, selection.subject, selection.result,
            listOf(empty, MirCase(push.constructor, wrongCons)))
        changed[position] = MirFunction(reader.name, reader.ordinaryParameterTypes, reader.ordinaryReturnType, invalid, reader.typeBinders)
        val failure = assertFailsWith<IllegalArgumentException> { CheckedMir.verifyErasure(entry, MirProgram(changed)) }
        assertContains(failure.message.orEmpty(), "changes the returned operand")
        val jar = output.resolve("countdown.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            for (n in listOf(0, 1, 2, 5, 10)) {
                assertEquals("(${(n downTo 1).toList()}, [2, 1, 0])", executable.display(n))
            }
        }
    }

    @Test fun explicitlyNamedIndicesAreErasedAtTheSameRecursiveCall() {
        val provider = recursionSource("stride")
        val client = recursionSource("client")
        val entry = CompilationSession().use {
            it.check(listOf(provider, client), listOf(output)).program("client.runExplicit").prepare()
        }
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        val jar = output.resolve("explicit.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            for (n in listOf(0, 1, 2, 5, 10)) assertEquals((n downTo 1).toList().toString(), executable.display(n))
        }
    }

    @Test fun immutableAliasesInARecursiveBranchKeepTheSelectedTail() {
        val source = Files.writeString(output.resolve("Aliases.lymx"), """
            import lym.core.*
            public fun size(xs: List<Nat>): Nat #transparent = when (xs) {
                case List.nil => 0
                case List.cons(x, tail) => {
                    val rest = tail
                    val next = rest
                    Nat.Succ(size(next))
                }
            }
            public fun length(n: Nat): Pair<Nat, Nat> #transparent =
                Pair(size([]), size([n, n, 3]))
            public theorem result(): length(7) == Pair(0, 3) by proof { @exact(refl) }
        """.trimIndent())
        val entry = CompilationSession().use { it.check(listOf(source)).program("length").prepare() }
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        val jar = output.resolve("aliases.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("(0, 3)", runtime.display(7)) }
    }

    @Test fun anErasedRecursiveCallbackWaitsForProofAndUsesTheSuppliedIndex() {
        val source = Files.writeString(output.resolve("Entry.lymx"), """
            package recursion
            import lym.core.*
            import lym.math.nat.order.*
            import lym.math.nat.recursion.natStrongRec

            private type Answer(at: Nat) = Nat
            private fun step(at: Nat, next: (n: Nat, Lt(n, at)) -> Nat): Nat {
                val proceed: (n: Nat) -> Lt(n, at) -> Nat = { n -> { smaller -> next(n,smaller) } }
                val deferred = proceed(at)
                return when (at) {
                    case Nat.Zero => 3
                    case Nat.Succ(prior) => Nat.Succ(proceed(prior)(natLeReflexive(Nat.Succ(prior))))
                }
            }
            public fun entry(at: Nat): Nat = natStrongRec<Answer>({ current, call ->
                step(current, { k -> { edge -> call(k, edge) } })
            }, at)
        """.trimIndent())
        val entry = CompilationSession().use { it.check(listOf(source)).program("recursion.entry").prepare() }
        val candidate = lowerToMir(entry)
        val checked = CheckedMir.verifyErasure(entry, candidate)
        val (position, worker) = candidate.functions.withIndex().single { it.value.name.endsWith("\$indexedWorker") }
        val branch = assertIs<MirValue.Invoke>(worker.returnExpression)
        val callback = assertIs<MirValue.Lambda>(branch.arguments[1])
        val proof = assertIs<MirValue.Lambda>(callback.body)
        val recursive = assertIs<MirValue.Call>(proof.body)
        val wrongIndex = MirValue.Call(recursive.target, listOf(MirValue.Parameter(0), recursive.arguments[1]), recursive.typeArguments)
        val wrongBranch = MirValue.Invoke(branch.type, branch.steps, branch.function,
            listOf(branch.arguments[0], callback.copy(body = proof.copy(body = wrongIndex))))
        val changed = candidate.functions.toMutableList()
        changed[position] = MirFunction(worker.name, worker.ordinaryParameterTypes, worker.ordinaryReturnType, wrongBranch, worker.typeBinders)
        val failure = assertFailsWith<IllegalArgumentException> { CheckedMir.verifyErasure(entry, MirProgram(changed)) }
        assertContains(failure.message.orEmpty(), "changes the checked recursive target, index or branch")

        val jar = output.resolve("indexed-recursion.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("7", it.display(4)) }
    }

    @Test fun packsAndUnpacksNativeStringThroughTheSharedListCarrier() {
        val source = output.resolve("CodeUnits.lym")
        Files.writeString(source, """
            import lym.core.*
            public fun prepend(input: String): String #total =
                String(List.cons<Char>('X', input.units))
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source)) }
        val entry = compilation.program("prepend").prepare()
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        val application = generateJvmFixture(checked)
        val returned = application.checked.target.entry.returnExpression
        val pack = assertIs<JvmValue.PackText>(returned)
        val cons = assertIs<JvmValue.ConstructVariant>(pack.units)
        val unpack = assertIs<JvmValue.TextUnits>(cons.fields.last())
        assertEquals(JvmValue.Parameter(0), unpack.text)
        val jar = output.resolve("code-units.jar")
        application.compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            for (input in listOf("", "A😀", "\uD800")) {
                assertEquals("X$input", executable.call(input))
            }
        }
    }

    @Test fun commandLineWrappersInvokeCheckedSpecializationsAtNativeJvmTypes() {
        val source = output.resolve("Wrappers.lym")
        Files.writeString(source, """
            package jvmwrappers
            import lym.core.*
            public fun identity<A: Type>(x: A): A #total #ensures { result == x } = x
            public fun seven(): Nat #total #ensures { result == 7 } = identity(7)
            public fun off(): Bool #total #ensures { result == false } = identity(false)
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source)) }
        val wrappers = listOf(
            Triple("off", Boolean::class.javaPrimitiveType, false),
            Triple("seven", BigInteger::class.java, BigInteger.valueOf(7)),
        )
        for ((name, type, value) in wrappers) {
            val jar = output.resolve("$name.jar")
            val program = compilation.program("jvmwrappers.$name").prepare()
            val generated = GeneratedJvmApplication.generate(CheckedMir.verifyErasure(program, lowerToMir(program)))
            val compiled = generated.compile()
            compiled.writeJar(jar)
            JarFile(jar.toFile()).use { archive ->
                assertEquals(JVM_ENTRY_CLASS, archive.manifest.mainAttributes.getValue("Main-Class"))
                assertContains(archive.getInputStream(archive.getJarEntry(JVM_METADATA_FILE)).bufferedReader().use { it.readText() },
                    "mainClass=$JVM_ENTRY_CLASS")
                assertTrue(archive.getJarEntry("META-INF/lym/LICENSE").size > 0)
            }
            URLClassLoader(arrayOf(jar.toUri().toURL()), javaClass.classLoader).use { loader ->
                val owner = loader.loadClass(JVM_ENTRY_CLASS)
                val entry = owner.getDeclaredMethod("lymEntry")
                assertEquals(type, entry.returnType)
                assertTrue(Modifier.isPrivate(entry.modifiers))
                val helper = owner.getDeclaredMethod("lymEntry_lym_1", type)
                assertTrue(Modifier.isStatic(helper.modifiers))
                assertEquals("result: $value", owner.runJvmMain())
                assertFalse(owner.declaredMethods.any { it.name == "invoke" || it.name == "invokeValue" })
            }
        }
    }

    @Test fun scalarArgumentsUseAnOrdinaryTypedLibraryExport() {
        val source = Files.writeString(Files.createDirectories(output.resolve("nativecall")).resolve("Library.lym"), """
            package nativecall
            import lym.core.*
            public fun select(left: Nat, right: Nat): Nat #total = right
        """.trimIndent())
        val entry = CompilationSession().use { it.check(listOf(source)) }.program("nativecall.select").prepare()
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        assertContains(assertFailsWith<IllegalArgumentException> {
            GeneratedJvmApplication.generate(checked)
        }.message.orEmpty(), "must take no arguments or a single List<String>")

        val jar = output.resolve("library.jar")
        val (_, library, functions) = publishJvmFixtureLibrary(source, output, jar, listOf("nativecall.select"))
        val export = LibrarySnapshot.read(library).exports.getValue(functions["nativecall.select"])
        URLClassLoader(arrayOf(jar.toUri().toURL()), javaClass.classLoader).use { loader ->
            val owner = loader.loadClass(export.getValue("owner"))
            val method = owner.getMethod(export.getValue("method"), BigInteger::class.java, BigInteger::class.java)
            val large = BigInteger.ONE.shiftLeft(100)
            assertEquals(large, method.invoke(null, BigInteger.ZERO, large))
        }
    }
}
