package lymc.backend.jvm

import java.math.BigInteger
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import lymc.backend.jvm.ir.JvmCommandResult
import lymc.backend.jvm.ir.JvmCommandScalar
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.lowering.lowerJvmCommandResult
import lymc.backend.jvm.validation.CheckedJvmCommandLine
import lymc.backend.jvm.validation.CheckedJvmReturn
import lymc.erasure.lowerToMir
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedMir
import org.junit.jupiter.api.io.TempDir

class JvmArrayReadValidationTest {
    @TempDir lateinit var root: Path

    @Test fun preservesNativeArraysInStructuredResults() {
        val source = root.resolve("results/Entry.lymx")
        source.parent.createDirectories()
        source.writeText("""
            package results
            import lym.core.*
            import lym.collections.array.*

            private fun flag(i: Index<2>): Bool #total = when (i.value.toNat) {
                case Nat.Zero => true
                case Nat.Succ(_) => false
            }

            public fun entry(): Pair<Array<Bool,2>, Pair<Array<Pair<Nat,Bool>,2>, Pair<Array<Nat,0>, List<Unit>>>> #total =
                (tabulate<Bool>(2, { i: Index<2> -> flag(i) }),
                 (tabulate<Pair<Nat,Bool>>(2, { i: Index<2> -> (i.value.toNat,flag(i)) }),
                  (tabulate<Nat>(0, { ignored: Index<0> -> 0 }), [unit, unit])))
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = compilation.program("results.entry").prepare()
        val application = generateJvmFixture(CheckedMir.verifyErasure(entry, lowerToMir(entry)))
        val checked = (application.checked as CheckedJvmReturn)
        val plan = assertIs<JvmCommandResult.Record>(lowerJvmCommandResult(checked.input, checked.config))
        val nested = assertIs<JvmCommandResult.Record>(plan.fields[1].result)
        val records = assertIs<JvmCommandResult.NativeArray>(nested.fields[0].result)
        val item = assertIs<JvmCommandResult.Record>(records.element)
        val firstField = item.fields[0].copy(result = JvmCommandResult.Scalar(JvmCommandScalar.BOOL))
        val wrongItem = JvmCommandResult.Record(item.layout, item.format, listOf(firstField, item.fields[1]))
        val wrongArray = nested.fields[0].copy(result = records.copy(element = wrongItem))
        val wrongNested = JvmCommandResult.Record(nested.layout, nested.format, listOf(wrongArray, nested.fields[1]))
        val candidate = JvmCommandResult.Record(plan.layout, plan.format, listOf(plan.fields[0], plan.fields[1].copy(result = wrongNested)))
        val rejected = assertFailsWith<IllegalArgumentException> { CheckedJvmCommandLine.verify(checked, candidate) }
        assertContains(rejected.message.orEmpty(), "JVM result encoding changes the checked scalar")

        val jar = root.resolve("arrays.jar")
        application.compile().writeJar(jar)
        withJvmFixture(jar) { loaded ->
            assertEquals("(Array(true, false), (Array((0, true), (1, false)), (Array(), [unit, unit])))", loaded.display())
        }
    }

    @Test fun executesBothCheckedPositionsAndRejectsChangingTheRead() {
        val source = root.resolve("positions/Read.lymx")
        source.parent.createDirectories()
        source.writeText("""
            package positions
            import lym.core.*
            import lym.collections.array.*

            private fun sample(): Array<Bool, 2> #transparent = tabulate<Bool>(2, { i: Index<2> -> when (i.value.toNat) {
                case Nat.Zero => true
                case Nat.Succ(_) => false
            } })
            public fun first(): Bool #ensures { result == true } = sample().getIndexed(Index<2>(0, True.intro))
            public fun second(): Bool #ensures { result == false } = sample().getIndexed(Index<2>(1, True.intro))

            private fun upperBound<n: Size>(i: Index<n>): Size #transparent = n
            private fun supplied(n: Size, i: Index<n>): Size #transparent = upperBound(i)
            public fun one(): Size = supplied(1, Index<1>(0, True.intro))
            public fun two(): Size = supplied(2, Index<2>(0, True.intro))
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        fun checkedEntry(name: String): CheckedMir {
            val entry = compilation.program("positions.$name").prepare()
            return CheckedMir.verifyErasure(entry, lowerToMir(entry))
        }
        val first = checkedEntry("first")
        val firstApplication = generateJvmFixture(first)
        val jvm = (firstApplication.checked as CheckedJvmReturn)
        val method = jvm.target.functions.single { it.returnExpression is JvmValue.ReadArray }
        val nativeRead = assertIs<JvmValue.ReadArray>(method.returnExpression)
        // The wrapper still passes 0. Only the JVM read uses 1.
        val wrongIndex = JvmValue.SizeFromNatural(JvmValue.Natural(BigInteger.ONE))
        val changedMethod = method.withReturnExpression(nativeRead.copy(index = wrongIndex))
        val jvmCandidate = JvmProgram(jvm.target.functions.map { if (it === method) changedMethod else it },
            jvm.target.externals)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmReturn.verify(first, jvmCandidate, jvm.config)
        }.message.orEmpty(), "changes the returned operand")

        for ((name, result) in listOf("first" to "true", "second" to "false", "one" to "1", "two" to "2")) {
            val application = if (name == "first") firstApplication else generateJvmFixture(checkedEntry(name))
            val jar = root.resolve("$name.jar")
            application.compile().writeJar(jar)
            withJvmFixture(jar) { loaded -> assertEquals(result, loaded.display(), name) }
        }
    }
}
