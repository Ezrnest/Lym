package lymc.backend.jvm

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import lymc.erasure.lowerEffectToMir
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class JvmScopedInstanceTest {
    @TempDir lateinit var root: Path

    @Test fun distinctRolesPreserveTheOrderAndIdentityOfBothValues() {
        val source = root.resolve("roles").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package roles
            import lym.core.*
            public interface Slot<A: Type> { context val item: A }
            public interface Both<A: Type>: Slot<A> as left, Slot<A> as right {}
            public interface Next<A: Type, first: Slot<A>> { context val second: Slot<A> }
            public interface Linked<A: Type>: Slot<A> as first, Next<A, first> as rest {}
            private fun link<A: Type>(a: Slot<A>, b: Slot<A>): Linked<A> #total =
                Linked.mk<A>(a, Next.mk<A, a>(b))
            private class Counter(var n: Nat)
            private fun next(cell: Counter): Slot<Nat> #nothrow {
                val value = cell.n
                cell.n = Nat.Succ(value)
                return Slot.mk<Nat>(value)
            }
            public fun entry(n: Nat): Pair<Nat, Nat> #nothrow {
                val cell = Counter(n)
                val pair = Both.mk<Nat>(next(cell), next(cell))
                val linked = link(pair.right, pair.left)
                return Pair<Nat, Nat>(linked.first.item, linked.rest.second.item)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("roles.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("roles.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(8, 7)", runtime.display(7))
            assertEquals("(1, 0)", runtime.display(0))
        }
    }

    @Test fun nestedBuildersUseTheSavedInputAcrossPureAndEffectCalls() {
        val source = root.resolve("dictionary").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package dictionary
            import lym.core.*
            import lym.math.nat.plus

            public interface Seed<A: Type> { context val item: A }
            public interface Wrap<A: Type> { context val seed: Seed<A> }
            public interface Extra<A: Type> { context val seed: Seed<A> }
            public interface Info<A: Type> {
                context val wrap: Wrap<A>
                context val extra: Extra<A>
            }
            public fun wrap<A: Type>(context s: Seed<A>): Wrap<A> #total = Wrap.mk<A>(s)
            public fun extra(context s: Seed<Nat>): Extra<Nat> #total = Extra.mk<Nat>(Seed.mk<Nat>(Nat.Succ(s.item)))
            public fun build<A: Type>(context w: Wrap<A>, context e: Extra<A>): Info<A> #total = Info.mk<A>(w, e)
            public fun read(context info: Info<Nat>): Nat #total = info.wrap.seed.item
            public fun pure(s: Seed<Nat>): Nat #total = withContext(s, instance wrap, instance extra, instance build) { read() }

            private class Counter(var value: Nat)
            private fun next(cell: Counter): Seed<Nat> #nothrow {
                val n = cell.value
                cell.value = Nat.Succ(n)
                return Seed.mk<Nat>(n)
            }
            private fun change(cell: Counter, context info: Info<Nat>): Nat #nothrow {
                cell.value = plus(cell.value, info.extra.seed.item)
                return cell.value
            }
            public fun entry(n: Nat): Pair<Nat, Nat> #nothrow {
                val cell = Counter(n)
                return withContext(s = next(cell), instance wrap, instance extra, instance build) {
                    val first = read()
                    val changed = change(cell)
                    Pair<Nat, Nat>(plus(first, pure(s)), changed)
                }
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("dictionary.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("dictionary.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(14, 16)", runtime.display(7))
            assertEquals("(0, 2)", runtime.display(0))
        }
    }
}
