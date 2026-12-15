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

    @Test fun predicateAndTypeFamilyFieldsEraseWithoutMovingTheOperatorBetweenThem() {
        val source = root.resolve("filtering").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package filtering
            import lym.core.*
            public interface Step<A: Type> {
                fun allowed(x: A, y: A): Prop
                fun next(x: A): A
                fun carrier(x: A): Type
                theorem valid(x: A): allowed(x, next(x))
                fun after(x: A): A
            }
            private fun dictionary(): Step<Nat> #total = Step.mk<Nat>(
                { x, y -> Nat.Succ(x) == y }, { x -> Nat.Succ(x) }, { x -> Nat },
                { x -> eqRefl(Nat.Succ(x)) }, { x -> Nat.Succ(Nat.Succ(x)) })
            private fun applyStep<A: Type>(context s: Step<A>, x: A): Pair<A, A> #total =
                Pair<A, A>(s.next(x), s.after(x))
            public fun entry(n: Nat): Pair<Nat, Nat> #nothrow {
                val s = dictionary()
                return withContext(s) { applyStep(n) }
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("filtering.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("filtering.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(1, 2)", runtime.display(0))
            assertEquals("(8, 9)", runtime.display(7))
        }
    }

    @Test fun infixDictionaryBetweenTheTwoOperandsPreservesTheirOrderAndInferredOutput() {
        checkInfixOrder("""
            public interface Add<A: Type, out R: Type> { fun combine(x: A, y: A): R }
            private operator("+", infixl) fun applyAdd<A: Type, R: Type>(
                x: A, context add: Add<A, R>, y: A): R #total = add.combine(x, y)
        """)
    }

    @Test fun aProjectedOperatorEvaluatesTheOperandsExactlyOnceInOrder() {
        checkInfixOrder("""
            public interface Add<A: Type, out R: Type> { operator("+") fun combine(x: A, y: A): R }
        """)
    }

    private fun checkInfixOrder(operation: String) {
        val source = root.resolve("infixop").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package infixop
            import lym.core.*
            $operation
            private class Counter(var n: Nat)
            private fun next(cell: Counter): Nat #nothrow {
                val value = cell.n
                cell.n = Nat.Succ(value)
                return value
            }
            public fun entry(n: Nat): Pair<Pair<Nat, Nat>, Nat> #nothrow {
                val cell = Counter(n)
                val dictionary = Add.mk<Nat, Pair<Nat, Nat>>({ x: Nat, y: Nat -> Pair<Nat, Nat>(x, y) })
                return withContext(dictionary) {
                    val both = next(cell) + next(cell)
                    Pair<Pair<Nat, Nat>, Nat>(both, cell.n)
                }
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("infixop.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("infixop.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("((0, 1), 2)", runtime.display(0))
            assertEquals("((7, 8), 9)", runtime.display(7))
        }
    }

    @Test fun omittedOutputsUseTheSameDictionaryWithoutEvaluatingWrittenOperandsTwice() {
        val source = root.resolve("outputs").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package outputs
            import lym.core.*
            public interface Reader<C: Type, out A: Type> { fun read(x: C): A }
            private fun fetch<C: Type, A: Type>(x: C, context reader: Reader<C, A>): A #total = reader.read(x)
            private fun fetchEffect<C: Type, A: Type>(x: C, context reader: Reader<C, A>): A #nothrow {
                return reader.read(x)
            }
            private class Counter(var n: Nat)
            private fun next(cell: Counter): Nat #nothrow {
                val value = cell.n
                cell.n = Nat.Succ(value)
                return value
            }
            public fun entry(n: Nat): Pair<Nat, Pair<Nat, Pair<Nat, Nat>>> #nothrow {
                val cell = Counter(n)
                val dict = Reader.mk<Nat, Nat>({ x: Nat -> Nat.Succ(x) })
                return withContext(dict) {
                    val before = fetch(next(cell))
                    val after = fetchEffect(x = next(cell))
                    val direct = dict.read(next(cell))
                    Pair<Nat, Pair<Nat, Pair<Nat, Nat>>>(before, Pair<Nat, Pair<Nat, Nat>>(after,
                        Pair<Nat, Nat>(direct, cell.n)))
                }
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("outputs.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("outputs.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(8, (9, (10, 10)))", runtime.display(7))
            assertEquals("(1, (2, (3, 3)))", runtime.display(0))
        }
    }

    @Test fun inferringAParentFromAnEffectfulResultConsumesOneReply() {
        val source = root.resolve("parent").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package parent
            import lym.core.*
            public interface Slot<A: Type> { val item: A }
            public interface Middle<A: Type>: Slot<A> { val other: A }
            public interface Extended<A: Type>: Middle<A> {}
            private fun read<A: Type>(context slot: Slot<A>): A #total = slot.item
            private fun apply<A: Type>(f: A -> A, slot: Slot<A>): A #total = f(slot.item)
            private class Counter(var n: Nat)
            private fun next(cell: Counter): Extended<Nat> #nothrow {
                val value = cell.n
                cell.n = Nat.Succ(value)
                return Extended.mk<Nat>(Middle.mk<Nat>(Slot.mk<Nat>(value), cell.n))
            }
            public fun entry(n: Nat): Pair<Nat, Pair<Nat, Nat>> #nothrow {
                val cell = Counter(n)
                val first = read(next(cell))
                val second = apply({ x -> x }, next(cell))
                return Pair<Nat, Pair<Nat, Nat>>(first, Pair<Nat, Nat>(second, cell.n))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("parent.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("parent.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(0, (1, 2))", runtime.display(0))
            assertEquals("(7, (8, 9))", runtime.display(7))
        }
    }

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

    @Test fun parentProjectionsAndBuilderPremisesUseTheSameSavedReceiver() {
        val source = root.resolve("parents").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package parents
            import lym.core.*
            import lym.math.nat.plus
            public interface Seed<A: Type> { context val item: A }
            public interface Wrap<A: Type>: Seed<A> { context val other: Seed<A> }
            public interface Outer<A: Type>: Wrap<A> as selected {}
            public interface Copy<A: Type> { context val stored: A }
            public fun save<A: Type>(context value: Seed<A>): Copy<A> #total = Copy.mk<A>(value.item)
            public fun read(context value: Seed<Nat>): Nat #total = value.item
            private class Counter(var n: Nat)
            private fun next(cell: Counter): Outer<Nat> #nothrow {
                val value = cell.n
                cell.n = Nat.Succ(value)
                return Outer.mk<Nat>(Wrap.mk<Nat>(Seed.mk<Nat>(value), Seed.mk<Nat>(cell.n)))
            }
            private fun add(cell: Counter, context value: Seed<Nat>, context copy: Copy<Nat>): Nat #nothrow {
                cell.n = plus(cell.n, plus(value.item, copy.stored))
                return cell.n
            }
            public fun entry(n: Nat): Pair<Nat, Nat> #nothrow {
                val cell = Counter(n)
                return withContext(from = next(cell), instance save) {
                    val before = read()
                    val after = add(cell)
                    Pair<Nat, Nat>(before, after)
                }
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("parents.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("parents.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(7, 22)", runtime.display(7))
            assertEquals("(0, 1)", runtime.display(0))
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
