package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class SharedParentProjectionTest {
    @TempDir lateinit var root: Path

    @Test fun transparentViewsShareOneAbstractParentAcrossAPublishedInterface() {
        val producerRoot = root.resolve("producer")
        val provider = producerRoot.resolve("algebra").createDirectories().resolve("Views.lymx")
        provider.writeText("""
            package algebra
            import lym.core.*
            universe u

            public interface Monoid<A: Type u> {
                fun op(x: A, y: A): A
                context val identity: A
                theorem leftUnit(x: A): op(identity, x) == x
                theorem rightUnit(x: A): op(x, identity) == x
                theorem assoc(x: A, y: A, z: A): op(op(x, y), z) == op(x, op(y, z))
            }

            public interface SemiringView<A: Type u>: Monoid<A> {
                context val multiplication: Monoid<A>
            }

            public interface AddGroupView<A: Type u>: Monoid<A> {
                fun neg(x: A): A
                theorem inverse(x: A): parent.op(x, neg(x)) == parent.identity
            }

            public interface RingData<A: Type u> {
                context val addition: Monoid<A>
                context val multiplication: Monoid<A>
                fun neg(x: A): A
                theorem inverse(x: A): addition.op(x, neg(x)) == addition.identity
            }

            public fun <A: Type u> asSemiring(r: RingData<A>): SemiringView<A> #transparent =
                SemiringView.mk<A>(r.addition, r.multiplication)

            public fun <A: Type u> asAddGroup(r: RingData<A>): AddGroupView<A> #transparent =
                AddGroupView.mk<A>(r.addition, r.neg, r.inverse)

            public fun <A: Type u> combine(m: Monoid<A>)(left: A, right: A): A #transparent =
                m.op(left, right)

            public fun <A: Type u> withUnit(context m: Monoid<A>, x: A): A #transparent =
                m.op(x, m.identity)

            public theorem unitLaw<A: Type u>(m: Monoid<A>, x: A): withUnit(m, x) == x by proof {
                @exact(m.rightUnit(x))
            }
        """.trimIndent())
        val archive = root.resolve("views.lymlib")
        val input = CompilationSession().use { session ->
            val published = session.publishInterface(listOf(provider), listOf(producerRoot), archive)
            LogicLibraryInput(archive, published.sha256)
        }
        Files.delete(provider)

        val consumerRoot = root.resolve("consumer")
        val consumer = consumerRoot.resolve("customer").createDirectories().resolve("Diamond.lymx")
        val client = """
            package customer
            import lym.core.*
            import algebra.*
            universe u

            public theorem shared<A: Type u>(r: RingData<A>):
                asSemiring(r).parent == asAddGroup(r).parent by proof { @exact(refl) }

            public theorem reuse<A: Type u>(r: RingData<A>, x: A):
                withUnit(asSemiring(r).parent, x) == x by proof {
                @exact(unitLaw(asAddGroup(r).parent, x))
            }

            public fun <A: Type u> addZero(r: RingData<A>, x: A): A #transparent {
                val add = combine(asSemiring(r).parent)
                return add(x, r.addition.identity)
            }

            public theorem addZeroLaw<A: Type u>(r: RingData<A>, x: A): addZero(r, x) == x by proof {
                @exact(asAddGroup(r).parent.rightUnit(x))
            }

            public fun <A: Type u> explicitChoice(r: RingData<A>, x: A): A =
                withContext(addition = r.addition, multiplication = r.multiplication) {
                    withUnit(addition, withUnit(multiplication, x))
                }
        """.trimIndent()
        CompilationSession(listOf(input)).use { session ->
            fun check(source: String): CheckedCompilation {
                consumer.writeText(source)
                return session.check(listOf(consumer), listOf(consumerRoot))
            }

            val checked = check(client)
            for (name in listOf("customer.shared", "customer.addZeroLaw")) {
                val theorem = checked.selectExport(name)
                val conversion = theorem.owner.replayDependencies(theorem.name)
                assertEquals(emptySet(), conversion.opaqueTheorems)
                assertEquals(emptySet(), conversion.axioms)
            }
            val reuse = checked.selectExport("customer.reuse")
            val application = reuse.owner.replayDependencies(reuse.name)
            assertEquals(setOf(LName("algebra.unitLaw")), application.opaqueTheorems)
            assertEquals(emptySet(), application.axioms)

            val split = client.replace("add(x, r.addition.identity)", "add(x)(r.addition.identity)")
            val regrouped = assertFailsWith<LogicDiagnostic> { check(split) }
            assertContains(regrouped.message.orEmpty(), "parameter group")
            assertEquals(split.lines().indexOfFirst { "add(x)(" in it } + 1, regrouped.span.start.line)

            val wrongParent = client + "\n" + """
                public fun <A: Type u> wrong(r: RingData<A>): AddGroupView<A> =
                    AddGroupView.mk<A>(r.multiplication, r.neg, r.inverse)
            """.trimIndent()
            val conflict = assertFailsWith<LogicDiagnostic> { check(wrongParent) }
            assertContains(conflict.message.orEmpty(), "type mismatch")
            assertEquals(wrongParent.lines().size, conflict.span.start.line)

            val distinct = client.replace("asSemiring(r).parent ==", "asSemiring(r).multiplication ==")
            val unrelated = assertFailsWith<LogicDiagnostic> { check(distinct) }
            assertContains(unrelated.message.orEmpty(), "type mismatch")
            assertEquals(distinct.lines().indexOfFirst { "theorem shared" in it } + 1, unrelated.span.start.line)

            val omitted = client.replace("withUnit(multiplication, x)", "withUnit(x)")
            val ambiguous = assertFailsWith<LogicDiagnostic> { check(omitted) }
            assertContains(ambiguous.message.orEmpty(), "ambiguous lexical context")
            assertContains(ambiguous.message.orEmpty(), "addition")
            assertContains(ambiguous.message.orEmpty(), "multiplication")
            assertEquals(omitted.lines().indexOfFirst { "withUnit(x)" in it } + 1, ambiguous.span.start.line)
        }
    }
}
