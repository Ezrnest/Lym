package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import lymc.testing.testResource
import org.junit.jupiter.api.io.TempDir

class ScopedInstanceTest {
    @TempDir lateinit var root: Path

    @Test fun publishedRulesResolveTheActualSharedDictionaryAndReportDistinctPaths() {
        val producer = root.resolve("producer")
        val provider = producer.resolve("algebra").createDirectories().resolve("Ring.lymx")
        provider.writeText(testResource("fixtures/proofs/polynomial/algebra/Ring.lymx").readText())
        val archive = root.resolve("ring.lymlib")
        val input = CompilationSession().use { session ->
            val published = session.publishInterface(listOf(provider), listOf(producer), archive)
            LogicLibraryInput(archive, published.sha256)
        }
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val file = clientRoot.resolve("customer").createDirectories().resolve("Use.lymx")
        val rules = "instance ringSemiring, instance ringGroup, instance semiringAddition, instance groupAddition"
        val source = """
            package customer
            import lym.core.*
            import algebra.*
            universe u

            public fun small<A: Type>(context s: Semiring<A>): Monoid<A> #transparent = s.addition
            public interface Source<A: Type u> { context val ring: Ring<A> }
            public fun unwrap<A: Type u>(context stored: Source<A>): Ring<A> #transparent = stored.ring

            public fun addZero<A: Type u>(r: Ring<A>, x: A): A #transparent =
                withContext(Source.mk<A>(r), instance unwrap, $rules) {
                    withUnit(x)
                }

            public theorem addZeroLaw<A: Type u>(r: Ring<A>, x: A): addZero(r, x) == x by proof {
                @exact(asAddGroup(r).rightUnit(x))
            }

            public fun preferExact<A: Type u>(s: Semiring<A>, x: A): A #transparent =
                withContext(s, chosen = s.addition, instance semiringProduct) { withUnit(x) }

            public theorem exactLaw<A: Type u>(s: Semiring<A>, x: A): preferExact(s, x) == withUnit(s.addition, x) by proof {
                @exact(refl)
            }

            public fun preferInner<A: Type u>(context m: Monoid<A>, s: Semiring<A>, x: A): A #transparent =
                withContext(s) { withContext(instance semiringProduct) { withUnit(x) } }

            public theorem innerLaw<A: Type u>(s: Semiring<A>, x: A):
                preferInner(s.addition, s, x) == withUnit(s.multiplication, x) by proof { @exact(refl) }

            public ghost fun wide<A: Type 1>(s: Semiring<A>, x: A): A =
                withContext(s) { withContext(instance small, instance semiringProduct) { withUnit(x) } }

            public ghost fun explicit<A: Type u>(s: Semiring<A>, x: A): A =
                withContext(s) { withContext(instance semiringAddition, instance semiringProduct) { withUnit(s.addition, x) } }
        """.trimIndent()
        CompilationSession(listOf(input)).use { compiler ->
            fun check(text: String): CheckedCompilation {
                file.writeText(text)
                return compiler.check(listOf(file), listOf(clientRoot))
            }
            fun reject(before: String, after: String, vararg reasons: String) {
                assertContains(source, before)
                val invalid = source.replace(before, after)
                val failure = assertFailsWith<LogicDiagnostic> { check(invalid) }
                for (reason in reasons) assertContains(failure.message.orEmpty(), reason)
                assertEquals(invalid.lines().indexOfFirst { "withUnit(x)" in it } + 1, failure.span.start.line)
            }
            val checked = check(source)
            for (name in listOf("addZeroLaw", "exactLaw", "innerLaw")) {
                val law = checked.selectExport("customer.$name")
                val report = law.owner.replayDependencies(law.name)
                assertEquals(emptySet<LName>(), report.opaqueTheorems)
                assertEquals(emptySet<LName>(), report.axioms)
            }
            reject("instance groupAddition", "instance semiringProduct",
                "ambiguous lexical context", "algebra.semiringAddition", "algebra.semiringProduct", "algebra.ringSemiring")
            reject("instance ringSemiring, instance ringGroup,", "",
                "missing lexical context", "algebra.semiringAddition", "algebra.Semiring")
            reject(", $rules", "",
                "missing lexical context", "algebra.Monoid")
            check(source)
        }
    }

    @Test fun updatingAnEnabledProjectionRechecksTheFormerlyUniqueChoice() {
        val file = root.resolve("client").createDirectories().resolve("Projection.lymx")
        val source = """
            package client
            public interface Tag { context val key: Nat }
            public interface PairOfTags { context val first: Tag context val second: Tag }
            public fun left(context p: PairOfTags): Tag #transparent = p.first
            public fun other(context p: PairOfTags): Tag #transparent = p.first
            public fun key(context t: Tag): Nat #transparent = t.key
            public fun use(p: PairOfTags): Nat #transparent =
                withContext(p, instance left, instance other) { key() }
            public theorem checked(p: PairOfTags): use(p) == p.first.key by proof { @exact(refl) }
        """.trimIndent()
        val changed = source.replace("other(context p: PairOfTags): Tag #transparent = p.first",
            "other(context p: PairOfTags): Tag #transparent = p.second")
        fun check(compiler: CompilationSession, text: String) {
            file.writeText(text)
            compiler.check(listOf(file), listOf(root)).modules.single().replay(LName("client.checked"))
        }
        fun conflict(compiler: CompilationSession): String {
            val failure = assertFailsWith<LogicDiagnostic> { check(compiler, changed) }
            val message = failure.message.orEmpty()
            assertContains(message, "ambiguous lexical context")
            assertContains(message, "client.left")
            assertContains(message, "client.other")
            return message
        }
        CompilationSession().use { compiler ->
            check(compiler, source)
            val incremental = conflict(compiler)
            assertEquals(incremental, CompilationSession().use(::conflict))
            check(compiler, changed.replace(", instance other", ""))
            check(compiler, source)
        }
    }

    @Test fun recursiveRulesAreLexicalAndBounded() {
        val file = root.resolve("client").createDirectories().resolve("Rules.lymx")
        val prefix = """
            package client
            import lym.core.*
            public interface Tag<A: Type> { context val key: Nat }
            public interface Box<A: Type> { context val value: Tag<A> }
            public fun make<A: Type>(context t: Tag<A>): Box<A> #transparent = Box.mk<A>(t)
            public fun take<A: Type>(context b: Box<A>): Tag<A> #transparent = b.value
            public fun deeper<A: Type>(context t: Tag<List<A>>): Tag<A> = Tag.mk<A>(t.key)
            public fun read(context t: Tag<Nat>): Nat #transparent = t.key
            public fun ordinary(t: Tag<Nat>): Tag<Nat> = t
            public fun unrelated<A: Type>(context t: Tag<A>): Tag<Nat> = Tag.mk<Nat>(t.key)
            public fun select(x: Nat): Nat #transparent = x
            public fun select(x: Nat, context t: Tag<Nat>): Nat #transparent = t.key
            public fun zero(): Tag<Nat> #transparent = Tag.mk<Nat>(0)
            public fun one(): Tag<Nat> #transparent = Tag.mk<Nat>(1)
            public fun flag(): Tag<Bool> #transparent = Tag.mk<Bool>(2)
        """.trimIndent()
        CompilationSession().use { compiler ->
            fun check(declaration: String) {
                file.writeText("$prefix\n$declaration")
                compiler.check(listOf(file), listOf(root))
            }
            fun reject(declaration: String, vararg reasons: String) {
                val failure = assertFailsWith<LogicDiagnostic> { check(declaration) }
                for (reason in reasons) assertContains(failure.message.orEmpty(), reason)
            }
            val cycle = "withContext(instance make, instance take) { read() }"
            reject("public fun cycle(): Nat = $cycle", "instance search cycle", "client.take", "client.make")
            reject("public fun outer(context t: Tag<Nat>): Nat = $cycle", "instance search cycle")
            reject("public fun overloaded(): Nat = withContext(instance make, instance take) { select(3) }",
                "instance search cycle")
            reject("public fun grow(): Nat = withContext(instance deeper) { read() }",
                "instance search budget exhausted", "client.deeper")
            reject("public fun bad(): Nat = withContext(instance ordinary) { read() }", "only context parameters")
            reject("public fun bad(): Nat = withContext(instance unrelated) { read() }", "generic arguments")
            reject("public fun bad(): Nat = withContext(instance zero, instance one) { read() }",
                "ambiguous lexical context", "client.zero", "client.one")
            reject("public fun bad(a: Box<Nat>, b: Box<Nat>): Nat = withContext(left = a, right = b, instance take) { read() }",
                "ambiguous lexical context", "client.take(left)", "client.take(right)")
            reject("public fun bad(b: Box<Nat>): Nat { val x = withContext(b, instance take) { read() } return read() }",
                "missing lexical context")
            check("public fun good(t: Tag<Nat>): Nat = withContext(t, instance make, instance take) { read() }")
            check("public fun fallback(context t: Tag<Nat>): Nat = withContext(instance take) { read() }")
            check("""
                public fun choose(): Nat #transparent =
                    withContext(instance flag, instance one, instance one) { select(3) }
                public theorem actual(): choose() == 1 by proof { @exact(refl) }
            """.trimIndent())
        }
    }
}
