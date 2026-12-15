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

class FunctorUniverseInterfaceTest {
    @TempDir lateinit var root: Path

    @Test fun importedComponentsKeepFourIndependentUniverseArguments() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("category").createDirectories().resolve("Types.lymx")
        provider.writeText(testResource("fixtures/proofs/structures/category/Category.lymx").readText())
        val archive = root.resolve("category.lymi")
        val input = CompilationSession().use { publisher ->
            val published = publisher.publishInterface(listOf(provider), listOf(providerRoot), archive)
            LogicLibraryInput(archive, published.sha256)
        }
        Files.delete(provider)

        val clientRoot = root.resolve("customer")
        val client = clientRoot.resolve("client").createDirectories().resolve("Use.lymx")
        val source = """
            package client
            import lym.core.*
            import category.Category
            import category.Functor
            import category.NatTrans
            import category.componentAt as atPoint
            import category.identityAt
            import category.wideObjects as objectIdentity
            import category.wideArrows
            import category.guardedArrows
            import category.guardedTarget
            import category.through as across
            universe w, z

            public theorem separate<C: Category.{w, z}, D: Category.{w, z}, E: Category.{max(z, w), 0}>(
                G: Functor<D, E>, F: Functor<C, D>, x: C.obj):
                across(G, F, x) == across.{w, z, w, z}<C, D, E>(G, F, x) by proof { @exact(refl) }
            public ghost fun collapsed<C: Category.{w, w}, D: Category.{w, w}, E: Category.{w, 0}>(
                G: Functor<D, E>, F: Functor<C, D>, x: C.obj): E.obj = across.{w, w, 0, w}(G, F, x)
            public ghost fun other<C: Category.{w, w}, D: Category.{w, w}, E: Category.{w, 0}>(
                G: Functor<D, E>, F: Functor<C, D>, x: C.obj): E.obj = across.{w, w, w, 0}(G, F, x)

            ${compare("small", 0, 0, 0, 0)}
            ${compare("differentEnds", 0, 0, 1, 1)}
            ${compare("mixed", 0, 3, 2, 1)}

            public ghost fun functorType(C: Category.{0, 3}, D: Category.{2, 1}): Type 3 = Functor<C, D>
            public ghost fun transformationType<C: Category.{0, 3}, D: Category.{2, 1}>(
                F: Functor<C, D>, G: Functor<C, D>): Type 1 = NatTrans<C, D, F, G>

            public theorem merged(C: Category.{2, 0}, x: C.obj):
                identityAt.{1, 2}(C, x) == C.id(x) by proof { @exact(refl) }

            public theorem maximumFirst(C: Category.{2, 1}, x: C.obj):
                objectIdentity(C, x) == objectIdentity.{1, 2}(C, x) by proof { @exact(refl) }
            public theorem maximumLast(C: Category.{1, 2}, x: C.obj):
                wideArrows(C, x) == wideArrows.{1, 2}(C, x) by proof { @exact(refl) }
            public theorem maximumReached(C: Category.{2, 2}, x: C.obj):
                objectIdentity.{2, 1}(C, x) == C.id(x) by proof { @exact(refl) }

            public theorem symbolicFirst(C: Category.{w + 1, w}, x: C.obj):
                objectIdentity(C, x) == objectIdentity.{w, w + 1}(C, x) by proof { @exact(refl) }
            public theorem symbolicLast(C: Category.{w, w + 1}, x: C.obj):
                wideArrows(C, x) == wideArrows.{w, w + 1}(C, x) by proof { @exact(refl) }
            public theorem independentBound(C: Category.{max(w + 1, z), w}, x: C.obj):
                objectIdentity(C, x) == objectIdentity.{w, max(w + 1, z)}(C, x) by proof { @exact(refl) }
            public theorem symbolicReached(C: Category.{w + 1, w + 1}, x: C.obj):
                objectIdentity.{w + 1, w}(C, x) == C.id(x) by proof { @exact(refl) }

            public theorem conditionalFirst(C: Category.{imax(w + 1, w), w}, x: C.obj):
                objectIdentity(C, x) == objectIdentity.{w, imax(w + 1, w)}(C, x) by proof { @exact(refl) }
            public ghost fun conditionalLeft(C: Category.{w, imax(w + 1, w)}, x: C.obj): C.hom(x, x) =
                guardedArrows.{w, w + 1}(C, x)
            public theorem positiveGuard(C: Category.{w + 1, w + 1 + 1}, x: C.obj):
                guardedArrows(C, x) == guardedArrows.{w + 1, w + 1 + 1}(C, x) by proof { @exact(refl) }
            public ghost fun possibleZero(C: Category.{w, w}, x: C.obj): C.hom(x, x) = guardedArrows.{w, 0}(C, x)
            public theorem sameGuard(C: Category.{w, w}, x: C.obj):
                guardedTarget(C, x) == guardedTarget.{w, w}(C, x) by proof { @exact(refl) }
            public ghost fun smaller(C: Category.{w, imax(w, z)}, x: C.obj): C.hom(x, x) =
                guardedTarget.{w, z}(C, x)
            public ghost fun larger(C: Category.{w, imax(w, z)}, x: C.obj): C.hom(x, x) =
                guardedTarget.{w, imax(w, z)}(C, x)
        """.trimIndent()
        client.writeText(source)
        CompilationSession(listOf(input)).use { session ->
            val checked = session.check(listOf(client), listOf(clientRoot)).modules.single()
            val theorems = listOf(
                "separate", "sameGuard",
                "small", "differentEnds", "mixed", "merged", "maximumFirst", "maximumLast", "maximumReached",
                "symbolicFirst", "symbolicLast", "independentBound", "symbolicReached", "conditionalFirst", "positiveGuard",
            )
            for (name in theorems) {
                val theorem = LName("client.$name")
                checked.replay(theorem)
                assertEquals(emptySet<LName>(), checked.axiomsOf(theorem))
            }

            fun rejectSource(invalid: String, reason: String): LogicDiagnostic {
                client.writeText(invalid)
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(clientRoot)) }
                assertContains(failure.message.orEmpty(), reason)
                return failure
            }
            fun reject(original: String, replacement: String, reason: String) {
                rejectSource(source.replace(original, replacement), reason)
            }
            reject("identityAt.{1, 2}", "identityAt", "unresolved universe")
            reject("across.{w, w, 0, w}", "across", "missing positions 3, 4")
            reject("across.{w, z, w, z}", "across.{w, z, z, w}", "type mismatch")
            reject("objectIdentity.{2, 1}", "objectIdentity", "unresolved universe")
            reject("objectIdentity.{w + 1, w}", "objectIdentity", "missing positions 2")
            reject("guardedArrows.{w, 0}", "guardedArrows", "missing positions 2")
            reject("guardedArrows.{w, w + 1}", "guardedArrows", "missing positions 2")
            reject("guardedTarget.{w, z}", "guardedTarget", "missing positions 2")
            reject("atPoint.{0, 3, 2, 1}", "atPoint.{0, 3, 2, 0}", "type mismatch")
            reject("Type 3 = Functor", "Type 2 = Functor", "type mismatch")
            reject("Type 1 = NatTrans", "Type 0 = NatTrans", "type mismatch")

            // Isolate the inferred call so a malformed explicit comparison cannot cause the rejection.
            fun conflict(levels: String, call: String) {
                val invalid = source + "\npublic ghost fun bad(C: Category.{$levels}, x: C.obj): C.hom(x, x) = $call(C, x)"
                val failure = rejectSource(invalid, "incompatible universe arguments")
                assertEquals(invalid.lines().size, failure.span.start.line)
                assertContains(failure.message.orEmpty(), "argument 1 'C' at ${invalid.lines().size}:")
                val maximum = if (call == "objectIdentity") 1 else 2
                assertContains(failure.message.orEmpty(), "(category.Category level $maximum)")
                assertContains(failure.message.orEmpty(), "expected result (category.Category.hom level ${3 - maximum})")
                if (levels == "w, max(w, z)") {
                    assertContains(failure.message.orEmpty(), "requires imax(?2, ?1) = max(w, z)")
                    assertContains(failure.message.orEmpty(), "requires ?1 = w")
                }
            }
            conflict("w + 1, w + 1 + 1", "objectIdentity")
            conflict("w + 1 + 1, w + 1", "wideArrows")
            // With w = 0, imax(v, w) is zero even when v is positive.
            conflict("w, w + 1", "guardedArrows")
            conflict("w, max(w, z)", "guardedArrows")

            fun rejectCall(declaration: String) {
                val invalid = "package client\nimport category.*\npublic ghost fun $declaration"
                val failure = rejectSource(invalid, "type mismatch")
                assertEquals(3, failure.span.start.line)
            }
            // The middle endpoints have identical universes but are distinct terms.
            rejectCall("bad(C: Category.{0, 3}, D: Category.{2, 1}, X: Category.{2, 1}, E: Category.{1, 0}, " +
                "F: Functor<C, D>, G: Functor<X, E>): Functor<C, E> = composeFunctor<C, D, E>(G, F)")
            rejectCall("bad(C: Category.{0, 3}, D: Category.{2, 1}, E: Category.{1, 0}, " +
                "F: Functor<C, D>, G: Functor<D, E>): Functor<C, E> = composeFunctor.{0, 3, 2, 0, 1, 0}<C, D, E>(G, F)")
            rejectCall("bad(C: Category.{0, 3}, D: Category.{2, 1}, F: Functor<C, D>, G: Functor<C, D>, " +
                "a: NatTrans<C, D, F, G>): NatTrans<C, D, F, G> = composeTrans<C, D, F, G, G>(a, a)")
            rejectCall("bad(C: Category.{0, 3}, D: Category.{2, 1}, F: Functor<C, D>, G: Functor<C, D>, " +
                "a: NatTrans<C, D, F, G>): NatTrans<C, D, F, G> = NatTrans<C, D, F, G>(a.component)")

            val category = testResource("fixtures/proofs/structures/client/FunctorCategory.lymx").readText()
            client.writeText(category)
            val laws = session.check(listOf(client), listOf(clientRoot)).modules.single()
            val constructive = listOf(
                "compositeLevels", "preservesIdentity", "preservesComposition", "functorLeftId", "functorRightId",
                "functorAssoc", "identityComponent", "compositeComponent", "componentExt", "conditionalGuard",
                "separateBounds", "unshiftedGuard",
            )
            val extensional = listOf("transExt", "transLeftId", "transRightId", "transAssoc")
            val funExt = LName("lym.logic.extensionality.function.funExt")
            for (name in constructive + extensional) {
                val theorem = LName("client.$name")
                laws.replay(theorem)
                assertEquals(if (name in extensional) setOf(funExt) else emptySet(), laws.axiomsOf(theorem), name)
            }
            assertEquals(setOf(funExt), laws.axiomsOf(LName("client.functorCategory")))
            val missing = rejectSource(category.replace("import $funExt", ""), "funExt")
            assertEquals(category.lineSequence().indexOfFirst { "funExt<" in it } + 1, missing.span.start.line)
        }
    }

    private fun compare(name: String, uC: Int, vC: Int, uD: Int, vD: Int) = """
            public theorem $name<C: Category.{$uC, $vC}, D: Category.{$uD, $vD}, F: Functor<C, D>, G: Functor<C, D>>(
                t: NatTrans<C, D, F, G>, x: C.obj):
                atPoint(t, x) == atPoint.{$uC, $vC, $uD, $vD}<C, D, F, G>(t, x) by proof { @exact(refl) }
        """.trim()
}
