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

class FunctorUniverseInterfaceTest {
    @TempDir lateinit var root: Path

    @Test fun importedComponentsKeepFourIndependentUniverseArguments() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("category").createDirectories().resolve("Types.lymx")
        // Only the fields needed to distinguish the universes of a functor and a transformation.
        provider.writeText("""
            package category
            import lym.core.*
            universe uC, vC, uD, vD

            public inductive class Category(
                obj: Type uC,
                hom: (obj, obj) -> Type vC,
                id: (x: obj) -> hom(x, x),
                compose: (x: obj, y: obj, z: obj, hom(y, z), hom(x, y)) -> hom(x, z)
            ): Type max(uC + 1, vC + 1)

            public inductive class Functor<C: Category.{uC, vC}, D: Category.{uD, vD}>(
                onObj: C.obj -> D.obj,
                onHom: (x: C.obj, y: C.obj, C.hom(x, y)) -> D.hom(onObj(x), onObj(y)),
                preservesId: (x: C.obj) -> onHom(x, x, C.id(x)) == D.id(onObj(x))
            ): Type max(max(uC, vC), max(uD, vD))

            public inductive class NatTrans<C: Category.{uC, vC}, D: Category.{uD, vD}, F: Functor<C, D>, G: Functor<C, D>>(
                component: (x: C.obj) -> D.hom(F.onObj(x), G.onObj(x)),
                natural: (x: C.obj, y: C.obj, f: C.hom(x, y)) ->
                    D.compose(F.onObj(x), F.onObj(y), G.onObj(y), component(y), F.onHom(x, y, f)) ==
                    D.compose(F.onObj(x), G.onObj(x), G.onObj(y), G.onHom(x, y, f), component(x))
            ): Type max(uC, vD)

            public ghost fun componentAt<C: Category.{uC, vC}, D: Category.{uD, vD}, F: Functor<C, D>, G: Functor<C, D>>(
                t: NatTrans<C, D, F, G>, x: C.obj): D.hom(F.onObj(x), G.onObj(x)) #transparent =
                    t.component(x)

            public ghost fun identityAt(C: Category.{max(uC, vC), 0}, x: C.obj): C.hom(x, x) #transparent = C.id(x)
            public ghost fun wideObjects(C: Category.{max(uC, vC), uC}, x: C.obj): C.hom(x, x) #transparent = C.id(x)
            public ghost fun wideArrows(C: Category.{uC, max(uC, vC)}, x: C.obj): C.hom(x, x) #transparent = C.id(x)
            public ghost fun guardedArrows(C: Category.{uC, imax(vC, uC)}, x: C.obj): C.hom(x, x) = C.id(x)
        """.trimIndent())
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
            universe w, z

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

            public theorem positiveGuard(C: Category.{w + 1, w + 1 + 1}, x: C.obj):
                guardedArrows(C, x) == guardedArrows.{w + 1, w + 1 + 1}(C, x) by proof { @exact(refl) }
            public ghost fun possibleZero(C: Category.{w, w}, x: C.obj): C.hom(x, x) = guardedArrows.{w, 0}(C, x)
        """.trimIndent()
        client.writeText(source)
        CompilationSession(listOf(input)).use { session ->
            val checked = session.check(listOf(client), listOf(clientRoot)).modules.single()
            val theorems = listOf(
                "small", "differentEnds", "mixed", "merged", "maximumFirst", "maximumLast", "maximumReached",
                "symbolicFirst", "symbolicLast", "independentBound", "symbolicReached", "positiveGuard",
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
            reject("objectIdentity.{2, 1}", "objectIdentity", "unresolved universe")
            reject("objectIdentity.{w + 1, w}", "objectIdentity", "missing positions 2")
            reject("guardedArrows.{w, 0}", "guardedArrows", "missing positions 2")
            reject("atPoint.{0, 3, 2, 1}", "atPoint.{0, 3, 2, 0}", "type mismatch")
            reject("Type 3 = Functor", "Type 2 = Functor", "type mismatch")
            reject("Type 1 = NatTrans", "Type 0 = NatTrans", "type mismatch")

            // Isolate the inferred call so a malformed explicit comparison cannot cause the rejection.
            fun conflict(levels: String, call: String) {
                val invalid = source + "\npublic ghost fun bad(C: Category.{$levels}, x: C.obj): C.hom(x, x) = $call(C, x)"
                val failure = rejectSource(invalid, "incompatible universe arguments")
                assertEquals(invalid.lines().size, failure.span.start.line)
            }
            conflict("w + 1, w + 1 + 1", "objectIdentity")
            conflict("w + 1 + 1, w + 1", "wideArrows")
            // With w = 0, imax(v, w) is zero even when v is positive.
            conflict("w, w + 1", "guardedArrows")
        }
    }

    private fun compare(name: String, uC: Int, vC: Int, uD: Int, vD: Int) = """
            public theorem $name<C: Category.{$uC, $vC}, D: Category.{$uD, $vD}, F: Functor<C, D>, G: Functor<C, D>>(
                t: NatTrans<C, D, F, G>, x: C.obj):
                atPoint(t, x) == atPoint.{$uC, $vC, $uD, $vD}<C, D, F, G>(t, x) by proof { @exact(refl) }
        """.trim()
}
