package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import lymc.core.LName
import lymc.elab.LogicDiagnostic

internal class InterfaceValueTest : ReplayCacheFixture() {
    @Test fun publishedValuesKeepTheirDependentIndicesAndInheritedLaws() {
        val definitions = source("api/Fields.lymx", """
            package api
            public fun pick(context chosen: Nat): Nat #transparent = chosen
            public interface Tag<n: Nat> { val payload: Nat }
            public interface Points {
                val zero: Nat
                val one: Nat
                context val chosen: Nat
                val indexed: Tag<zero>
                theorem lawful: pick() == chosen
                theorem legacy(): one == one
            }
            public interface Extended: Points {
                theorem inherited: indexed.payload == super.indexed.payload
            }
        """)
        val sources = listOf(root.resolve("sources"))
        val archive = root.resolve("values.lymlib")
        val input = clientSession().use { session ->
            LogicLibraryInput(archive, session.publishInterface(listOf(definitions), sources, archive).sha256)
        }
        Files.delete(definitions)
        val client = source("use/Values.lymx", """
            package use
            import api.*
            import lym.core.*
            public object Constants: Points {
                val zero: Nat = 0
                val one: Nat = 1
                context val chosen: Nat = one
                val indexed: Tag<zero> = Tag.mk<zero>(one)
                theorem lawful(): pick() == chosen by proof { @exact(refl) }
                theorem legacy: one == one by proof { @exact(refl) }
            }
            public val example: Points #transparent = Points.mk(2, 3, 4,
                Tag.mk<2>(5), eqRefl(4), eqRefl(3))
            public fun tag(p: Extended): Tag<p.zero> = p.indexed
            public theorem inheritedLaw(p: Extended): p.chosen == p.chosen by proof { @exact(p.lawful) }
            public theorem legacyLaw: Constants.one == Constants.one by proof { @exact(Constants.legacy) }
            public theorem stored: example.indexed.payload == 5 by proof { @exact(refl) }
            public theorem storedAgain(): example.indexed.payload == 5 by proof { @exact(refl) }
            public theorem reuse: example.indexed.payload == 5 by proof { @exact(stored) }
        """)
        clientSession(listOf(input)).use { session ->
            val checked = session.check(listOf(client), sources)
            val owner = checked.selectExport("use.stored").owner
            val stored = assertNotNull(owner.localDeclarationEvidence(LName("use.stored")))
            val again = assertNotNull(owner.localDeclarationEvidence(LName("use.storedAgain")))
            assertEquals(stored.type, again.type)
            assertTrue(stored.localProofAvailable && again.localProofAvailable)
            assertTrue(stored.trustedAxioms.isEmpty() && again.trustedAxioms.isEmpty())
            for (name in listOf("use.stored", "use.storedAgain", "use.reuse", "use.legacyLaw", "use.inheritedLaw")) {
                owner.replay(LName(name))
            }
            val text = Files.readString(client)
            client.writeText(text.replace("Tag.mk<2>", "Tag.mk<3>"))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(client), sources) }
        }
    }

    @Test fun onlyAnExplicitContextMemberSuppliesLaterArguments() {
        val prefix = """
            package records
            public fun pick(context value: Nat): Nat #transparent = value
            public theorem same: true == true by proof { @exact(refl) }
        """.trimIndent() + "\n"
        fun check(text: String) = compileClient(source("records/Check.lymx", prefix + text.trimIndent()))
        fun reject(text: String, reason: String) {
            assertContains(assertFailsWith<LogicDiagnostic>(text) { check(text) }.message.orEmpty(), reason)
        }
        for (field in listOf("val n: Nat", "fun n(): Nat")) {
            reject("public interface Bad { $field; theorem bad: pick() == pick() }", "missing lexical context")
            val dictionary = """
                public interface Operations { val n: Nat; fun copy(): Nat }
                public object First: Operations { $field = 1; val copy: Nat = pick() }
            """.trimIndent()
            reject(dictionary, "missing lexical context")
            check(dictionary.replace("= pick()", "= n"))
            reject(dictionary.replaceFirst("{ val n:", "{ context val n:"), "missing lexical context")
        }
        check("""
            public interface Operations { val n: Nat; fun copy(): Nat }
            public object First: Operations { context val n: Nat = 1; val copy: Nat = pick() }
        """)
        reject("public interface Bad { val n: Nat = 1 }", "must declare checked members")
        reject("public interface Bad { val n: Nat; context val n: Nat }", "conflicts with a record field")
        reject("public interface Bad { val n: Type }", "needs an ordinary value")
        reject("public interface Bad { val n: Nat; val proofSlot: n == n }", "needs an ordinary value")
        reject("public interface Bad { val n: Nat }\npublic object Obj: Bad {}", "object needs an implementation")
        reject("""
            public interface Bad { val n: Nat; theorem lawful: n == n }
            public object Obj: Bad { val n: Nat = 1; val lawful: n == n = n }
        """, "needs an ordinary value")
        reject("""
            public interface Bad { val n: Nat; theorem lawful: n == n }
            public object Obj: Bad { val n: Nat = 1; theorem lawful: n == n }
        """, "needs a proof")
        reject("""
            public interface Bad { val n: Nat }
            public object Obj: Bad { val n: Bool = false }
        """, "different type")
        reject("""
            public interface Contextual { context val n: Nat }
            public fun missing(p: Contextual): Nat = pick()
        """, "missing lexical context")
    }
}
