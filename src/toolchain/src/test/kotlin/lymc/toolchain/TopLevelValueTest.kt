package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue
import lymc.core.LName
import lymc.elab.LogicDiagnostic

internal class TopLevelValueTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))

    @Test fun dependentArgumentsReadPublishedValueFieldsWithTheSameShadowingAsExpressions() {
        val provider = source("box/Operations.lymx", """
            package box
            import lym.core.*
            public interface Op { fun next(n: Nat): Nat }
            public interface Step: Op {}
            public val Natural: Step #transparent = Step.mk(Op.mk({ n -> Nat.Succ(n) }))
            public val Alias: Pair<Nat, Nat> #transparent = (4, 8)
            public theorem Alias.first(): True by proof { @exact(True.intro) }
        """)
        val publication = root.resolve("steps.lymlib")
        val library = CompilationSession().use { it.publishInterface(listOf(provider), roots, publication, "box") }
        Files.delete(provider)
        val text = """
            package use
            import lym.core.*
            import box.*
            public type IsNext(n: Nat, k: Nat) = Nat.Succ(n) == k
            public theorem projected(n: Nat): IsNext<n, Natural.parent.next(n)> by proof { @exact(refl) }
            public type IsProof(w: True) = True
            public theorem direct(): IsProof<Alias.first()> by proof { @exact(True.intro) }
            public theorem shadow(Alias: Pair<Nat, Nat>): Alias.first == Pair.first(Alias) by proof { @exact(refl) }
        """.trimIndent()
        val client = source("use/Main.lymx", text)
        clientSession(listOf(LogicLibraryInput(publication, library.sha256))).use { session ->
            val checked = session.check(listOf(client), roots)
            for (name in listOf("projected", "direct", "shadow")) {
                checked.selectExport("use.$name").owner.replay(LName("use.$name"))
            }
            client.writeText(text + "\npublic theorem Natural.parent.next(n: Nat): True by proof { @exact(True.intro) }")
            assertContains(assertFailsWith<LogicDiagnostic> {
                session.check(listOf(client), roots)
            }.message.orEmpty(), "type mismatch")
            client.writeText(text)
            session.check(listOf(client), roots).selectExport("use.projected").owner.replay(LName("use.projected"))
            client.writeText(text.replace("Natural.parent.next(n)", "Natural.parent.next(0)"))
            assertContains(assertFailsWith<LogicDiagnostic> {
                session.check(listOf(client), roots)
            }.message.orEmpty(), "type mismatch")
        }
    }

    @Test fun executableValuesKeepTheirTypeAndVisibilityAcrossAnInterface() {
        val provider = source("box/Entries.lymx", """
            package box
            import lym.core.*
            private val base: Nat #transparent = 6
            public val start #transparent = Nat.Succ(base)
            public val hidden: Nat = start
            public val bump: Nat -> Nat #transparent = { n: Nat -> Nat.Succ(n) }
            public val pair: Pair<Nat, Nat> #transparent = (start, bump(start))
        """)
        val publication = root.resolve("values.lymlib")
        val library = CompilationSession().use { it.publishInterface(listOf(provider), roots, publication, "box") }
        Files.delete(provider)
        val client = source("use/Main.lym", "")
        val text = """
            package use
            import box.*
            public fun number(): Nat #total #transparent = bump(pair.first)
            public fun opaque(): Nat #nothrow = hidden
            public theorem result(): number() == 8 by proof { @exact(refl) }
        """.trimIndent()
        clientSession(listOf(LogicLibraryInput(publication, library.sha256))).use { session ->
            fun check(extra: String = ""): CheckedCompilation {
                client.writeText("$text\n$extra")
                return session.check(listOf(client), roots)
            }
            val installed = check()
            installed.selectExport("use.result").owner.replay(LName("use.result"))
            installed.program("use.number").prepare()
            installed.executable("use.opaque")
            val opaque = assertFailsWith<LogicDiagnostic> {
                check("public theorem leak(): hidden == 7 by proof { @exact(refl) }")
            }
            assertContains(opaque.message.orEmpty(), "type mismatch")
            assertFailsWith<LogicDiagnostic> { check("public fun leak(): Nat #total = base") }
        }
    }

    @Test fun constructorValuesRetainTheirHeadButCannotExposeGhostFieldsOrPrivateCases() {
        val provider = source("box/Types.lymx", """
            package box
            import lym.core.*
            universe u
            public inductive class Box<A: Type u>(value: A): Type u
            public inductive class Marked(ghost stamp: Nat, value: Bool): Type
            public inductive class Token: Type {
                private case hidden(n: Nat): Token
                case visible(n: Nat): Token
            }
        """)
        val publication = root.resolve("types.lymlib")
        val library = CompilationSession().use { it.publishInterface(listOf(provider), roots, publication, "box") }
        Files.delete(provider)
        val client = source("use/Main.lymx", "")
        val text = """
            package use
            import lym.core.*
            import box.*
            public val pack: Nat -> Box<Nat> #transparent = Box.intro
            public val proofOnly: (Nat, Bool) -> Marked #transparent = Marked.intro
            public theorem original(): pack == Box.intro<Nat> by proof { @exact(refl) }
            public theorem logical(): proofOnly == Marked.intro by proof { @exact(refl) }
            public fun observe(n: Nat): Nat #transparent = pack(n).value
            public theorem field(): observe(19) == 19 by proof { @exact(refl) }
        """.trimIndent()
        clientSession(listOf(LogicLibraryInput(publication, library.sha256))).use { session ->
            fun check(extra: String = ""): CheckedCompilation {
                client.writeText("$text\n$extra")
                return session.check(listOf(client), roots)
            }
            val checked = check()
            checked.program("use.observe").prepare()
            assertFailsWith<LogicInputError> { checked.executable("use.proofOnly") }
            assertContains(assertFailsWith<LogicDiagnostic> {
                check("public fun leak(): (Nat, Bool) -> Marked = Marked.intro")
            }.message.orEmpty(), "ghost fields")
            assertFailsWith<LogicDiagnostic> { check("public fun hidden(): Nat -> Token = Token.hidden") }
            assertFailsWith<LogicDiagnostic> { check("public fun wrong(): Nat -> Box<Nat> = Box.intro<Bool>") }
            assertFailsWith<LogicDiagnostic> { check("public fun empty(): Nat -> Token = Token.visible()") }
            check("public fun visible(): Nat -> Token = Token.visible").program("use.visible").prepare()
        }
    }

    @Test fun aLogicalInitializerCanOnlySupplyStaticData() {
        val text = """
            package constants
            import lym.core.*
            import lym.logic.nonemptyIntro
            import lym.logic.choice.typeChoice
            public ghost fun hidden(): Nat #transparent = 3
            public val model: Nat #transparent = hidden()
            public val another: Nat #transparent = Nat.Succ(model)
            public val selected: Nat #transparent = typeChoice<Nat>(nonemptyIntro<Nat>(7))
            public val carrier = Nat
            public val functionType = Nat -> Nat
            public val evidence: Eq<Nat, another, 4> = eqRefl(4)
            public theorem point(): another == 4 by proof { @exact(evidence) }
            public theorem choice(): selected == selected by proof { @exact(refl) }
        """.trimIndent()
        val file = source("constants/Model.lymx", text)
        CompilationSession().use { session ->
            val checked = session.check(listOf(file), roots)
            val chosen = checked.selectExport("constants.choice")
            assertContains(chosen.owner.replayDependencies(chosen.name).axioms, LName("lym.logic.choice.typeChoice"))
            for (name in listOf("model", "another", "selected", "carrier", "functionType", "evidence")) {
                assertFailsWith<LogicInputError>(name) { checked.executable("constants.$name") }
            }
            for (name in listOf("model", "another", "selected")) {
                file.writeText("$text\npublic fun run(): Nat = $name")
                val failure = assertFailsWith<LogicDiagnostic>(name) { session.check(listOf(file), roots) }
                assertContains(failure.message.orEmpty(), "compile-time value '$name'")
            }
            file.writeText(text.replace("hidden(): Nat", "hidden(): Bool").replace("= 3", "= true"))
            val invalid = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
            assertContains(invalid.message.orEmpty(), "type mismatch")
        }
    }

    @Test fun aLinkedEntryDescribesAComputationWithoutRunningIt() {
        val text = """
            package actions
            import lym.core.*
            import lym.program.linking.LinkedComputation
            public fun advance(n: Nat): Nat #nothrow = Nat.Succ(n)
            public val plan: LinkedComputation<Unit, Nothing, Nat> #transparent = advance(2)
            public theorem stable(): plan == plan by proof { @exact(refl) }
        """.trimIndent()
        val file = source("actions/Plan.lym", text)
        CompilationSession().use { session ->
            val checked = session.check(listOf(file), roots)
            checked.selectExport("actions.stable").owner.replay(LName("actions.stable"))
            assertFailsWith<LogicInputError> { checked.executable("actions.plan") }
            file.writeText("$text\npublic val invalid: Nat = advance(2)")
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
            assertContains(failure.message.orEmpty(), "needs a checked computation call")
        }
    }

    @Test fun restoredDataAndDirectValueGroupsStillRequireExecutableDependencies() {
        val api = source("api/Number.lymx", "package api\npublic fun number(): Nat #transparent = 8")
        val text = """
            package user
            import api.number
            public val start: Nat #transparent = number()
            public val second: Nat #transparent = start
            public fun read(): Nat #transparent = second
            public theorem checkValue(): read() == 8 by proof { @exact(refl) }
        """.trimIndent()
        val client = source("user/Read.lymx", text)
        fun check() = compileClient(client, api)
        val first = check()
        assertTrue(first.program("user.second").sir.callSignature.isValue)
        val restored = check()
        assertContains(restored.restoredModules, "user")
        restored.program("user.read").prepare()
        client.writeText("$text\npublic fun extra(): Bool = true")
        val edited = check()
        assertEquals(3, edited.moduleWork.getValue("user").replayedProofGroups)
        edited.program("user.read").prepare()
        api.writeText("package api\npublic ghost fun number(): Nat #transparent = 8")
        val failure = assertFailsWith<LogicDiagnostic> { check() }
        assertContains(failure.message.orEmpty(), "compile-time value 'second'")
        api.writeText("package api\npublic fun number(): Nat #transparent = 9")
        assertContains(assertFailsWith<LogicDiagnostic> { check() }.message.orEmpty(), "type mismatch")
        api.writeText("package api\npublic fun number(): Nat #transparent = 8")
        check().program("user.read").prepare()
    }
}
