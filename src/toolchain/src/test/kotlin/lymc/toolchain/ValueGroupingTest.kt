package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.core.LName
import lymc.elab.LogicDiagnostic

internal class ValueGroupingTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))

    @Test fun directCallsRespectEachGroupOfAnAnnotatedValueInProgramsAndProofs() {
        val text = """
            package builders
            import lym.core.*
            public val cons: (Nat, List<Nat>) -> List<Nat> #transparent = List.cons
            public val build: Nat -> (Nat, List<Nat>) -> List<Nat> #transparent =
                { first -> { second, tail -> cons(first, cons(second, tail)) } }
            public fun make(n: Nat): List<Nat> #transparent = build(n)(2, [])
            public theorem result(): build(1)(2, []) == [1, 2] by proof { @exact(refl) }
        """.trimIndent()
        val file = source("builders/Use.lymx", text)
        clientSession().use { compiler ->
            fun check() = compiler.check(listOf(file), roots)
            check().program("builders.make").prepare()
            for ((before, after) in listOf(
                "cons(second, tail)" to "cons(second)(tail)",
                "build(n)(2, [])" to "build(n, 2, [])",
                "build(n)(2, [])" to "build(n)(2)([])",
                "build(1)(2, [])" to "build(1, 2)([])",
                "build(1)(2, [])" to "build(1)(2)([])",
            )) {
                file.writeText(text.replace(before, after))
                val error = assertFailsWith<LogicDiagnostic>(after) { check() }
                assertContains(error.message.orEmpty(), "parameter group", message = after)
            }
        }
    }

    @Test fun inferredAliasesRetainTheDefiningFileGroupsAfterForwardReferencesAndReexport() {
        val aliases = source("api/Aliases.lymx", """
            package api
            public val alias #transparent = later
            private val later #transparent = pass(prepend)
            private fun pass<A>(value: A): A #transparent = value
        """)
        val definitions = source("api/Definitions.lymx", """
            package api
            import lym.core.*
            internal val prepend #transparent = List.cons<Nat>
            public ghost fun count(): Nat #transparent = 3
            public val constant #transparent = count
            public val duplicate #transparent = { n: Nat ->
                val local = prepend
                local
            }
            public val separate #transparent = { n: Nat -> { rest: List<Nat> -> prepend(n, rest) } }
            public val start #transparent = separate(7)
        """)
        val facade = source("facade/Exports.lymx", """
            package facade
            public import api.alias as write
            public import api.separate
            public import api.start
            public import api.constant
            public import api.duplicate
        """)
        val providers = listOf(aliases, definitions, facade)
        val archive = root.resolve("values.lymlib")
        val publication = clientSession().use { it.publishInterface(providers, roots, archive) }
        providers.forEach(Files::delete)
        val text = """
            package client
            import lym.core.*
            import facade.write as make
            import facade.separate
            import facade.start
            import facade.constant
            import facade.duplicate
            public val copied #transparent = make
            public val nested #transparent = duplicate(0)
            public fun use(n: Nat): List<Nat> #transparent = copied(n, start(separate(2)([])))
            public fun keep(): (Nat, List<Nat>) -> List<Nat> = copied
            public theorem result(): make(1, start([])) == [1, 7] by proof { @exact(refl) }
            public theorem nestedResult(): nested(constant, []) == [3] by proof { @exact(refl) }
        """.trimIndent()
        val client = source("client/Use.lymx", text)
        clientSession(listOf(LogicLibraryInput(archive, publication.sha256))).use { compiler ->
            fun check() = compiler.check(listOf(client), roots)
            check().selectExport("client.result").owner.replay(LName("client.result"))
            for ((before, after) in listOf(
                "copied(n, start(separate(2)([])))" to "copied(n)([])",
                "make(1, start([]))" to "make(1)(start([]))",
                "separate(2)([])" to "separate(2, [])",
                "nested(constant, [])" to "nested(constant)([])",
                "(Nat, List<Nat>) ->" to "Nat -> List<Nat> ->",
            )) {
                client.writeText(text.replace(before, after))
                val error = assertFailsWith<LogicDiagnostic>(after) { check() }
                assertContains(error.message.orEmpty(), "parameter group", message = after)
            }
        }
    }

    @Test fun changingOnlyTheNumberOfGroupsInvalidatesTheOriginalProof() {
        fun issue(name: String, initializer: String): LogicLibraryInput {
            val file = source("api/Call.lymx", "package api\npublic val pick #transparent = $initializer")
            val archive = root.resolve("$name.lymlib")
            val publication = clientSession().use { it.publishInterface(listOf(file), roots, archive) }
            Files.delete(file)
            return LogicLibraryInput(archive, publication.sha256)
        }
        val binary = issue("binary", "{ x: Nat, y: Nat -> x }")
        val curried = issue("curried", "{ x: Nat -> { y: Nat -> x } }")
        val text = """
            package client
            import api.pick
            public val project #transparent = pick
            public theorem keep(): project(1, 2) == 1 by proof { @exact(refl) }
        """.trimIndent()
        val client = source("client/Read.lymx", text)
        fun check(compiler: CompilationSession) = compiler.check(listOf(client), roots)
        clientSession(listOf(binary)).use { compiler ->
            check(compiler)
            compiler.replaceLibraries(listOf(curried))
            val old = assertFailsWith<LogicDiagnostic> { check(compiler) }
            val fresh = assertFailsWith<LogicDiagnostic> { CompilationSession(listOf(curried)).use(::check) }
            assertEquals(fresh.message, old.message)
            assertEquals(fresh.span, old.span)
            assertContains(old.message.orEmpty(), "parameter group")
            client.writeText(text.replace("project(1, 2)", "project(1)(2)"))
            check(compiler)
            compiler.replaceLibraries(listOf(binary))
            client.writeText(text)
            check(compiler)
        }
    }
}
