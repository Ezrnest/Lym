package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.artifact.ArtifactIdentity
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import lymc.frontend.SourceOperatorFixity

internal class ImportedOperatorTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val protocol = """
        package operations
        public interface Combine<A: Type> {
            operator("⋆⋆", infixr, 71) fun apply(x: A, y: A): A
        }
        public interface Holder<A: Type>: Combine<A> {}
        public operator("⊛", infixl, 65) fun first(x: Nat, y: Nat): Nat #transparent = x
    """.trimIndent()

    @Test fun aliasesWildcardsAndReexportsWorkWithoutLibrarySources() {
        val provider = source("operations/Ops.lymx", protocol)
        val facade = source("facade/Exports.lymx", """
            package facade
            public import operations.Combine as Act
            public import operations.first as choose
        """)
        val library = root.resolve("ops.lymlib")
        val archive = clientSession().use { it.publishInterface(listOf(facade, provider), roots, library, "ops") }
        Files.delete(provider)
        Files.delete(facade)
        val client = source("consumer/Use.lymx", "")
        val inputs = listOf(LogicLibraryInput(library, archive.sha256))
        clientSession(inputs).use { session ->
            for ((imports, type) in listOf(
                "import operations.*" to "Combine",
                "import operations.Combine as Op\nimport operations.first as pick" to "Op",
                "import operations.Holder\nimport operations.Combine.apply as combine\nimport operations.first" to "Holder",
                "import facade.*" to "Act",
                "import facade.Act as Op\nimport facade.choose" to "Op",
            )) {
                client.writeText("package consumer\n$imports\n" + """
                    public theorem grouping<A: Type>(context op: $type<A>, a: A, b: A, c: A):
                        a ⋆⋆ b ⋆⋆ c == op.apply(a, op.apply(b, c)) by proof { @exact(refl) }
                    public theorem pickFirst(x: Nat, y: Nat): x ⊛ y == x by proof { @exact(refl) }
                """.trimIndent())
                val checked = session.check(listOf(client), roots)
                checked.selectExport("consumer.grouping").owner.replay(LName("consumer.grouping"))
            }
        }
        clientSession(inputs).use { assertContains(it.check(listOf(client), roots).restoredModules, "consumer") }
    }

    @Test fun postfixAndWordOperatorsSurviveReexportAndRegroupAfterAPrecedenceEdit() {
        fun publish(level: Int): LogicLibraryInput {
            val provider = source("operations/Ops.lymx", """
                package operations
                public interface Transform<A: Type> {
                    operator("!", postfix, 90) fun bang(x: A): A
                    operator("wrap", prefix, 80) fun enclose(x: A): A
                    operator("combine", infixl, $level) fun join(x: A, y: A): A
                }
            """)
            val facade = source("facade/Exports.lymx", """
                package facade
                public import operations.Transform as Syntax
            """)
            val library = root.resolve("ops-$level.lymlib")
            val archive = clientSession().use { it.publishInterface(listOf(facade, provider), roots, library, "ops") }
            Files.delete(provider)
            Files.delete(facade)
            return LogicLibraryInput(library, archive.sha256)
        }
        val client = source("consumer/Use.lymx", """
            package consumer
            import facade.Syntax as Op
            public theorem grouping<A: Type>(context op: Op<A>, a: A, b: A):
                wrap a! combine b == op.join(op.enclose(op.bang(a)), b) by proof { @exact(refl) }
        """)
        fun check(library: LogicLibraryInput) = clientSession(listOf(library)).use { it.check(listOf(client), roots) }
        val original = publish(60)
        check(original).selectExport("consumer.grouping").owner.replay(LName("consumer.grouping"))
        assertContains(check(original).restoredModules, "consumer")
        val edited = publish(85)
        val stale = assertFailsWith<LogicDiagnostic> { check(edited) }
        val fresh = assertFailsWith<LogicDiagnostic> {
            CompilationSession(listOf(edited)).use { it.check(listOf(client), roots) }
        }
        assertEquals(fresh.span, stale.span)
        assertEquals(fresh.message, stale.message)
    }

    @Test fun importedPrefixAndPostfixCanShareASpellingButInfixAndPostfixCannot() {
        val provider = source("operations/Ops.lymx", """
            package operations
            public operator("~", prefix, 80) fun before(x: Nat): Bool #transparent = true
            public operator("~", postfix, 90) fun after(x: Nat): Nat #transparent = x
        """)
        source("other/Ops.lymx", """
            package other
            public operator("~", infixl, 60) fun choose(x: Nat, y: Nat): Nat #transparent = x
        """)
        val client = source("consumer/Use.lymx", """
            package consumer
            import operations.*
            public theorem both(x: Nat): ~x~ == true by proof { @exact(refl) }
        """)
        clientSession().use { session ->
            fun check() = session.check(listOf(client), roots)
            check()
            // (~x)~ would pass a Bool to a Nat operator. The unchanged client must be parsed again.
            val original = Files.readString(provider)
            provider.writeText(original.replace("postfix, 90", "postfix, 70"))
            val warm = assertFailsWith<LogicDiagnostic> { check() }
            val fresh = assertFailsWith<LogicDiagnostic> { CompilationSession().use { it.check(listOf(client), roots) } }
            assertEquals(fresh.span, warm.span)
            assertEquals(fresh.message, warm.message)
            provider.writeText(original)
            client.writeText("package consumer\nimport operations.*\nimport other.choose")
            val failure = assertFailsWith<LogicDiagnostic> { check() }
            assertContains(failure.message.orEmpty(), "conflicting operator syntax for '~'")
            client.writeText("package consumer\nimport operations.before\nimport other.choose")
            check()
        }
    }

    @Test fun aDifferentPublishedFixityInvalidatesDiskReplayEvenWithoutSourceChanges() {
        fun publish(fixity: String): LogicLibraryInput {
            val provider = source("operations/Ops.lymx", protocol.replace("infixr", fixity))
            val library = root.resolve("$fixity.lymlib")
            val archive = clientSession().use { it.publishInterface(listOf(provider), roots, library, "ops") }
            Files.delete(provider)
            return LogicLibraryInput(library, archive.sha256)
        }
        val right = publish("infixr")
        val left = publish("infixl")
        val client = source("consumer/Use.lymx", """
            package consumer
            import operations.Combine
            public theorem grouping<A: Type>(context op: Combine<A>, a: A, b: A, c: A):
                a ⋆⋆ b ⋆⋆ c == op.apply(a, op.apply(b, c)) by proof { @exact(refl) }
        """)
        fun check(library: LogicLibraryInput) = clientSession(listOf(library)).use { it.check(listOf(client), roots) }
        check(right)
        assertContains(check(right).restoredModules, "consumer")
        val failure = assertFailsWith<LogicDiagnostic> { check(left) }
        val fresh = assertFailsWith<LogicDiagnostic> {
            CompilationSession(listOf(left)).use { it.check(listOf(client), roots) }
        }
        assertEquals(fresh.span, failure.span)
        assertEquals(fresh.message, failure.message)
    }

    @Test fun oneSourceModuleCollectsOnlyTheSelectedReexportsBeforeParsing() {
        val provider = source("operations/Ops.lymx", protocol)
        val facade = source("facade/Exports.lymx", """
            package facade
            public import operations.Combine as Act
        """)
        val client = source("consumer/Use.lymx", """
            package consumer
            import facade.Act as Op
            public operator("⊛", infixr, 80) fun another(x: Nat, y: Nat): Nat = x
            public theorem grouping<A: Type>(context op: Op<A>, a: A, b: A, c: A):
                a ⋆⋆ b ⋆⋆ c == op.apply(a, op.apply(b, c)) by proof { @exact(refl) }
        """)
        clientSession().use { session ->
            session.checkModule("together", listOf(client, facade, provider), roots)
        }
    }

    @Test fun aRehashedArchiveMustCarryValidNotationForTheDeclaredPosition() {
        val provider = source("operations/Ops.lymx", protocol + "\n" +
            """public operator("~", postfix, 90) fun after(x: Nat): Nat = x""")
        val library = root.resolve("ops.lymlib")
        val archive = clientSession().use { it.publishInterface(listOf(provider), roots, library, "ops") }
        val original = PublishedLogicLibrary.read(LogicLibraryInput(library, archive.sha256)).contents
        val module = original.modules.getValue("ops")
        val pkg = module.packages.getValue("operations")
        val file = pkg.files.single()
        for (invalid in listOf("precedence", "arity", "position", "absent")) {
            val declarations = file.declarations.map { group -> group.map { symbol ->
                val syntax = symbol.customOperator
                if (syntax == null) symbol else symbol.copy(customOperator = when (invalid) {
                    "precedence" -> syntax.copy(precedence = -1)
                    "arity" -> if (syntax.arity == 2) syntax.copy(fixity = SourceOperatorFixity.PREFIX) else syntax
                    "position" -> if (syntax.arity == 1) syntax.copy(fixity = SourceOperatorFixity.PREFIX) else syntax
                    else -> null
                })
            } }
            val changed = pkg.copy(files = listOf(file.copy(declarations = declarations)))
            val claim = module.copy(packages = mapOf("operations" to changed))
            val forged = root.resolve("$invalid.lymlib")
            Files.write(forged, LogicLibraryCodec.encode(original.copy(modules = mapOf("ops" to claim))))
            val failure = assertFailsWith<LogicInputError> {
                PublishedLogicLibrary.read(LogicLibraryInput(forged, ArtifactIdentity.file(forged).hex))
            }
            assertContains(failure.message.orEmpty(), "operator syntax")
        }
    }

    @Test fun aSyntaxEditReparsesUnchangedClientsAndInvalidatesProofGroups() {
        val provider = source("operations/Ops.lymx", protocol)
        val client = source("consumer/Use.lymx", """
            package consumer
            import operations.Combine as Op
            public theorem grouping<A: Type>(context op: Op<A>, a: A, b: A, c: A):
                a ⋆⋆ b ⋆⋆ c == op.apply(a, op.apply(b, c)) by proof { @exact(refl) }
        """)
        clientSession().use { session ->
            fun check() = session.check(listOf(client), roots)
            check()
            provider.writeText(protocol.replace("infixr", "infixl"))
            val warm = assertFailsWith<LogicDiagnostic> { check() }
            val disk = assertFailsWith<LogicDiagnostic> { compileClient(client) }
            val fresh = assertFailsWith<LogicDiagnostic> { CompilationSession().use { it.check(listOf(client), roots) } }
            for (failure in listOf(warm, disk)) {
                assertEquals(fresh.message, failure.message)
                assertEquals(fresh.span, failure.span)
            }
            provider.writeText(protocol)
            check()
        }
    }

    @Test fun siblingPrecedenceChangesInvalidateTheParsedTree() {
        val provider = source("choice/Ops.lymx", """
            package choice
            public operator("⊛", infixl, 60) fun first(x: Nat, y: Nat): Nat #transparent = x
        """)
        val client = source("choice/Use.lymx", """
            package choice
            public operator("⊗", infixl, 70) fun last(x: Nat, y: Nat): Nat #transparent = y
            public theorem grouping(a: Nat, b: Nat, c: Nat): a ⊛ b ⊗ c == a by proof { @exact(refl) }
        """)
        clientSession().use { session ->
            fun check() = session.check(listOf(client), roots)
            check()
            provider.writeText(Files.readString(provider).replace("60", "75"))
            val failure = assertFailsWith<LogicDiagnostic> { check() }
            assertEquals(3, failure.span.start.line)
        }
    }

    @Test fun siblingSyntaxIsPackageScopedAndAnUnusedConflictStillFails() {
        val sibling = source("consumer/Ops.lymx", """
            package consumer
            internal operator("⊛", infixl, 75) fun first(x: Nat, y: Nat): Nat #transparent = x
        """)
        source("consumer/Private.lymx", """
            package consumer
            private operator("⋆⋆", infixl, 63) fun hidden(x: Nat, y: Nat): Nat = x
        """)
        source("operations/Ops.lymx", protocol)
        val text = """
            package consumer
            import operations.Combine as Op
            internal theorem pickFirst(x: Nat, y: Nat): x ⊛ y == x by proof { @exact(refl) }
        """.trimIndent()
        val client = source("consumer/Use.lymx", text)
        clientSession().use { session ->
            fun check() = session.check(listOf(client), roots)
            check()
            client.writeText("package consumer\nimport operations.*")
            val conflict = assertFailsWith<LogicDiagnostic> { check() }
            assertContains(conflict.message.orEmpty(), "conflicting operator syntax for '⊛'")
            sibling.writeText(Files.readString(sibling).replace("75", "65"))
            check()
        }
    }
}
