package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import lymc.artifact.ArtifactIdentity
import lymc.elab.DeclarationShape
import lymc.elab.LogicDiagnostic
import lymc.elab.LogicSymbol
import lymc.frontend.SourceShape

internal class ConstructorInputsTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))

    @Test fun reissuedBindingsMustAgreeWithTheCheckedConstructors() {
        val provider = source("api/Builders.lymx", """
            package api
            public inductive class Box<A>(left: A, right: A): Type
            public inductive class Message<A, i: Nat>: Type {
                case empty: Message<A, 0>
                case send<k: Nat>(payload: A): Message<A, k>
            }
            public inductive class Hidden: Type {
                private case internalValue(value: Nat): Hidden
                case visible(value: Nat): Hidden
            }
        """)
        fun issue(snapshot: Boolean): LogicLibraryInput = clientSession().use { publisher ->
            val file = root.resolve(if (snapshot) "snapshot.lymlib" else "published.lymlib")
            if (snapshot) LogicLibraryInput.localSnapshot(file,
                publisher.writeLocalBuildSnapshot(listOf(provider), roots, file))
            else LogicLibraryInput(file, publisher.publishInterface(listOf(provider), roots, file).sha256)
        }
        val inputs = listOf(issue(false), issue(true))
        Files.delete(provider)
        val client = source("client/Calls.lymx", """
            package client
            import api.*
            public val make: (Nat, Nat) -> Box<Nat> = Box.intro
            public val write: Bool -> Message<Bool, 4> = Message.send<Bool, 4>
            public val empty: Message<Nat, 0> = Message.empty
        """)
        fun check(library: LogicLibraryInput) = clientSession(listOf(library)).use { compiler ->
            compiler.check(listOf(client), roots)
        }
        for (input in inputs) {
            check(input)
            val contents = PublishedLogicLibrary.read(input).contents
            val module = contents.modules.values.single()
            val pkg = module.packages.getValue("api")
            fun reject(label: String, name: String, alter: (LogicSymbol) -> LogicSymbol) {
                val files = pkg.files.map { file ->
                    file.copy(declarations = file.declarations.map { slot -> slot.map { symbol ->
                        if (symbol.name.value == "api.$name") alter(symbol) else symbol
                    } })
                }
                val changed = module.copy(packages = mapOf(pkg.name to pkg.copy(files = files)))
                val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf(module.name to changed)))
                val variant = input.copy(file = Files.write(root.resolve("$label-${input.file.fileName}"), bytes),
                    sha256 = ArtifactIdentity.content(bytes).hex)
                val failure = assertFailsWith<LogicInputError>(label) { check(variant) }
                assertContains(failure.message.orEmpty(), "constructor groups of 'api.$name'", message = label)
            }
            reject("missing", "Box.intro") { it.copy(sourceShape = null) }
            reject("short", "Box.intro") {
                it.copy(parameterNames = it.parameterNames!!.dropLast(1),
                    sourceShape = DeclarationShape.Function(SourceShape.Function(listOf(null), null)))
            }
            reject("static", "Box.intro") {
                it.copy(implicitParameters = 2,
                    sourceShape = DeclarationShape.Function(SourceShape.Function(listOf(null), null)))
            }
            reject("result", "Box.intro") {
                val original = assertIs<DeclarationShape.Function>(it.sourceShape)
                it.copy(sourceShape = original.copy(type = original.type.copy(result = SourceShape.Function(listOf(null), null))))
            }
            reject("empty", "Message.empty") {
                it.copy(sourceShape = DeclarationShape.Function(SourceShape.Function(emptyList(), null)))
            }
            reject("effect", "Hidden.visible") {
                it.copy(sourceShape = DeclarationShape.Function(SourceShape.Function(listOf(null), null, isProgram = true)))
            }
            if (!input.localBuildSnapshot) reject("uniform", "Message.send") {
                it.copy(implicitParameters = 0,
                    sourceShape = DeclarationShape.Function(SourceShape.Function(listOf(null, null, null), null)))
            }
        }
    }

    @Test fun changingAnIndexFromImplicitToExplicitChangesThePublishedCall() {
        fun issue(name: String, parameters: String): LogicLibraryInput {
            val provider = source("api/Message.lymx", """
                package api
                public inductive class Message<A, i: Nat>: Type {
                    case send$parameters: Message<A, k>
                }
            """)
            val archive = root.resolve("$name.lymlib")
            val publication = clientSession().use { it.publishInterface(listOf(provider), roots, archive) }
            Files.delete(provider)
            return LogicLibraryInput(archive, publication.sha256)
        }
        val implicit = issue("index", "<k: Nat>(payload: A)")
        val explicit = issue("field", "(k: Nat, payload: A)")
        fun identity(library: LogicLibraryInput) = PublishedLogicLibrary.read(library).moduleIdentity("api")
        assertNotEquals(identity(implicit), identity(explicit))
        val original = """
            package client
            import api.Message
            public val write: Bool -> Message<Bool, 4> #transparent = Message.send<Bool, 4>
            public theorem keeps(): write(true) == Message.send<Bool, 4>(true) by proof { @exact(refl) }
        """.trimIndent()
        val client = source("client/Send.lymx", original)
        fun check(compiler: CompilationSession) = compiler.check(listOf(client), roots)
        clientSession(listOf(implicit)).use { compiler ->
            check(compiler)
            compiler.replaceLibraries(listOf(explicit))
            val changed = assertFailsWith<LogicDiagnostic> { check(compiler) }
            val clean = assertFailsWith<LogicDiagnostic> { CompilationSession(listOf(explicit)).use { check(it) } }
            assertEquals(clean.message, changed.message)
            assertEquals(clean.span, changed.span)
            assertContains(changed.message.orEmpty(), "parameter group mismatch")
            client.writeText(original.replace("Bool -> Message<Bool, 4>", "(k: Nat, Bool) -> Message<Bool, k>")
                .replace("Message.send<Bool, 4>(true)", "Message.send<Bool>(4, true)")
                .replace("Message.send<Bool, 4>", "Message.send<Bool>").replace("write(true)", "write(4, true)"))
            check(compiler)
            compiler.replaceLibraries(listOf(implicit))
            client.writeText(original)
            check(compiler)
        }
    }
}
