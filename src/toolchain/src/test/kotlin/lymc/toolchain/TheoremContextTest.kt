package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull
import lymc.artifact.ArtifactIdentity
import lymc.core.LName
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.signature.CallPhase
import lymc.signature.CallableSignature

internal class TheoremContextTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val laws = """
        package laws
        universe u
        public interface Base<A: Type u> {
            fun op(x: A, y: A): A
            theorem comm(a: A, b: A): op(a, b) == op(b, a)
        }
        public interface Group<A: Type u>: Base<A> {}
        public theorem exchange<A: Type u>(x: A, context s: Base<A>, y: A):
            s.op(x, y) == s.op(y, x) by proof { @exact(s.comm(x, y)) }
        public theorem local<A: Type u>(context g: Group<A>, x: A, y: A):
            g.parent.op(x, y) == g.parent.op(y, x) by proof { @exact(exchange(x, y)) }
    """.trimIndent()
    private val customer = """
        package client
        import laws.*
        universe u
        public theorem apply<A: Type u>(context g: Group<A>, x: A, y: A):
            g.parent.op(x, y) == g.parent.op(y, x) by proof { @exact(exchange(x, y)) }
        public theorem explicit<A: Type u>(context s: Base<A>, context t: Base<A>, x: A, y: A):
            s.op(x, y) == s.op(y, x) by proof { @exact(exchange(x, s, y)) }
    """.trimIndent()

    @Test fun theoremCallsRetainLexicalPositionsAcrossBothPublicationKinds() {
        val provider = source("laws/Exchange.lymx", laws)
        val library = root.resolve("laws.lymlib")
        val snapshot = root.resolve("laws.snapshot")
        val inputs = clientSession().use { publisher ->
            listOf(LogicLibraryInput(library, publisher.publishInterface(listOf(provider), roots, library, "laws").sha256),
                LogicLibraryInput.localSnapshot(snapshot, publisher.writeLocalBuildSnapshot(listOf(provider), roots, snapshot)))
        }
        Files.delete(provider)
        val client = source("client/Apply.lymx", customer)
        val name = LName("laws.exchange")
        for (input in inputs) {
            clientSession(listOf(input)).use { compiler ->
                client.writeText(customer)
                val checked = compiler.check(listOf(client), roots)
                val owner = checked.selectExport("client.apply").owner
                owner.replay(LName("client.apply"))
                val imported = compiler.checkLibraryFor(name.value).selectExport(name.value).owner
                assertNull(imported.executableOf(name))
                assertEquals(listOf(2), imported.theoremSignatureOf(name)?.contextParameters)
                for ((header, error) in listOf(
                    "context s: Base<A>, context t: Base<A>" to "ambiguous lexical context",
                    "s: Base<A>, t: Base<A>" to "missing lexical context",
                )) {
                    client.writeText(customer.replace("context s: Base<A>, context t: Base<A>", header)
                        .replace("exchange(x, s, y)", "exchange(x, y)"))
                    val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), roots) }
                    assertContains(failure.message.orEmpty(), error)
                }
                client.writeText(customer)
                compiler.check(listOf(client), roots)
            }
            val contents = PublishedLogicLibrary.read(input).contents
            val module = contents.modules.values.single()
            val pkg = module.packages.getValue("laws")
            val files = pkg.files.map { file ->
                file.copy(declarations = file.declarations.map { slot -> slot.map { symbol ->
                    if (symbol.name == name) symbol.copy(implicitParameters = 0) else symbol
                } })
            }
            fun reject(changed: PublishedLogicModule, expected: String) {
                val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf(module.name to changed)))
                val pinned = input.copy(file = Files.write(root.resolve("changed-" + input.file.fileName), bytes),
                    sha256 = ArtifactIdentity.content(bytes).hex)
                val failure = assertFailsWith<LogicInputError> {
                    clientSession(listOf(pinned)).use { it.check(listOf(client), roots) }
                }
                assertContains(failure.message.orEmpty(), expected)
            }
            reject(module.copy(packages = mapOf(pkg.name to pkg.copy(files = files))), "context parameters of 'laws.exchange'")
            if (input.file == snapshot) {
                val bad = CallableSignature(CallPhase.PROGRAM, 1, 4, emptyList(), contextParameters = listOf(2))
                val steps = module.steps.map { step ->
                    val proof = step.candidate as? DeclarationCandidate.Theorem
                    if (proof?.declaration?.name == name) step.copy(candidate = proof.copy(callSignature = bad)) else step
                }
                reject(module.copy(steps = steps), "invalid theorem context signature")
            }
        }
    }

    @Test fun changingOnlyTheContextPositionInvalidatesAnUnchangedCaller() {
        val provider = source("laws/Exchange.lymx", laws.substringBefore("public theorem local"))
        val client = source("client/Apply.lymx", customer)
        fun publish(label: String, code: String): LogicLibraryInput {
            provider.writeText(code)
            val file = root.resolve("$label.lymlib")
            return clientSession().use { session ->
                LogicLibraryInput(file, session.publishInterface(listOf(provider), roots, file, "laws").sha256)
            }
        }
        val original = laws.substringBefore("public theorem local")
        val first = publish("first", original)
        val second = publish("second", original.replace("context s: Base", "s: Base"))
        Files.delete(provider)
        clientSession(listOf(first)).use { session ->
            session.check(listOf(client), roots)
            session.replaceLibraries(listOf(second))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(client), roots) }
            client.writeText(customer.replace("exchange(x, y)", "exchange(x, g.parent, y)"))
            session.check(listOf(client), roots)
            client.writeText(customer)
            session.replaceLibraries(listOf(first))
            session.check(listOf(client), roots)
        }
    }
}
