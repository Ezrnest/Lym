package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotEquals
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import lymc.testing.testResource

internal class PolynomialTacticTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private fun text(name: String) = testResource("fixtures/proofs/polynomial/$name.lymx").readText()

    private fun publish(owner: String, sources: Map<String, String>): LogicLibraryInput {
        val files = sources.map { (file, body) -> source("$owner/$file.lymx", body) }
        val archive = root.resolve("$owner.lymlib")
        val publication = CompilationSession().use { it.publishInterface(files, roots, archive, owner) }
        files.forEach(Files::delete)
        return LogicLibraryInput(archive, publication.sha256)
    }

    private fun algebra() = publish("algebra", listOf("Ring", "SortedFold", "Polynomial", "Certificates").associateWith {
        text("algebra/$it")
    })

    @Test fun onlyTheEntryIsVisibleAndTheActualOperationsMustMatchTheGoal() {
        val strategy = publish("strategy", mapOf("Ring" to text("strategy/Ring")))
        val library = PublishedLogicLibrary.read(strategy).contents.modules.getValue("strategy")
        assertEquals(setOf(LName("strategy.ring")), library.surface!!.tacticImplementations.keys)
        val inputs = listOf(strategy, algebra())
        val original = text("client/Basic").replace("import strategy.ring", "import strategy.*")
        val basic = source("client/Basic.lymx", original)
        val files = listOf(basic, source("client/Ring.lymx", text("client/Ring")),
            source("client/Natural.lymx", text("client/Natural")))
        CompilationSession(inputs).use { session ->
            val checked = session.check(files, roots)
            for (name in listOf("automatedSquare", "naturalSquare", "distribute", "permuted")) {
                val theorem = LName("client.$name")
                val report = checked.selectExport(theorem.value).owner.replayDependencies(theorem)
                assertEquals(setOf("algebra.agree", "algebra.normalizedAdd", "algebra.normalizedMul").map(::LName).toSet(),
                    report.opaqueTheorems)
                assertEquals(emptySet(), report.axioms)
            }
            fun reject(changed: String, error: String) {
                basic.writeText(changed)
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(basic), roots) }
                assertContains(failure.message.orEmpty(), error)
            }
            reject(original + "\npublic ghost fun steal(): Type = Expression", "unknown logical name 'Expression'")
            reject(original + "\npublic ghost fun steal(x: Nat): Nat = normalize(x)", "unknown logical name 'normalize'")
            reject(original.replaceFirst("certificates(s)", "s.parent"), "ring: missing field")
            reject(original.replaceFirst("s: CommSemiring<A>, x: A", "s: CommSemiring<A>, t: CommSemiring<A>, x: A")
                .replaceFirst("certificates(s)", "certificates(t)"), "@ring failed: type mismatch")
            reject(original.replace("op(x, y), s.parent.multiplication.op(y, y)",
                "op(y, y), s.parent.multiplication.op(y, y)"), "@ring failed: type mismatch")
            reject(original + "\npublic theorem unrelated<A: Type u>(s: CommSemiring<A>, P: Prop): P by proof " +
                "{ @ring(certificates(s)) }", "ring: expected an equality")
            basic.writeText(original)
            session.check(files, roots)
        }
    }

    @Test fun changingOnlyThePrivateNormalizerInvalidatesClientReplay() {
        val provider = text("strategy/Ring")
        val algebra = algebra()
        val files = listOf(source("client/Basic.lymx", text("client/Basic")))
        fun strategy(code: String) = publish("strategy", mapOf("Ring" to code))
        fun check(library: LogicLibraryInput) = clientSession(listOf(algebra, library)).use { it.check(files, roots) }
        val first = strategy(provider)
        check(first)
        assertContains(check(first).restoredModules, "client")
        val changed = strategy(provider.replace("field(ops.kit, \"mul\"", "field(ops.kit, \"add\""))
        assertNotEquals(first.sha256, changed.sha256)
        val error = assertFailsWith<LogicDiagnostic> { check(changed) }
        assertContains(error.message.orEmpty(), "@ring failed: type mismatch")
        val restored = strategy(provider)
        assertEquals(first.sha256, restored.sha256)
        check(restored).selectExport("client.automatedSquare")
    }
}
