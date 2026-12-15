package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.artifact.ArtifactIdentity
import lymc.core.LName
import lymc.elab.DeclarationShape
import lymc.elab.LogicDiagnostic

internal class AttachedInstanceTest : ReplayCacheFixture() {
    private val declarations = """
        package api
        public interface Source { val n: Nat }
        public interface Target { val n: Nat }
        public fun read(context t: Target): Nat #transparent = t.n
    """.trimIndent()
    private val builder =
        "public instance fun build(context s: Source): Target #transparent = Target.mk(s.n)"

    @Test fun publicRulesFollowTheSourceIdentityWithoutImportingTheFunction() {
        val definitions = source("api/Records.lymx", declarations)
        val rules = source("api/Rules.lymx", """
            package api
            public theorem earlier(context s: Source): read() == s.n by proof { @exact(refl) }
            $builder
            public fun other(context s: Source): Target #transparent = Target.mk(42)
        """)
        val sources = listOf(root.resolve("sources"))
        val archive = root.resolve("records.lymlib")
        val input = clientSession().use { session ->
            val published = session.publishInterface(listOf(rules, definitions), sources, archive)
            LogicLibraryInput(archive, published.sha256)
        }
        Files.delete(definitions)
        Files.delete(rules)
        val client = source("client/Use.lymx", """
            package client
            import api.Source as Input
            import api.read
            public fun direct(context s: Input): Nat #transparent = read()
            public theorem law(context s: Input): direct(s) == s.n by proof { @exact(refl) }
        """)
        clientSession(listOf(input)).use { session ->
            fun verify() {
                val checked = session.check(listOf(client), sources)
                checked.selectExport("client.law").owner.replay(LName("client.law"))
            }
            val text = Files.readString(client)
            verify()
            client.writeText(text.replace("import api.read", "import api.*"))
            verify()
            client.writeText(text.replace("= read()", "= build(s).n"))
            assertFailsWith<LogicDiagnostic> { verify() }
            client.writeText(text + "\npublic instance fun illegal(context s: Input): Input = s")
            val external = assertFailsWith<LogicDiagnostic> { verify() }
            assertContains(external.message.orEmpty(), "public record defined in this package")
            client.writeText(text)
        }

        // Even a well-formed alternate record identity must agree with the installed telescope.
        val contents = PublishedLogicLibrary.read(input).contents
        val published = contents.modules.getValue("api")
        val pkg = published.packages.getValue("api")
        val file = pkg.files.single()
        val forged = file.declarations.map { slot -> slot.map { symbol ->
            val key = symbol.instance
            if (key == null) symbol else {
                val shape = symbol.sourceShape as DeclarationShape.Function
                symbol.copy(sourceShape = shape.copy(instance = key.copy(source = key.target)))
            }
        } }
        val invalid = published.copy(packages = mapOf("api" to pkg.copy(files = listOf(file.copy(declarations = forged)))))
        val modified = root.resolve("modified.lymlib")
        Files.write(modified, LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to invalid))))
        val rejected = assertFailsWith<LogicInputError> {
            clientSession(listOf(LogicLibraryInput(modified, ArtifactIdentity.file(modified).hex))).use {
                it.check(listOf(client), sources)
            }
        }
        assertContains(rejected.message.orEmpty(), "inconsistent source record")
    }

    @Test fun addingACompetitorInvalidatesAnUnchangedClientEvenIfTheOldProofStillChecks() {
        val original = declarations + "\n" + builder
        val provider = source("api/Records.lymx", original)
        val client = source("client/Use.lymx", """
            package client
            import api.Source
            import api.read
            public theorem law(context s: Source): read() == s.n by proof { @exact(refl) }
        """)
        val other = "\npublic fun other(context s: Source): Target #transparent = Target.mk(42)"
        compileClient(client)
        provider.writeText(original + other)
        assertEquals(1, compileClient(client).moduleWork.getValue("client").replayedProofGroups)
        provider.writeText(original + other.replace("public fun", "public instance fun"))
        val error = assertFailsWith<LogicDiagnostic> { compileClient(client) }
        assertContains(error.message.orEmpty(), "ambiguous lexical context")
    }

    @Test fun resultIdentityRespectsAliasesAndTheRuleCarriesStaticParameters() {
        source("target/Pair.lymx", """
            package target
            public interface ResultBox<A: Type, n: Nat> { val value: A }
            public fun get<A: Type, n: Nat>(context t: ResultBox<A, n>): A #transparent = t.value
        """)
        source("api/Outer.lymx", """
            package api
            import target.ResultBox as Wrapper
            public interface Outer<A: Type> { val item: A }
            public instance fun attach<A: Type, n: Nat>(context s: Outer<A>): Wrapper<A, n> #transparent =
                Wrapper.mk<A, n>(s.item)
        """)
        val client = source("client/Use.lymx", """
            package client
            import api.Outer as Box
            import target.get
            public theorem law<A: Type>(context s: Box<A>): get<A, 2>() == s.item by proof { @exact(refl) }
        """)
        val law = compileClient(client).selectExport("client.law")
        law.owner.replay(law.name)
    }

    @Test fun sourceRegistrationIsRestrictedAndRuleWithdrawalInvalidatesProofReuse() {
        val file = source("api/Records.lymx", declarations)
        val theorem = "public theorem use(context s: Source): read() == s.n by proof { @exact(refl) }"
        clientSession().use { session ->
            fun check(body: String) {
                file.writeText(declarations + "\n" + body)
                session.check(listOf(file), listOf(root.resolve("sources")))
            }
            fun reject(body: String, message: String) {
                assertContains(assertFailsWith<LogicDiagnostic> { check(body) }.message.orEmpty(), message)
            }
            check("$theorem\n$builder")
            reject("$theorem\n" + builder.replace("instance ", ""), "missing lexical context")
            check("$theorem\n$builder")
            reject(builder.replace("public ", ""), "requires public visibility")
            reject(builder.replace("build(", "build(n: Nat, "), "Nat index directly in the result inputs")
            reject(builder.replace("build(", "build(b: Bool, "), "requires a Nat index")
            reject(builder.replace("s: Source)", "s: Source, n: Nat)"), "leading Nat index")
            reject(builder.replace("context s", "s"), "exactly one")
            reject(builder.replace("context s", "context a: Source, context s"), "exactly one")
            reject(builder.replace("Source", "Nat"), "public record defined in this package")
            reject("public instance fun bad(context s: Source): Nat = s.n", "checked record types")
            reject(builder.replace("build(", "build<A: Type>("), "generic arguments from the result")
            reject("public instance fun bad(context s: Source): Target #requires static { ok: s.n == s.n } = Target.mk(s.n)",
                "no preconditions")
        }
    }
}
