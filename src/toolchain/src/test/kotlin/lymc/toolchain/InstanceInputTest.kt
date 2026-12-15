package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import lymc.artifact.ArtifactIdentity
import lymc.core.LName
import lymc.elab.BindingQuery
import lymc.elab.DeclarationShape
import lymc.elab.LogicDiagnostic

internal class InstanceInputTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val reader = """
        package access
        universe u, v
        public interface Reader<C: Type u, out A: Type v> { fun read(x: C): A }
        public fun fetch<C: Type u, A: Type v>(x: C, context r: Reader<C, A>): A #transparent = r.read(x)
    """.trimIndent()

    @Test fun resultInputsAndTheSelectedSourceSolveSeparateParametersAcrossPackages() {
        val records = source("access/Reader.lymx", reader)
        val provider = source("api/Readers.lymx", """
            package api
            import access.Reader as View
            universe u, v
            public interface Source<C: Type u, A: Type v> { fun read(x: C): A }
            public interface Child<C: Type u, A: Type v>: Source<C, A>
            public instance fun reader<C: Type u, A: Type v>(context s: Source<C, A>): View<C, A> #transparent =
                View.mk<C, A>(s.read)
            public interface Constant<out A: Type v> { val value: A }
            public instance fun constant<C: Type u, A: Type v>(context s: Constant<A>): View<C, A> #transparent =
                View.mk<C, A>({ x: C -> s.value })
        """)
        val archive = root.resolve("readers.lymlib")
        val input = clientSession().use { session ->
            LogicLibraryInput(archive, session.publishInterface(listOf(provider), roots, archive).sha256)
        }
        Files.delete(records)
        Files.delete(provider)
        val path = source("client/Use.lymx", "")
        val base = """
            package client
            import api.Source as Input
            import api.Child
            import api.Constant
            import access.fetch
            universe u, v
        """.trimIndent()
        val accepted = """
            public fun run<C: Type u, A: Type v>(context s: Input<C, A>, x: C): A #transparent {
                val value = fetch(x)
                return value
            }
            public theorem law<C: Type u, A: Type v>(s: Input<C, A>, x: C): run(s, x) == s.read(x)
                by proof { @exact(refl) }
            public theorem inherited(s: Child<Nat, Bool>, x: Nat): withContext(s) { fetch(x) } == s.read(x)
                by proof { @exact(refl) }
            public fun independent<C: Type u, A: Type v>(context s: Constant<A>, x: C): A #transparent {
                val value = fetch(x)
                return value
            }
            public theorem distinctUniverses(s: Constant<Type>, x: Nat): independent(s, x) == s.value
                by proof { @exact(refl) }
        """.trimIndent()
        clientSession(listOf(input)).use { compiler ->
            fun check(body: String): CheckedCompilation {
                path.writeText("$base\n$body")
                return compiler.check(listOf(path), roots)
            }
            val checked = check(accepted)
            for (name in listOf("law", "inherited", "distinctUniverses")) {
                val proof = checked.selectExport("client.$name")
                proof.owner.replay(proof.name)
            }
            fun reject(body: String, vararg reasons: String) {
                val failure = assertFailsWith<LogicDiagnostic> { check(body) }
                for (reason in reasons) assertContains(failure.message.orEmpty(), reason)
            }
            for (call in listOf("fetch(x)", "fetch<Nat, Nat>(x)")) {
                reject("""
                    public fun ambiguous(context n: Input<Nat, Nat>, context b: Input<Nat, Bool>, x: Nat): Nat = $call
                """, "ambiguous lexical context", "reader(n)", "reader(b)", "Nat", "Bool")
                reject("""
                    public fun inner(context n: Input<Nat, Nat>, b: Input<Nat, Bool>, x: Nat): Nat =
                        withContext(b) { $call }
                """, "output mismatch", "Bool", "Nat")
            }
            reject("public fun missing(context s: Input<Bool, Nat>, x: Nat): Nat = fetch(x)", "missing lexical context")
        }
    }

    @Test fun scopedRulesStillNeedTheResultInputsAloneAndUnconstrainedOutputsStayInvalid() {
        val file = source("access/Rules.lymx", "")
        val declarations = """
            public interface Source<C: Type, A: Type> { fun read(x: C): A }
            public fun local<C: Type, A: Type>(context s: Source<C, A>): Reader<C, A> = Reader.mk<C, A>(s.read)
        """.trimIndent()
        val explicit = "public fun bad(context s: Source<Nat, Bool>, x: Nat): Bool = withContext(instance local) { fetch(x) }"
        val invalid = """
            public interface Hint<C: Type, out A: Type> { val n: Nat }
            public instance fun missing<C: Type, A: Type>(context s: Source<C, Nat>): Hint<C, A> = Hint.mk<C, A>(0)
        """.trimIndent()
        val attached = declarations.replace("public fun local", "public instance fun local")
        for (body in listOf("$declarations\n$explicit", "$attached\n$explicit", "$declarations\n$invalid")) {
            file.writeText("$reader\n$body")
            val error = assertFailsWith<LogicDiagnostic> { compileClient(file) }
            assertContains(error.message.orEmpty(), "generic arguments from the result inputs")
        }
    }

    @Test fun aForeignResultOutputCannotJustifyRegisteringAnOrdinaryFunctionOnLoad() {
        val output = source("access/Hint.lymx", """
            package access
            public interface Hint<C: Type, out A: Type> { val n: Nat }
        """)
        val provider = source("api/Rules.lymx", """
            package api
            import access.Hint as View
            public interface Source<C: Type> { val n: Nat }
            public fun plain<C: Type, A: Type>(context s: Source<C>): View<C, A> = View.mk<C, A>(s.n)
        """)
        val archive = root.resolve("ordinary.lymlib")
        val input = clientSession().use { session ->
            LogicLibraryInput(archive, session.publishInterface(listOf(provider), roots, archive).sha256)
        }
        Files.delete(provider)
        Files.delete(output)
        val contents = PublishedLogicLibrary.read(input).contents
        val published = contents.modules.getValue("api")
        val pkg = published.packages.getValue("api")
        val file = pkg.files.single()
        val forged = file.declarations.map { slot -> slot.map { symbol ->
            if (symbol.sourceSpelling != "plain") symbol else {
                val shape = symbol.sourceShape as DeclarationShape.Function
                val key = BindingQuery.Instances(LName("api.Source"), LName("access.Hint"))
                symbol.copy(sourceShape = shape.copy(instance = key))
            }
        } }
        val invalid = published.copy(packages = mapOf("api" to pkg.copy(files = listOf(file.copy(declarations = forged)))))
        val modified = root.resolve("modified.lymlib")
        Files.write(modified, LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("api" to invalid))))
        val client = source("client/Use.lymx", "package client\nimport api.Source\npublic fun use(s: Source<Nat>): Nat = s.n")
        val bad = LogicLibraryInput(modified, ArtifactIdentity.file(modified).hex)
        val error = assertFailsWith<LogicInputError> {
            clientSession(listOf(bad)).use { it.check(listOf(client), roots) }
        }
        assertContains(error.message.orEmpty(), "generic arguments from the result inputs")
    }
}
