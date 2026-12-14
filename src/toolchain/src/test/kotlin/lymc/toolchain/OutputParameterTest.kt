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

internal class OutputParameterTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val base = """
        package api
        universe u, v
        public interface Reader<C: Type u, out A: Type v> { fun read(x: C): A }
        public fun fetch<C: Type u, A: Type v>(x: C, context reader: Reader<C, A>): A #transparent = reader.read(x)
        public fun applyTo<C: Type u, A: Type v>(x: C, context reader: Reader<C, A>, f: (A) -> Nat): Nat #transparent =
            f(reader.read(x))
        public fun counts(): Reader<Nat, Nat> #transparent = Reader.mk<Nat, Nat>({ x: Nat -> Nat.Succ(x) })
        public fun flags(): Reader<Nat, Bool> #transparent = Reader.mk<Nat, Bool>({ x: Nat -> Bool.true })
        public val kinds: Reader<Nat, Type> #transparent = Reader.mk<Nat, Type>({ x: Nat -> Nat })
    """.trimIndent()

    private fun publish(): LogicLibraryInput {
        val file = source("api/Readers.lymx", base)
        val library = root.resolve("readers.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(file), roots, library, "api") }
        Files.delete(file)
        return LogicLibraryInput(library, publication.sha256)
    }

    private val imports = """
        package client
        import api.fetch
        import api.applyTo
        import api.counts
        import api.flags
        import api.kinds
    """.trimIndent()

    @Test fun inputsAloneDetermineTheResultAndItsUniverseWithoutImportingTheRecordName() {
        val input = publish()
        val path = source("client/Read.lymx", "")
        clientSession(listOf(input)).use { session ->
            fun check(extra: String) {
                path.writeText("$imports\n$extra")
                val result = session.check(listOf(path), roots)
                result.selectExport("client.law").owner.replay(LName("client.law"))
            }
            val client = """
                public fun run(x: Nat): Nat #transparent {
                    val y = withContext(num = counts()) { fetch(x = x) }
                    return y
                }
                public theorem law(x: Nat): run(x) == Nat.Succ(x) by proof { @exact(refl) }
                public theorem logical(x: Nat): withContext(flag = flags()) { fetch(x) } == Bool.true by proof { @exact(refl) }
                public fun higher(x: Nat): Type #transparent {
                    val value = withContext(kinds) { fetch(x) }
                    return value
                }
                public theorem higherLaw(x: Nat): higher(x) == Nat by proof { @exact(refl) }
                public fun mapped(x: Nat): Nat #transparent = withContext(num = counts()) { applyTo(x, { a -> Nat.Succ(a) }) }
                public theorem mappedLaw(x: Nat): mapped(x) == Nat.Succ(Nat.Succ(x)) by proof { @exact(refl) }
                public fun direct(x: Nat): Nat = withContext(first = counts(), second = flags()) { fetch(x, counts()) }
                public fun same(x: Nat): Nat = withContext(a = counts(), b = counts()) { fetch(x) }
            """.trimIndent()
            check(client)
            fun reject(body: String, vararg parts: String) {
                val error = assertFailsWith<LogicDiagnostic> { check("$client\npublic fun bad(x: Nat): Nat = $body") }
                for (part in parts) assertContains(error.message.orEmpty(), part)
            }
            for (call in listOf("fetch(x)", "fetch<Nat, Nat>(x)", "fetch(x = x)")) {
                for (values in listOf("num = counts(), flag = flags()", "flag = flags(), num = counts()")) {
                    reject("withContext($values) { $call }", "ambiguous lexical context", "num", "flag", "Nat", "Bool")
                }
                reject("withContext(num = counts()) { withContext(flag = flags()) { $call } }", "output mismatch", "Bool", "Nat")
            }
            reject("withContext(num = counts()) { fetch(Bool.true) }", "missing lexical context")
            check(client)
        }
    }

    @Test fun onlyInputPositionsCanDriveAnInstanceAndParentRolesSupplyActualOutputs() {
        val input = publish()
        val path = source("client/Derived.lymx", "")
        val prefix = """
            package client
            import api.*
            public interface Child<C: Type, A: Type>: Reader<C, A> {}
            public interface Box<A: Type> { context val item: A }
            public fun unwrap<A: Type>(): Reader<Box<A>, A> #transparent =
                Reader.mk<Box<A>, A>({ x: Box<A> -> x.item })
            public fun inherited(c: Child<Nat, Bool>, x: Nat): Bool #transparent {
                val result = withContext(c) { fetch(x) }
                return result
            }
            public theorem law(c: Child<Nat, Bool>, x: Nat): inherited(c, x) == c.parent.read(x) by proof { @exact(refl) }
            public fun built<A: Type>(box: Box<A>): A #transparent {
                val value = withContext(instance unwrap) { fetch(box) }
                return value
            }
            public theorem builtLaw<A: Type>(box: Box<A>): built(box) == box.item by proof { @exact(refl) }
        """.trimIndent()
        clientSession(listOf(input)).use { session ->
            fun check(extra: String) {
                path.writeText("$prefix\n$extra")
                val result = session.check(listOf(path), roots)
                result.selectExport("client.builtLaw").owner.replay(LName("client.builtLaw"))
            }
            check("")
            val bad = assertFailsWith<LogicDiagnostic> {
                check("""
                    public fun fabricate<A: Type>(context b: Box<A>): Reader<Nat, A> =
                        Reader.mk<Nat, A>({ x: Nat -> b.item })
                    public fun wrong(x: Nat): Nat = withContext(instance fabricate) { fetch(x) }
                """.trimIndent())
            }
            assertContains(bad.message.orEmpty(), "must determine its generic arguments from the result inputs")
        }
    }

    @Test fun aNonTrailingTypeAndAnIndexFeedAnotherContextThroughAnAlias() {
        val source = source("client/Indexed.lymx", "")
        val program = """
            package client
            public interface Indexed<out A: Type, C: Type, out n: Nat> { fun read(x: C): A }
            public type Access<C: Type, A: Type, n: Nat> = Indexed<A, C, n>
            public interface Mark<n: Nat> { context val item: Nat }
            public fun code<C: Type, A: Type, n: Nat>(x: C, context reader: Access<C, A, n>, context mark: Mark<n>):
                Nat #transparent = mark.item
            public fun run(x: Nat, first: Indexed<Bool, Nat, 3>, second: Indexed<Bool, Bool, 4>,
                           three: Mark<3>, four: Mark<4>): Nat #transparent =
                withContext(firstReader = first, secondReader = second, three, four) { code(x) }
            public theorem law(x: Nat, first: Indexed<Bool, Nat, 3>, second: Indexed<Bool, Bool, 4>,
                               three: Mark<3>, four: Mark<4>):
                run(x, first, second, three, four) == three.item by proof { @exact(refl) }
        """.trimIndent()
        source.writeText(program)
        compileClient(source).selectExport("client.law").owner.replay(LName("client.law"))
        source.writeText(program.replace("second, three, four) {", "second, four) {"))
        assertContains(assertFailsWith<LogicDiagnostic> { compileClient(source) }.message.orEmpty(), "missing lexical context")
        source.writeText(program.replace("Indexed<Bool, Bool, 4>", "Indexed<Bool, Nat, 4>"))
        val failure = assertFailsWith<LogicDiagnostic> { compileClient(source) }
        for (part in listOf("ambiguous lexical context", "firstReader", "secondReader", "Nat(3)", "Nat(4)")) {
            assertContains(failure.message.orEmpty(), part)
        }
    }

    @Test fun aMissingInputCannotBeGuessedFromAnOutputOrASingleAvailableDictionary() {
        val path = source("client/Guess.lymx", """
            package client
            import api.*
            public fun via<C: Type, A: Type>(context r: Reader<C, A>): C -> A = r.read
            public fun missing(): Nat {
                val f = withContext(num = counts()) { via() }
                return f(0)
            }
        """)
        val missing = assertFailsWith<LogicDiagnostic> {
            clientSession(listOf(publish())).use { it.check(listOf(path), roots) }
        }
        assertContains(missing.message.orEmpty(), "cannot infer input 1")
    }

    @Test fun effectCallsUseTheSameInputPriorityEvenWhenTheOutputIsAlreadyKnown() {
        val input = publish()
        val path = source("client/Call.lym", "")
        val prefix = """
            package client
            import api.*
            public fun read<C: Type, A: Type>(x: C, context reader: Reader<C, A>): A #nothrow {
                return reader.read(x)
            }
            public fun twice<C: Type, A: Type, B: Type>(x: C, context second: Reader<A, B>,
                                                       context first: Reader<C, A>): B #nothrow {
                val value = first.read(x)
                return second.read(value)
            }
            public fun chained(x: Nat, from: Reader<Nat, Bool>, to: Reader<Bool, Nat>): Nat #nothrow {
                return withContext(from, to) {
                    val result = twice(x)
                    result
                }
            }
        """.trimIndent()
        clientSession(listOf(input)).use { session ->
            fun check(body: String) {
                path.writeText("$prefix\npublic fun run(x: Nat): Nat #nothrow { return $body }")
                session.check(listOf(path), roots)
            }
            val entries = "num = counts(), flag = flags()"
            check("withContext($entries) { read(x, counts()) }")
            for (call in listOf("read(x)", "read<Nat, Nat>(x)", "read(x = x)")) {
                val ambiguous = assertFailsWith<LogicDiagnostic> { check("withContext($entries) { $call }") }
                for (part in listOf("ambiguous lexical context", "num", "flag", "Nat", "Bool")) {
                    assertContains(ambiguous.message.orEmpty(), part)
                }
                val wrong = assertFailsWith<LogicDiagnostic> { check("withContext(flag = flags()) { $call }") }
                assertContains(wrong.message.orEmpty(), "output mismatch")
            }
            check("withContext(num = counts()) { read(x) }")
        }
    }

    @Test fun aDependentInputIsRejectedAtItsDeclaration() {
        val file = source("client/Invalid.lymx", """
            package client
            public interface Bad<out A: Type, k: A> { context val value: A }
        """)
        val failure = assertFailsWith<LogicDiagnostic> { compileClient(file) }
        assertContains(failure.message.orEmpty(), "input 'k' cannot depend on an output")
    }

    @Test fun changingOnlyTheOutputMarkerInvalidatesTheUnchangedClient() {
        val declarations = source("api/Readers.lymx", base)
        val customer = source("client/Read.lymx", """
            $imports
            public fun use(x: Nat): Nat #transparent {
                val y = withContext(num = counts()) { fetch(x) }
                return y
            }
            public theorem law(x: Nat): use(x) == Nat.Succ(x) by proof { @exact(refl) }
        """)
        fun compileBoth() = compileClient(declarations, customer)
        compileBoth()
        assertEquals(setOf("client", "api"), compileBoth().restoredModules.toSet())
        declarations.writeText(base.replace("out A:", "A:"))
        val failure = assertFailsWith<LogicDiagnostic> { compileBoth() }
        val clean = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(declarations, customer), roots) }
        }
        assertContains(failure.message.orEmpty(), "cannot infer")
        assertEquals(clean.message, failure.message)
        declarations.writeText(base)
        compileBoth().selectExport("client.law").owner.replay(LName("client.law"))
    }

    @Test fun replayTracksOutputsOfARecordThatTheCustomerNeverNames() {
        val fixed = base.replace("out A:", "A:")
        val declarations = source("api/Readers.lymx", fixed)
        val customer = source("client/Read.lymx", """
            $imports
            public theorem picked(x: Nat):
                withContext(num = counts(), flag = flags()) { fetch<Nat, Nat>(x) } == fetch(x, counts())
                by proof { @exact(refl) }
        """)
        val files = listOf(declarations, customer)
        val events = mutableListOf<DeclarationWork>()
        fun check(text: String) {
            declarations.writeText(text)
            events.clear()
            clientSession().use { it.checkForReport(files, roots, null, events) }
        }
        check(fixed)
        check(fixed + "\npublic fun spare(): Nat = 1")
        assertEquals(true, events.single { it.module == "client" }.replayed)
        val failure = assertFailsWith<LogicDiagnostic> { check(base) }
        assertContains(failure.message.orEmpty(), "ambiguous lexical context")
        assertEquals(false, events.single { it.module == "client" }.replayed)
        val clean = assertFailsWith<LogicDiagnostic> { CompilationSession().use { it.check(files, roots) } }
        assertEquals(clean.message, failure.message)
        assertEquals(clean.span, failure.span)
    }

    @Test fun aRehashedInterfaceCannotMarkAnAbsentParameterOrAFunction() {
        val contents = PublishedLogicLibrary.read(publish()).contents
        val api = contents.modules.getValue("api")
        val pkg = api.packages.getValue("api")
        val file = pkg.files.single()
        val path = source("client/Read.lymx", "package client\nimport api.*")
        for ((target, slot) in listOf("Reader" to 2, "fetch" to 0)) {
            val declarations = file.declarations.map { group -> group.map { symbol ->
                if (symbol.sourceSpelling == target) symbol.copy(sourceShape = DeclarationShape.Outputs(setOf(slot)))
                else symbol
            } }
            val changed = pkg.copy(files = listOf(file.copy(declarations = declarations)))
            val module = api.copy(packages = mapOf("api" to changed))
            val library = root.resolve("changed.lymlib")
            Files.write(library, LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to module))))
            val input = LogicLibraryInput(library, ArtifactIdentity.file(library).hex)
            val failure = assertFailsWith<LogicInputError>(target) {
                CompilationSession(listOf(input)).use { it.check(listOf(path), roots) }
            }
            assertContains(failure.message.orEmpty(), "invalid dictionary outputs")
        }
    }
}
