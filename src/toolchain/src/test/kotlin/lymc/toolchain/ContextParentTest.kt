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

internal class ContextParentTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val base = """
        package api
        public interface Tag<A: Type> { context val key: A }
        public interface Wrapper<A: Type>: Tag<A> { context val other: Tag<A> }
        public interface Child<A: Type>: Wrapper<A> as chosen {}
        public fun read(context t: Tag<Nat>): Nat #transparent = t.key
        public fun fetch(): Child<Nat> #transparent =
            Child.mk<Nat>(Wrapper.mk<Nat>(Tag.mk<Nat>(5), Tag.mk<Nat>(8)))
    """.trimIndent()

    private val namedBase = base.replace(": Tag<A> {", ": Tag<A> as primary {")
    private val fieldBase = base.replace(": Tag<A> {", " { context val primary: Tag<A>")

    private fun publish(declarations: String = base): LogicLibraryInput {
        val file = source("api/Tags.lymx", declarations)
        val library = root.resolve("tags.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(file), roots, library, "api") }
        Files.delete(file)
        return LogicLibraryInput(library, publication.sha256)
    }

    @Test fun namedAndProjectedOperandsInferTheCarrierBeforeCheckingTheDependentIndex() {
        val input = publish(base + "\n" + """
            public val numbered: Child<Nat> #transparent = fetch()
            public interface Holder { val tag: Child<Nat> }
            public interface Both: Tag<Nat> as left, Tag<Nat> as right {}
            public val split: Both #transparent = Both.mk(Tag.mk<Nat>(5), Tag.mk<Nat>(8))
            public fun conflict(): Both #transparent = split
            public fun wrap<A: Type>(tag: Tag<A>): Child<A> #transparent =
                Child.mk<A>(Wrapper.mk<A>(tag, tag))
            public interface Stamp<A: Type, t: Tag<A>> { val value: A }
            public fun stamped<A: Type>(t: Tag<A>, x: Stamp<A, t>): A #transparent = x.value
            public fun keyOf<A: Type>(t: Tag<A>): A #transparent = t.key
        """.trimIndent())
        val path = source("client/Inputs.lymx", "")
        val program = """
            package client
            import api.*
            public fun selected(): Nat #transparent {
                val value = stamped(numbered, Stamp.mk<Nat, Tag.mk<Nat>(5)>(9))
                return value
            }
            public fun nested(h: Holder): Nat #transparent {
                val value = keyOf(h.tag)
                return value
            }
            public fun shadow(numbered: Child<Bool>): Bool #transparent {
                val value = keyOf(numbered)
                return value
            }
            public theorem result(): selected() == 9 by proof { @exact(refl) }
            public theorem projected(h: Holder): nested(h) == h.tag.key by proof { @exact(refl) }
            public theorem named(): keyOf(numbered) == 5 by proof { @exact(refl) }
            public theorem inferred(): keyOf(numbered) == keyOf(numbered) by proof { @exact(refl) }
            public theorem path(h: Holder): keyOf(h.tag) == keyOf(h.tag) by proof { @exact(refl) }
            public fun dependent(): Nat #transparent {
                val value = stamped(fetch(), Stamp.mk<Nat, Tag.mk<Nat>(5)>(7))
                return value
            }
            public theorem built(): keyOf(fetch()) == 5 by proof { @exact(refl) }
            public theorem actual(): dependent() == 7 by proof { @exact(refl) }
            public theorem many(): keyOf(wrap(wrap(fetch()))) == 5 by proof { @exact(refl) }
        """.trimIndent()
        clientSession(listOf(input)).use { session ->
            fun check(text: String): CheckedCompilation {
                path.writeText(text)
                return session.check(listOf(path), roots)
            }
            val checked = check(program)
            for (name in listOf("result", "projected", "named", "inferred", "path", "built", "actual", "many")) {
                checked.selectExport("client.$name").owner.replay(LName("client.$name"))
            }
            val mismatch = assertFailsWith<LogicDiagnostic> { check(program.replace("Tag.mk<Nat>(5)", "Tag.mk<Nat>(8)")) }
            assertContains(mismatch.message.orEmpty(), "type mismatch")
            val wrongIndex = program.replace("Tag.mk<Nat>(5)>(7)", "Tag.mk<Nat>(8)>(7)")
            assertContains(assertFailsWith<LogicDiagnostic> { check(wrongIndex) }.message.orEmpty(), "type mismatch")
            for (value in listOf("split", "conflict()")) {
                val conflict = assertFailsWith<LogicDiagnostic> { check(program.replace("keyOf(h.tag)", "keyOf($value)")) }
                for (part in listOf("ambiguous", "left", "right")) assertContains(conflict.message.orEmpty(), part)
            }
        }
    }

    @Test fun onlyVisibleRolesParticipateAfterPublicationAndAliasing() {
        val input = publish()
        val path = source("client/Read.lymx", "")
        clientSession(listOf(input)).use { session ->
            fun check(imports: String) {
                path.writeText("""
                    package client
                    import api.read
                    import api.fetch
                    $imports
                    public fun selected(): Nat #transparent = withContext(fetch()) { read() }
                    public theorem choice(): selected() == 5 by proof { @exact(refl) }
                """.trimIndent())
                session.check(listOf(path), roots).selectExport("client.choice").owner.replay(LName("client.choice"))
            }
            val outer = "import api.Child.chosen as first"
            val inner = "import api.Wrapper.super as second"
            check("$outer\n$inner")
            for (imports in listOf("", inner, outer, "$outer\nimport api.Wrapper.other as second")) {
                assertContains(assertFailsWith<LogicDiagnostic> { check(imports) }.message.orEmpty(), "missing lexical context")
            }
            check("import api.*")
        }
    }

    @Test fun implicitReadsAndArgumentsRespectTheVisibilityOfEveryPublishedEdge() {
        val input = publish()
        val path = source("client/Read.lymx", "")
        clientSession(listOf(input)).use { session ->
            val imports = listOf("api.Child.chosen", "api.Wrapper.super", "api.Tag.key")
            fun check(names: List<String>, expression: String) {
                val visible = names.joinToString("\n") { "import $it" }
                path.writeText("package client\nimport api.fetch\nimport api.read\n$visible\n" +
                    "public theorem projected(): $expression == 5 by proof { @exact(refl) }")
                session.check(listOf(path), roots).selectExport("client.projected").owner.replay(LName("client.projected"))
            }
            for (expression in listOf("fetch().key", "read(fetch())")) {
                check(imports, expression)
                for (missing in imports.take(if (expression == "fetch().key") 3 else 2)) {
                    assertFailsWith<LogicDiagnostic> { check(imports - missing, expression) }
                }
                check(imports, expression)
            }
        }
    }

    @Test fun exactThenParentsThenBuildersAtEachDepthAndAllPathsHaveEqualRank() {
        val input = publish()
        val path = source("client/Check.lymx", "")
        val prefix = """
            package client
            import api.*
            public interface Both<A: Type>: Tag<A> as direct, Child<A> as deep {}
            public fun other(context w: Wrapper<Nat>): Tag<Nat> #transparent = w.other
            public fun fallback(): Tag<Nat> #transparent = Tag.mk<Nat>(11)
            public fun inherited(context t: Tag<Nat>, c: Child<Nat>): Nat #transparent =
                withContext(c, instance fallback) { read() }
            public fun exact(t: Tag<Nat>, c: Child<Nat>): Nat #transparent =
                withContext(c, instance fallback, t) { read() }
            public fun built(c: Child<Nat>): Nat #transparent =
                withContext(c) { withContext(instance other) { read() } }
            public theorem inner(c: Child<Nat>, t: Tag<Nat>): inherited(t, c) == c.key by proof { @exact(refl) }
            public theorem innerExact(c: Child<Nat>, t: Tag<Nat>): exact(t, c) == t.key by proof { @exact(refl) }
            public theorem innerRule(c: Child<Nat>): built(c) == c.chosen.other.key by proof { @exact(refl) }
            public fun explicit(b: Both<Nat>): Nat #transparent = withContext(b) { read(b.direct) }
            public fun merged(c: Child<Nat>): Nat #transparent =
                withContext(b = Both.mk<Nat>(c.chosen.super, c)) { read() }
            public theorem same(c: Child<Nat>): merged(c) == c.key by proof { @exact(refl) }
        """.trimIndent()
        clientSession(listOf(input)).use { session ->
            fun check(extra: String) {
                path.writeText("$prefix\n$extra")
                val checked = session.check(listOf(path), roots)
                for (name in listOf("inner", "innerExact", "innerRule", "same")) {
                    checked.selectExport("client.$name").owner.replay(LName("client.$name"))
                }
            }
            check("")
            for (entries in listOf("pair = b, instance fallback", "instance fallback, pair = b")) {
                val failure = assertFailsWith<LogicDiagnostic> {
                    check("public fun conflict(context t: Tag<Nat>, b: Both<Nat>): Nat = withContext($entries) { read() }")
                }
                for (part in listOf("ambiguous lexical context", "pair.direct", "pair.deep.chosen.super")) {
                    assertContains(failure.message.orEmpty(), part)
                }
            }
            check("")
        }
    }

    @Test fun aLaterRoleUsesTheEarlierProjectionOfThisVeryReceiver() {
        val file = source("client/Dependent.lymx", """
            package client
            public interface Key { context val n: Nat }
            public interface Entry<key: Key> { context val item: Nat }
            public interface Index: Key as key, Entry<key> as entry {}
            public fun lookup(key: Key, context entry: Entry<key>): Nat #transparent = entry.item
            public fun found(index: Index): Nat #transparent = withContext(index) { lookup(index.key) }
            public theorem result(index: Index): found(index) == index.entry.item by proof { @exact(refl) }
        """)
        val checked = compileClient(file)
        checked.selectExport("client.result").owner.replay(LName("client.result"))
        Files.writeString(file, Files.readString(file) +
            "\npublic fun wrong(first: Index, second: Index): Nat = withContext(first) { lookup(second.key) }")
        val failure = assertFailsWith<LogicDiagnostic> { compileClient(file) }
        assertContains(failure.message.orEmpty(), "missing lexical context")
        assertContains(failure.message.orEmpty(), "client.Entry")
    }

    @Test fun replayDistinguishesAParentFromAnOrdinaryFieldWithTheSameTypeAndName() {
        val declarations = source("api/Tags.lymx", namedBase)
        val customer = source("client/Read.lymx", """
            package client
            import api.*
            public fun value(c: Child<Nat>): Nat #transparent = withContext(c) { read() }
            public theorem law(): value(fetch()) == 5 by proof { @exact(refl) }
        """)
        fun compileBoth() = compileClient(declarations, customer)
        compileBoth()
        assertEquals(setOf("client", "api"), compileBoth().restoredModules.toSet())
        declarations.writeText(fieldBase)
        val failure = assertFailsWith<LogicDiagnostic> { compileBoth() }
        val clean = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(declarations, customer), roots) }
        }
        assertContains(failure.message.orEmpty(), "missing lexical context")
        assertEquals(clean.message, failure.message)
        declarations.writeText(namedBase)
        compileBoth().selectExport("client.law").owner.replay(LName("client.law"))
    }

    @Test fun aNewParentOutranksTheOldBuilderEvenWhenThePreviousRoleLookupWasEmpty() {
        val builder = "\npublic fun second(context w: Wrapper<Nat>): Tag<Nat> #transparent = w.other"
        val both = namedBase + builder
        val fields = fieldBase + builder
        val declarations = source("api/Tags.lymx", fields)
        val customer = source("client/Read.lymx", """
            package client
            import api.*
            public theorem explicit(w: Wrapper<Nat>): read(w.other) == w.other.key by proof { @exact(refl) }
            public theorem law(w: Wrapper<Nat>): withContext(w, instance second) { read() } == w.other.key
                by proof { @exact(refl) }
        """)
        val files = listOf(declarations, customer)
        val events = mutableListOf<DeclarationWork>()
        fun check(text: String): CheckedCompilation {
            declarations.writeText(text)
            events.clear()
            return clientSession().use { it.checkForReport(files, roots, null, events) }
        }
        fun reused() = events.filter { it.module == "client" && it.replayed }.map { it.name!!.value }
        check(fields)
        check(fields + "\npublic fun spare(): Nat = 1")
        assertEquals(listOf("client.explicit", "client.law"), reused())
        val changed = assertFailsWith<LogicDiagnostic> { check(both) }
        assertEquals(listOf("client.explicit"), reused())
        val clean = assertFailsWith<LogicDiagnostic> { CompilationSession().use { it.check(files, roots) } }
        assertEquals(clean.message, changed.message)
        assertEquals(clean.span, changed.span)
        assertEquals(4, changed.span.start.line)
        check(fields).selectExport("client.law").owner.replay(LName("client.law"))
    }

    @Test fun aLongerPathCannotBeSilentlyDroppedInFavorOfAnOuterBinding() {
        val file = source("chain/Test.lymx", "")
        val prefix = buildString {
            appendLine("package chain")
            appendLine("public interface Link0 { context val n: Nat }")
            for (index in 1..33) appendLine("public interface Link$index: Link${index - 1} {}")
            appendLine("public fun read(context v: Link0): Nat #transparent = v.n")
        }
        clientSession().use { session ->
            fun check(length: Int) {
                file.writeText(prefix + "public fun run(context other: Link0, path: Link$length): Nat = " +
                    "withContext(start = path) { read() }")
                session.check(listOf(file), roots)
            }
            check(32)
            val error = assertFailsWith<LogicDiagnostic> { check(33) }
            assertContains(error.message.orEmpty(), "budget exhausted (parent depth 32)")
            assertContains(error.message.orEmpty(), "start.super")
        }
    }

    @Test fun parentMetadataRequiresLeadingRecordFieldsEvenOnARehashedInterface() {
        val contents = PublishedLogicLibrary.read(publish()).contents
        val api = contents.modules.getValue("api")
        val pkg = api.packages.getValue("api")
        val file = pkg.files.single()
        val path = source("client/Read.lymx", "package client\nimport api.*")
        for (invalid in listOf("Tag.key", "Wrapper.other", "read")) {
            val target = file.declarations.flatten().single { it.sourceSpelling == invalid }
            val declarations = file.declarations.map { slot -> slot.map { symbol ->
                when {
                    symbol.name == LName("api.Wrapper.super") -> symbol.copy(sourceShape = null)
                    symbol === target -> symbol.copy(sourceShape = DeclarationShape.Parent)
                    else -> symbol
                }
            } }
            val changed = pkg.copy(files = listOf(file.copy(declarations = declarations)))
            val module = api.copy(packages = mapOf("api" to changed))
            val library = root.resolve("changed.lymlib")
            Files.write(library, LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to module))))
            val input = LogicLibraryInput(library, ArtifactIdentity.file(library).hex)
            val failure = assertFailsWith<LogicInputError>(invalid) {
                CompilationSession(listOf(input)).use { it.check(listOf(path), roots) }
            }
            assertContains(failure.message.orEmpty(), "invalid record parent roles")
        }
    }
}
