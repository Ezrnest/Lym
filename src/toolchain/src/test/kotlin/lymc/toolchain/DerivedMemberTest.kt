package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.artifact.ArtifactIdentity
import lymc.core.LName
import lymc.elab.LogicDiagnostic

internal class DerivedMemberTest : ReplayCacheFixture() {
    private val declarations = """
        package derived
        universe u
        public interface Target<A: Type u> { val item: A }
        public fun get<A: Type u>(context t: Target<A>): A #transparent = t.item
        public interface Source<A: Type u> {
            val item: A
            fun op(x: A): A
            theorem fixed(x: A): op(x) == x
            fun twice(x: A): A = op(op(x))
            val doubled: A = twice(item)
            instance val target: Target<A> = Target.mk(doubled)
            theorem applied(x: A): twice(x) == x by proof {
                @rewrite(fixed(op(x)))
                @exact(fixed(x))
            }
            theorem again: doubled == item by proof { @exact(applied(item)) }
            fun shadow(item: A): A = item
            fun second<B: Type u>(a: A, b: B): B = b
        }
        public interface Child<A: Type u>: Source<A> {}
    """.trimIndent()

    @Test fun definitionsAreCheckedOutsideTheRecordAndFollowTheActualReceiver() {
        val provider = source("derived/Source.lymx", declarations)
        val roots = listOf(root.resolve("sources"))
        val archive = root.resolve("derived.lymlib")
        val library = clientSession().use { LogicLibraryInput(archive, it.publishInterface(listOf(provider), roots, archive).sha256) }
        Files.delete(provider)
        val client = source("client/Check.lymx", """
            package client
            import derived.Source as Ops
            import derived.get
            import lym.core.eqRefl
            import derived.Child
            universe u
            public theorem inherited<A: Type u>(context c: Child<A>): get<A>() == c.item by proof { @exact(c.again) }
            public theorem proof<A: Type u>(s: Ops<A>, x: A): s.twice(x) == x by proof { @exact(s.applied(x)) }
            public fun make(): Ops<Bool> #transparent =
                Ops.mk(item = true, op = { x -> x }, fixed = { x -> eqRefl(x) })
            public fun test(): Bool #transparent = withContext(s = make()) { s.twice(get<Bool>()) }
            public theorem ok: test() == true by proof { @exact(refl) }
            public theorem generics: make().second<Nat>(true, 5) == 5 by proof { @exact(refl) }
            public theorem shadow: make().shadow(false) == false by proof { @exact(refl) }
        """)
        clientSession(listOf(library)).use { compiler ->
            val checked = compiler.check(listOf(client), roots)
            checked.program("client.test").prepare()
            for (name in listOf("inherited", "proof", "ok", "shadow", "generics")) {
                checked.selectExport("client.$name").owner.replay(LName("client.$name"))
            }
            val text = Files.readString(client)
            client.writeText(text.replace("item = true", "item = true, doubled = false"))
            assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), roots) }
            client.writeText(text)
        }

        val contents = PublishedLogicLibrary.read(library).contents
        val published = contents.modules.getValue("derived")
        val pkg = published.packages.getValue("derived")
        val file = pkg.files.single()
        val forged = file.declarations.map { group -> group.map { symbol ->
            if (symbol.name != LName("derived.Source.twice")) symbol
            else symbol.copy(member = checkNotNull(symbol.member).copy(arity = 0))
        } }
        val changed = published.copy(packages = mapOf("derived" to pkg.copy(files = listOf(file.copy(declarations = forged)))))
        val modified = root.resolve("modified.lymlib")
        Files.write(modified, LogicLibraryCodec.encode(contents.copy(modules = mapOf("derived" to changed))))
        val rejected = assertFailsWith<LogicInputError> {
            clientSession(listOf(LogicLibraryInput(modified, ArtifactIdentity.file(modified).hex))).use {
                it.check(listOf(client), roots)
            }
        }
        assertContains(rejected.message.orEmpty(), "invalid derived member")
    }

    @Test fun rolesSelectOwnersBeforeFormingBoundMethods() {
        val text = declarations + "\n" + """
            public interface Both: Source<Nat> as first, Child<Nat> as second {}
            public fun bound(b: Both): (x: Nat) -> Nat = b.second.twice
            public fun choose(b: Both): Nat = b.first.doubled
            public theorem law(b: Both): b.second.doubled == b.second.item by proof { @exact(b.second.again) }
        """.trimIndent()
        val file = source("derived/Roles.lymx", text)
        compileClient(file).selectExport("derived.law").owner.replay(LName("derived.law"))
        file.writeText(text.replace("b.first.doubled", "b.doubled"))
        assertContains(assertFailsWith<LogicDiagnostic> { compileClient(file) }.message.orEmpty(), "ambiguous")
    }

    @Test fun derivedCallsKeepExplicitTypeArgumentsAndOrderedInputs() {
        val file = source("ordered/Use.lym", """
            package ordered
            public interface Box<A: Type> {
                val value: A
                fun choose<B: Type>(a: A, b: B): B = b
            }
            public interface Child: Box<Nat> {}
            private fun obtain(x: Nat): Nat #nothrow { return x }
            public fun run(c: Child, n: Nat): Nat #nothrow {
                return c.choose<Nat>(obtain(n), obtain(c.value))
            }
        """)
        assertNotNull(compileClient(file).effectExecutionEntry("ordered.run"))
    }

    @Test fun anInstanceMethodConstructsOnlyTheSelectedReceiverAndDoesNotNeedAField() {
        val file = source("factory/Source.lymx", """
            package factory
            public interface Out { val n: Nat }
            public fun obtain(context outValue: Out): Nat #transparent = outValue.n
            public interface Source {
                val n: Nat
                instance fun result(): Out = Out.mk(this.n)
            }
            public fun use(context s: Source): Nat #transparent = obtain()
            public theorem law(context s: Source): use(s) == s.result().n by proof { @exact(refl) }
            public fun run(): Nat = use(Source.mk(4))
        """)
        val checked = compileClient(file)
        checked.selectExport("factory.law").owner.replay(LName("factory.law"))
        checked.program("factory.run").prepare()
    }

    @Test fun aDerivedLawMustBeProvedAndAnObjectCannotReplaceADefinition() {
        val file = source("derived/Source.lymx", declarations.replace("@exact(applied(item))", "@exact(refl)"))
        assertFailsWith<LogicDiagnostic> { compileClient(file) }
        file.writeText("""
            package derived
            public interface Point { val x: Nat; val y: Nat = x }
            public object P: Point { val x: Nat = 1; val y: Nat = 2 }
        """.trimIndent())
        assertContains(assertFailsWith<LogicDiagnostic> { compileClient(file) }.message.orEmpty(), "is not in")
    }
}
