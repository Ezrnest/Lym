package lymc.cli.check

import java.nio.file.Files
import java.nio.file.Path
import lymc.elab.LogicDiagnostic
import lymc.sir.SirValue
import lymc.toolchain.CompilationSession
import lymc.toolchain.functionName
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class ReceiverMembersTest {
    @TempDir lateinit var root: Path

    private fun write(path: String, source: String): Path {
        val file = root.resolve(path)
        Files.createDirectories(file.parent)
        Files.writeString(file, source.trimIndent())
        return file
    }

    private fun library() = write("provider/Lib.lymx", """
        package provider
        import lym.core.*
        universe u
        public inductive class Box<A: Type u>(value: A): Type u
        public fun make(): Box<Bool> #transparent = Box<Bool>(true)
        public fun pick<A: Type u>(this: Box<A>, flag: Bool): A #transparent = this.value
        public fun pick<A: Type u>(this: Box<A>, number: Nat): Bool #transparent = false
        public fun pick<A: Type u>(this: Box<A>): A #transparent = this.value
        public fun pick(this: Size, flag: Bool): Bool #transparent = false
        public fun ambiguous<A: Type u>(this: Box<A>, number: Nat): Bool = false
        public fun ambiguous<A: Type u>(this: Box<A>, number: Size): Bool = true
        public val value<A: Type u>(this: Box<A>): Bool #transparent = false
        public val view<A: Type u>(this: Box<A>): A #transparent = this.value
        internal fun hidden<A: Type u>(this: Box<A>): A = this.value
    """)

    private fun CompilationSession.check(path: Path) = check(listOf(path), listOf(root))

    @Test fun reexportedAliasesUseTheCheckedOverloadAndItsActualReceiver() = CompilationSession().use { session ->
        val provider = library()
        write("facade/Exports.lymx", """
            package facade
            public import provider.Box.pick as choose
            public import provider.make
        """)
        val client = write("client/Use.lymx", """
            package client
            import lym.core.*
            import provider.Box
            import facade as lib
            public fun byBool(): Bool #ensures { result == true } = lib.make().choose<Bool>(true)
            public fun byNat(): Bool #ensures { result == false } = lib.make().choose(Nat.Zero)
            public fun noArg(): Bool #ensures { result == true } = lib.make().choose()
            public theorem replayable(): lib.make().choose(true) == true by proof { @exact(refl) }
        """)
        val checked = session.check(client)
        val byBool = assertIs<SirValue.Call>(checked.program("byBool").sir.returned)
        val byNat = assertIs<SirValue.Call>(checked.program("byNat").sir.returned)
        assertTrue(byBool.name != byNat.name)
        assertEquals(2, byBool.arguments.size)
        val receiver = assertIs<SirValue.Call>(byBool.arguments[0])
        assertEquals(provider.functionName("provider.make"), receiver.name)
        assertEquals(1, assertIs<SirValue.Call>(checked.program("noArg").sir.returned).arguments.size)

        Files.writeString(client, Files.readString(client).replace("choose<Bool>", "pick<Bool>"))
        assertContains(assertFailsWith<LogicDiagnostic> { session.check(client) }.message.orEmpty(),
            "no applicable declaration for 'pick'")
    }

    @Test fun fieldsPrecedePropertiesAndReceiverScopeRespectsImports() = CompilationSession().use { session ->
        library()
        val client = write("client/Use.lymx", """
            package client
            import lym.core.*
            import provider.*
            public fun field(): Bool #ensures { result == true } = make().value
            public fun property(): Bool #ensures { result == true } = make().view
            public fun qualified(): Bool #ensures { result == true } = Box.pick(make(), true)
            public fun byReceiver(): Bool #ensures { result == true } = make().pick(true)
        """)
        val checked = session.check(client)
        assertIs<SirValue.Projection>(checked.program("field").sir.returned)
        assertIs<SirValue.Call>(checked.program("property").sir.returned)
        val qualified = assertIs<SirValue.Call>(checked.program("qualified").sir.returned)
        assertTrue(qualified.name.value.startsWith("provider.Box.pick"))
        assertEquals(qualified.name, assertIs<SirValue.Call>(checked.program("byReceiver").sir.returned).name)

        Files.writeString(client, """
            package client
            import lym.core.*
            import provider.make
            public fun field(): Bool = make().pick(true)
        """.trimIndent())
        assertContains(assertFailsWith<LogicDiagnostic> { session.check(client) }.message.orEmpty(),
            "no applicable declaration for 'pick'")

        Files.writeString(client, Files.readString(client).replace("import provider.make", "import provider.*")
            .replace("pick(true)", "hidden()"))
        assertContains(assertFailsWith<LogicDiagnostic> { session.check(client) }.message.orEmpty(),
            "no applicable declaration for 'hidden'")

        Files.writeString(client, Files.readString(client).replace("hidden()", "ambiguous(0)"))
        assertContains(assertFailsWith<LogicDiagnostic> { session.check(client) }.message.orEmpty(),
            "ambiguous call to 'ambiguous'")
    }
}
