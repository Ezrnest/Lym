package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue
import lymc.elab.LogicDiagnostic
import lymc.sir.SirValue
import org.junit.jupiter.api.io.TempDir

class OrdinaryFunctionIdentityTest {
    @TempDir lateinit var root: Path

    private fun target(checked: CheckedCompilation, entry: String) =
        assertIs<SirValue.Call>(checked.program(entry).sir.returned).name

    @Test fun wildcardImportsResolveSignaturesInTheDeclaringFile() {
        for (pkg in listOf("a", "b")) {
            root.resolve(pkg).createDirectories().resolve("T.lymx")
                .writeText("package $pkg\npublic inductive class T(value: Nat): Type")
        }
        val api = root.resolve("api").createDirectories()
        val first = api.resolve("First.lymx")
        val second = api.resolve("Second.lymx")
        first.writeText("package api\nimport a.*\npublic fun pick(value: T): Bool #total = true")
        second.writeText("package api\nimport b.*\npublic fun pick(value: T): Bool #total = false")
        val client = root.resolve("app").createDirectories().resolve("Client.lymx")
        client.writeText("""
            package app
            import a.T as First
            import b.T as Second
            import api.pick
            public fun left(x: First): Bool #total = pick(x)
            public fun right(x: Second): Bool #total = pick(x)
        """.trimIndent())
        CompilationSession().use { session ->
            fun check() = session.check(listOf(client, first), listOf(root))
            val both = check()
            val left = target(both, "app.left")
            val right = target(both, "app.right")
            assertNotEquals(left, right)

            second.writeText("package api\nimport b.T as Alias\npublic fun pick(x: Alias): Bool #total = false")
            val aliased = check()
            assertEquals(left, target(aliased, "app.left"))
            assertEquals(right, target(aliased, "app.right"))

            second.writeText("package api\nimport a.T as Alias\npublic fun pick(x: Alias): Bool #total = false")
            val duplicate = assertFailsWith<LogicDiagnostic> { check() }
            assertContains(duplicate.message.orEmpty(), "duplicate callable signature for 'pick'")
        }
    }

    @Test fun addingAndRemovingAnOverloadKeepsTheOriginalTargetAcrossPublication() {
        val pkg = root.resolve("api").createDirectories()
        val numbers = pkg.resolve("Numbers.lymx")
        numbers.writeText("package api\npublic fun pick(value: Nat): Nat #total #ensures { result == value } = value")
        val flags = pkg.resolve("Flags.lymx")
        val client = root.resolve("app").createDirectories().resolve("Client.lymx")
        val source = """
            package app
            import api.pick as choose
            public fun number(n: Nat): Nat #total = choose(value = n)
        """.trimIndent()
        val bothCalls = "$source\npublic fun flag(b: Bool): Bool #total = choose(b)"
        client.writeText(source)
        val library = root.resolve("api.lymlib")
        val flagSource = "package api\npublic fun pick(value: Bool): Bool #total #ensures { result == value } = value"
        val boolean = flags.functionName("api.pick", flagSource)
        val snapshot = root.resolve("api.snapshot")
        val natural = numbers.functionName("api.pick")
        assertTrue(natural.value.matches(Regex("""api\.pick\${'$'}overload[0-9a-f]{64}""")))
        val (published, local) = CompilationSession().use { session ->
            fun check() = session.check(listOf(client, numbers), listOf(root))
            val initial = check()
            assertEquals(natural, initial.declarationName("api.pick"))
            assertEquals(natural, target(initial, "app.number"))
            flags.writeText("package api\npublic fun pick(other: Nat): Nat #total = other")
            val duplicate = assertFailsWith<LogicDiagnostic> { check() }
            assertContains(duplicate.message.orEmpty(), "duplicate callable signature for 'pick'")
            flags.writeText(flagSource)
            assertNotEquals(natural, boolean)
            client.writeText(bothCalls)
            val both = check()
            assertEquals(natural, target(both, "app.number"))
            assertEquals(boolean, target(both, "app.flag"))
            val ambiguous = assertFailsWith<LogicInputError> { both.declarationName("api.pick") }
            for (name in listOf(natural, boolean)) {
                assertContains(ambiguous.message.orEmpty(), name.value)
                assertEquals(name, both.declarationName(name.value))
                assertEquals(name, session.lookupSource(client, listOf(root), name.value, null).sourceLookup?.name)
            }
            val api = session.publishInterface(listOf(numbers), listOf(root), library)
            val digest = session.writeLocalBuildSnapshot(listOf(numbers), listOf(root), snapshot)
            Files.delete(flags)
            assertFailsWith<LogicDiagnostic> { check() }
            client.writeText(source)
            assertEquals(natural, check().declarationName("api.pick"))
            LogicLibraryInput(library, api.sha256) to LogicLibraryInput.localSnapshot(snapshot, digest)
        }
        Files.delete(numbers)
        client.writeText(bothCalls)
        for (input in listOf(published, local)) {
            CompilationSession(listOf(input)).use { session ->
                val result = session.check(listOf(client), listOf(root))
                assertEquals(natural, target(result, "app.number"))
                assertEquals(boolean, target(result, "app.flag"))
                val api = session.checkLibraryFor("api.pick")
                for (name in listOf(natural, boolean)) {
                    assertEquals(name, api.declarationName(name.value))
                    if (input === local) api.selectExport(name.value).owner.replay(name)
                }
            }
        }
    }
}
