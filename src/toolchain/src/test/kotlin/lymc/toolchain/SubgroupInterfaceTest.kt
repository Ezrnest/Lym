package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import lymc.testing.testResource
import org.junit.jupiter.api.io.TempDir

class SubgroupInterfaceTest {
    @TempDir lateinit var root: Path

    @Test fun closureFollowsTheChosenGroupAndMembershipAcrossPublications() {
        val producer = root.resolve("producer")
        fun publish(group: String, name: String, dependencies: List<LogicLibraryInput>): LogicLibraryInput {
            val file = producer.resolve("$name.lymx")
            file.parent.createDirectories()
            Files.copy(testResource("fixtures/proofs/$group/$name.lymx"), file)
            val module = name.substringBefore('/')
            val archive = root.resolve("$module.lymlib")
            val result = CompilationSession(dependencies).use {
                try {
                    it.publishInterface(listOf(file), listOf(producer), archive, module)
                } catch (failure: LogicDiagnostic) {
                    throw AssertionError("$name at ${failure.span.start.line}: ${failure.message}", failure)
                }
            }
            Files.delete(file)
            return LogicLibraryInput(archive, result.sha256)
        }
        val algebra = publish("polynomial", "algebra/Ring", emptyList())
        val subgroup = publish("structures", "subgroup/Subgroup", listOf(algebra))
        val hom = publish("structures", "hom/Hom", listOf(algebra, subgroup))

        val clientRoot = root.resolve("consumer")
        val file = clientRoot.resolve("client").createDirectories().resolve("Subgroup.lymx")
        val source = testResource("fixtures/proofs/structures/client/Subgroup.lymx").readText()
        CompilationSession(listOf(algebra, subgroup, hom)).use { compiler ->
            fun check(text: String): CheckedCompilation {
                file.writeText(text)
                return compiler.check(listOf(file), listOf(clientRoot))
            }
            val module = check(source).modules.single()
            for (name in listOf("cancelInside", "inclusionAdd", "imageZero", "imageAdd")) {
                val theorem = LName("client.$name")
                module.replay(theorem)
                assertEquals(emptySet(), module.axiomsOf(theorem))
            }
            fun reject(declaration: String, vararg reasons: String) {
                val failure = assertFailsWith<LogicDiagnostic> { check(source + "\n" + declaration) }
                for (reason in reasons) assertContains(failure.message.orEmpty(), reason)
                assertEquals(source.lines().size + declaration.lines().size, failure.span.start.line)
            }
            val header = "public fun wrong<A: Type u, H: A -> Prop, K: A -> Prop>(" +
                "g: AddGroup<A>, k: AddGroup<A>, c: Subgroup<A, g, H>, x: Subtype<A, K>): Subtype<A, K> =\n"
            reject(header + "withContext(g, c, instance subgroupGroup) { cancel(x) }",
                "missing lexical context", "subgroup.subgroupGroup", "subgroup.Subgroup")
            reject(header + "withContext(c, instance subgroupGroup) { cancel(x) }",
                "missing lexical context", "algebra.AddGroup")
            val sameMembers = header.replace("Subtype<A, K>", "Subtype<A, H>")
            reject(sameMembers + "withContext(k, c, instance subgroupGroup) { cancel(x) }",
                "missing lexical context", "subgroup.Subgroup")
            for (entries in listOf("first = g, second = k", "second = k, first = g")) {
                val call = "withContext($entries, c, instance subgroupGroup) { cancel(x) }"
                reject(sameMembers + call, "ambiguous lexical context", "first", "second", "subgroup.subgroupGroup")
                val outer = sameMembers.replace("x: Subtype", "context outer: AddGroup<Subtype<A, H>>, x: Subtype")
                reject(outer + call, "ambiguous lexical context", "first", "second")
            }
            reject(header + "withContext(typeCoercion carrier) { val m: c = x return x }", "type mismatch")
            reject(header + "subAdd(g, c, x, x)", "type mismatch")
            reject(sameMembers + "subNeg(k, c, x)", "type mismatch")
            reject(header + "Subtype<A, K>(g.parent.identity, c.zero)", "type mismatch")
            fun rejectWithout(conversion: String, at: String, reason: String) {
                val failure = assertFailsWith<LogicDiagnostic> { check(source.replace(conversion, "")) }
                assertContains(failure.message.orEmpty(), reason)
                assertEquals(source.lines().indexOfFirst { at in it } + 1, failure.span.start.line)
            }
            rejectWithout("typeCoercion carrier, ", "val member: c", "local annotation must be a type")
            rejectWithout("functionCoercion asFunction, ", "f(member)", "needs a function value")
            rejectWithout(", coercion forget", "f(member)", "type mismatch")
            check(source)
        }
    }
}
