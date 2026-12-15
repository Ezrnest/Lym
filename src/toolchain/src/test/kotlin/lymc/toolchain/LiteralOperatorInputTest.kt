package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import lymc.core.LName
import lymc.elab.LogicDiagnostic

internal class LiteralOperatorInputTest : ReplayCacheFixture() {
    @Test fun eitherLiteralInputCanComeFromABoundOperationWithoutConsultingItsOutput() {
        val provider = source("ops/Scale.lymx", """
            package ops
            universe u, v, w
            public interface Action<S: Type u, V: Type v, out R: Type w> {
                fun act(scale: S, x: V): R
            }
            public interface Provided { val op: Action<Nat, Bool, Nat> }
            public instance fun provide(context p: Provided): Action<Nat, Bool, Nat> = p.op
            public operator("%", infixl) fun fixedLeft<V: Type v>(n: Nat, item: V): Nat #transparent = n
            public interface Scales: Action<Nat, Bool, Nat> {}
            public operator("*", infixl) fun apply<S: Type u, V: Type v, R: Type w>(
                context action: Action<S, V, R>, a: S, b: V): R #transparent = action.act(a, b)
        """)
        val sources = listOf(root.resolve("sources"))
        val file = root.resolve("ops.lymlib")
        val input = clientSession().use { LogicLibraryInput(file, it.publishInterface(listOf(provider), sources, file).sha256) }
        Files.delete(provider)
        val declarations = """
            package client
            import ops.*
            public fun fixed(x: Bool): Nat #transparent = 3 % x
            public fun visible(context s: Action<Nat, Bool, Nat>, context ghost g: Action<Int, Bool, Bool>, x: Bool): Nat =
                2 * x
            public fun left(context s: Scales, x: Bool): Nat #transparent = 2 * x
            public fun right(context s: Action<Bool, Nat, Bool>, x: Bool): Bool #transparent = x * 3
            public theorem viaParent(context s: Scales, x: Bool):
                left(x) == s.act(2, x) by proof { @exact(refl) }
            public theorem other(context s: Action<Bool, Nat, Bool>, x: Bool):
                x * 3 == s.act(x, 3) by proof { @exact(refl) }
            public fun supplied(context p: Provided, x: Bool): Nat {
                val two: Nat = 2
                return two * x
            }
            public fun inner(context a: Action<Int, Bool, Bool>, b: Scales, x: Bool): Nat =
                withContext(b) { 2 * x }
            public fun annotated(context a: Action<Int, Bool, Bool>, context b: Action<Nat, Bool, Nat>, x: Bool): Nat {
                val two: Nat = 2
                return two * x
            }
        """.trimIndent()
        val client = source("client/Use.lymx", declarations)
        clientSession(listOf(input)).use { compiler ->
            val checked = compiler.check(listOf(client), sources)
            checked.program("client.left").prepare()
            checked.program("client.right").prepare()
            for (name in listOf("client.viaParent", "client.other")) checked.selectExport(name).owner.replay(LName(name))
            client.writeText(declarations + "\npublic fun untyped(context p: Provided, x: Bool): Nat = 2 * x")
            assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), sources) }
            client.writeText(declarations + """
                |
                |public fun ambiguous(context a: Action<Int, Bool, Bool>, context b: Action<Nat, Bool, Nat>, x: Bool): Nat =
                |    2 * x
            """.trimMargin())
            val problem = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), sources) }
            assertContains(problem.message.orEmpty(), "ambiguous")
        }
    }
}
