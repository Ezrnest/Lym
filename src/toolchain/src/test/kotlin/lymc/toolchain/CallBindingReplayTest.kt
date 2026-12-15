package lymc.toolchain

import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.elab.LogicDiagnostic

internal class CallBindingReplayTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val ops = """
        package ops
        public operator("+", infixl) fun left(x: Nat, y: Nat): Nat #transparent = x
        public operator("+", prefix) fun single(x: Nat): Nat #transparent = x
        public inductive class Box(op: Nat -> Nat): Type
        public val callback(this: Box): Nat -> Nat = this.op
        public fun apply(f: Nat -> Nat, x: Nat): Nat #transparent = f(x)
    """.trimIndent()

    @Test fun anEmptyExtensionLookupAffectsAFunctionPropertyButNotADeclaredField() {
        val declarations = source("ops/Apply.lymx", ops)
        val client = source("client/Use.lymx", """
            package client
            import ops.*
            public theorem binary(x: Nat, y: Nat): x + y == x by proof { @exact(refl) }
            public theorem prefixLaw(x: Nat): +x == x by proof { @exact(refl) }
            public theorem member(b: Box, n: Nat): b.op(n) == apply(b.op, n) by proof { @exact(refl) }
            public theorem property(b: Box, n: Nat): b.callback(n) == apply(b.callback, n) by proof { @exact(refl) }
        """)
        val files = listOf(declarations, client)
        val events = mutableListOf<DeclarationWork>()
        fun check(text: String) {
            declarations.writeText(text)
            events.clear()
            clientSession().use { it.checkForReport(files, roots, null, events) }
        }
        fun rechecked() = events.filter { it.module == "client" && !it.replayed }.map { it.name!!.value }
        check(ops)
        assertEquals(4, rechecked().size)
        val extra = ops + "\npublic fun callback(this: Box, n: Nat, other: Bool): Nat #transparent = n"
        check(extra)
        assertEquals(emptyList(), rechecked())
        val binary = extra + "\n" + """public operator("+", infixl) fun take(x: Bool, y: Bool): Bool #transparent = y"""
        check(binary)
        assertEquals(listOf("client.binary"), rechecked())
        val prefix = binary + "\n" + """public operator("+", prefix) fun positive(x: Bool): Bool #transparent = x"""
        check(prefix)
        assertEquals(listOf("client.prefixLaw"), rechecked())
        val field = prefix + "\npublic fun op(this: Box, n: Nat): Nat #transparent = n"
        check(field)
        assertEquals(emptyList(), rechecked())
        CompilationSession().use { it.check(files, roots) }
        val changed = assertFailsWith<LogicDiagnostic> {
            check(field + "\npublic fun callback(this: Box, n: Nat): Nat #transparent = n")
        }
        assertEquals(listOf("client.property"), rechecked())
        val clean = assertFailsWith<LogicDiagnostic> { CompilationSession().use { it.check(files, roots) } }
        assertEquals(clean.message, changed.message)
        assertEquals(clean.span, changed.span)
        assertEquals(6, changed.span.start.line)
    }

    @Test fun replacingTheReflectionCertificateChangesTheMeaningOfTheSameComparison() {
        val provider = source("order/Test.lymx", "")
        val client = source("client/Order.lymx", """
            package client
            import order.*
            import lym.core.*
            import lym.math.nat.order.natLe
            public theorem strict(x: Nat, y: Nat, witness: x < y): natLe(Nat.Succ(x), y)
                by proof { @exact(witness) }
        """)
        val files = listOf(provider, client)
        val events = mutableListOf<DeclarationWork>()
        fun check(first: String, extra: String = "") {
            provider.writeText("""
                package order
                import lym.core.*
                import lym.logic.*
                import lym.math.nat.order.natLe
                import lym.math.nat.order.natLeBool
                import lym.math.nat.order.natLeBoolIff
                public operator("<", infix) fun before(x: Nat, y: Nat): Bool
                    #ensures { Iff<result == true, natLe($first, y)> } by proof {
                        @exact(natLeBoolIff($first, y))
                    } = natLeBool($first, y)
                $extra
            """.trimIndent())
            events.clear()
            clientSession().use { it.checkForReport(files, roots, null, events) }
        }
        check("Nat.Succ(x)")
        check("Nat.Succ(x)", "public fun spare(): Nat = 1")
        assertEquals(true, events.single { it.module == "client" }.replayed)
        val changed = assertFailsWith<LogicDiagnostic> { check("x") }
        assertEquals(false, events.single { it.module == "client" }.replayed)
        val clean = assertFailsWith<LogicDiagnostic> { CompilationSession().use { it.check(files, roots) } }
        assertEquals(clean.message, changed.message)
        assertEquals(clean.span, changed.span)
    }

    @Test fun editingThePrecedenceReparsesAnOtherwiseIdenticalTheorem() {
        val file = source("ops/Grouping.lymx", "")
        fun text(level: Int) = """
            package ops
            import lym.core.*
            public operator("+", infixl) fun left(x: Nat, y: Nat): Nat #transparent = x
            public operator("⋆", infixl, $level) fun next(x: Nat, y: Nat): Nat #transparent = Nat.Succ(x)
            public theorem grouping(a: Nat, b: Nat, c: Nat): a + b ⋆ c == a by proof { @exact(refl) }
        """.trimIndent()
        file.writeText(text(70))
        compileClient(file)
        file.writeText(text(60))
        val changed = assertFailsWith<LogicDiagnostic> { compileClient(file) }
        val clean = assertFailsWith<LogicDiagnostic> { CompilationSession().use { it.check(listOf(file), roots) } }
        assertEquals(clean.message, changed.message)
        assertEquals(clean.span, changed.span)
        assertEquals(5, changed.span.start.line)
    }

    @Test fun changingAFieldOperatorReparsesTheUnchangedTheorem() {
        val file = source("ops/Field.lymx", "")
        val text = """
            package ops
            public interface Op<A: Type> { operator("⋆", infixr, 70) fun apply(x: A, y: A): A }
            public theorem grouping<A: Type>(context op: Op<A>, a: A, b: A, c: A):
                a ⋆ b ⋆ c == op.apply(a, op.apply(b, c)) by proof { @exact(refl) }
        """.trimIndent()
        file.writeText(text)
        compileClient(file)
        file.writeText(text.replace("infixr", "infixl"))
        val changed = assertFailsWith<LogicDiagnostic> { compileClient(file) }
        val clean = assertFailsWith<LogicDiagnostic> { CompilationSession().use { it.check(listOf(file), roots) } }
        assertEquals(clean.message, changed.message)
        assertEquals(clean.span, changed.span)
    }
}
