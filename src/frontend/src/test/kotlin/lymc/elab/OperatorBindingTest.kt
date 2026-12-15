package lymc.elab

import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import kotlin.test.assertEquals
import kotlin.test.assertIs
import lymc.core.LName
import lymc.core.LymKernel
import lymc.frontend.SourceFile
import lymc.frontend.ast.*
import lymc.signature.CallableSignature

class OperatorBindingTest {
    private fun shape(type: TypeAst): String = when (type) {
        is TypeAst.Operator -> type.left?.let { "(${shape(it)} ${type.op} ${shape(type.right)})" }
            ?: "(${type.op}${shape(type.right)})"
        is TypeAst.Equality -> "(${shape(type.left)} == ${shape(type.right)})"
        is TypeAst.Pi -> "(${shape(type.domain)} -> ${shape(type.codomain)})"
        else -> type.render()
    }

    private fun shape(expr: Expr): String = when (expr) {
        is Expr.Binary -> "(${shape(expr.left)} ${expr.op} ${shape(expr.right)})"
        is Expr.Unary -> "(${expr.op}${shape(expr.expr)})"
        else -> expr.render()
    }

    @Test fun operatorsGroupIdenticallyInAnnotationsContractsAndBodies() {
        for ((text, expected) in listOf(
            "!a == b && c" to "((!(a == b)) && c)",
            "(!a) == b" to "((!a) == b)",
            "a == b == c" to "((a == b) == c)",
            "a ↔ b ↔ c" to "((a ↔ b) ↔ c)",
            "a ∧ b && c" to "(a ∧ (b && c))",
            "a || b ∨ c" to "(a || (b ∨ c))",
            "a -> b -> c ↔ d" to "((a -> (b -> c)) ↔ d)",
            "a < b && c > d" to "((a < b) && (c > d))",
            "-a + b ⋆ c ⋆ d" to "((-a) + (b ⋆ (c ⋆ d)))",
        )) {
            val program = parseLogic(SourceFile("Grouping.lym", """
                operator("⋆", infixr, 70) fun star(x: Nat, y: Nat): Nat = x
                fun probe(h: $text): $text #ensures { $text } = $text
            """.trimIndent()))
            val function = assertIs<FunDecl>(program.declarations.last())
            assertEquals(expected, shape(function.params.single().type), text)
            assertEquals(expected, shape(function.returnType), text)
            assertEquals(expected, shape(function.contracts.single().expr), text)
            assertEquals(expected, shape(checkNotNull(function.body)), text)
        }
    }

    @Test fun angleBracketsAreDelimitersForArgumentsAndComparisonsInsideParentheses() {
        val program = parseLogic(SourceFile("Arguments.lym", """
            fun probe(f: (n: Nat) -> T<a ∧ b ∧ c>, g: F<fun(): Nat>): T<(x < y)> =
                select<a ∧ b ∧ c, (x > y)>()
        """.trimIndent()))
        val function = assertIs<FunDecl>(program.declarations.single())
        val result = assertIs<TypeAst.Pi>(function.params.first().type).codomain
        assertEquals("(a ∧ (b ∧ c))", shape(assertIs<TypeAst.App>(result).args.single()))
        assertIs<TypeAst.Callable>(assertIs<TypeAst.App>(function.params.last().type).args.single())
        assertEquals("(x < y)", shape(assertIs<TypeAst.App>(function.returnType).args.single()))
        val call = assertIs<Expr.Call>(function.body)
        assertEquals(listOf("(a ∧ (b ∧ c))", "(x > y)"), assertIs<Expr.TypeApply>(call.callee).args.map { shape(it) })
    }

    @Test fun aCustomOperatorInADependentIndexUsesTheCheckedFunction() {
        checkAliases("""
            public inductive class Tag: Type { case mark: Tag }
            public operator("⋆", infixr, 70) fun select(x: Tag, y: Tag): Tag = y
            public type Selected(F: Tag -> Type, x: Tag, y: Tag) = F(x ⋆ y)
        """)
    }

    @Test fun onlyTheIntendedPowerGroupingTypeChecksInProgramsAndDependentIndices() {
        checkAliases("""
            public inductive class Base: Type { case base: Base }
            public inductive class Index: Type { case index: Index }
            public inductive class Power: Type { case value: Power }
            public operator("^") fun power(x: Base, n: Index): Power = Power.value
            public operator("^", infixr) fun exponent(n: Index, m: Index): Index = m
            public operator("-") fun negate(x: Power): Power = x
            public operator("-") fun inverse(n: Index): Index = n
            public operator("**", infixr, 85) fun star(x: Base, n: Index): Power = power(x, n)
            public operator("@", infixl, 65) fun pair(x: Power, y: Power): Power = y
            public operator("⊗⊗", infixl, 70) fun combine(x: Power, y: Power): Power = x
            public fun evaluate(x: Base, y: Index, z: Index): Power = -x^y^z @ x**-y⊗⊗x^z
            public type Selected(F: Power -> Type, x: Base, y: Index, z: Index) = F(-x^y^z @ x**-y⊗⊗x^z)
        """)
    }

    @Test fun anArbitraryBooleanFunctionCannotClaimTheEqualityOperator() {
        val failure = assertFailsWith<LogicDiagnostic> { checkAliases("""
            package lym.core
            universe u
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A, value, value>
            }
            public inductive class Bool: Type { case true: Bool case false: Bool }
            public operator("==", infix) fun compare(x: Bool, y: Bool): Bool = x
        """) }
        assertContains(failure.message.orEmpty(), "requires a checked #ensures")
    }

    private fun checkAliases(text: String) {
        val source = parseLogic(SourceFile("Index.lymx", text.trimIndent()))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source)
        val signatures = mutableMapOf<LName, CallableSignature>()
        for (declaration in source.declarations) {
            when (val item = elaborator.elaborate(declaration, kernel, signatures::get, { null })) {
                is DeclarationCandidate.Inductive -> kernel.checkInductive(item.inductive)
                is DeclarationCandidate.Program -> {
                    kernel.checkDeclaration(item.definition)
                    signatures[item.sir.name] = item.sir.callSignature
                }
                is DeclarationCandidate.Definition -> kernel.checkDeclaration(item.declaration)
                else -> error("unexpected declaration in operator index test")
            }
        }
    }
}
