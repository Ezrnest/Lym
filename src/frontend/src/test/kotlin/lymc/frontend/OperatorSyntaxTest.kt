package lymc.frontend

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import lymc.frontend.ast.Expr
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.ProofDecl
import lymc.frontend.ast.ProofStmt
import lymc.frontend.ast.TypeAliasDecl
import lymc.frontend.ast.TypeAst
import lymc.frontend.ast.render

class OperatorSyntaxTest {
    private fun custom(token: String, fixity: SourceOperatorFixity = SourceOperatorFixity.INFIXL, precedence: Int = 75) =
        assertNotNull(SourceOperators.customOperator(token, fixity, precedence))

    private val syntax = listOf(
        custom("**", SourceOperatorFixity.INFIXR, 85), custom("***", precedence = 60), custom("++"),
        custom("⊗⊗"), custom("⊗"), custom("𝄞⋆"), custom("𝄞"), custom("|>"), custom("@@"), custom("@"),
        custom("~~", SourceOperatorFixity.PREFIX, 80),
        custom("!", SourceOperatorFixity.POSTFIX, 90), custom("‼", SourceOperatorFixity.POSTFIX, 60),
        custom("sqrt", SourceOperatorFixity.PREFIX, 90), custom("gcd", precedence = 60),
    )

    private fun parse(text: String, operators: List<SourceOperatorMetadata> = syntax) =
        Parser(Lexer(SourceFile("Symbols.lymx", text)).lex(), importedOperators = operators).parseProgram()

    private fun Expr.grouping(): String = when (this) {
        is Expr.Unary -> if (postfix) "(${expr.grouping()}$op)" else "($op${expr.grouping()})"
        is Expr.Binary -> "(${left.grouping()}$op${right.grouping()})"
        else -> render()
    }

    private fun TypeAst.grouping(): String = when (this) {
        is TypeAst.Operator -> if (postfix) "(${right.grouping()}$op)" else "(${left?.grouping().orEmpty()}$op${right.grouping()})"
        else -> render()
    }

    @Test fun typesAndTermsUseTheLongestMatchAtTheCurrentPositionBeforeCheckingPrecedence() {
        for ((text, expected) in listOf(
            "-x ^ y ^ z" to "(-(x^(y^z)))",
            "x^-y" to "(x^(-y))",
            "x**-y" to "(x**(-y))",
            "x + y***z" to "((x+y)***z)",
            "++x++y" to "((+(+x))++y)",
            "x⊗⊗y⊗z" to "((x⊗⊗y)⊗z)",
            "x𝄞⋆y𝄞z" to "((x𝄞⋆y)𝄞z)",
            "~~x|>y" to "((~~x)|>y)",
            "x@@y @ z" to "((x@@y)@z)",
            "x @ y" to "(x@y)",
            "x + y gcd z!" to "((x+y)gcd(z!))",
            "x + y‼" to "((x+y)‼)",
            "x! ^ y!" to "((x!)^(y!))",
            "x!!" to "((x!)!)",
            "x != y" to "(x!=y)",
            "!x!" to "(!(x!))",
            "sqrt x + y" to "((sqrtx)+y)",
            "sqrt (x + y)" to "(sqrt(x+y))",
            "sqrt - x" to "(sqrt-x)",
            "sqrt gcd x" to "(sqrtgcdx)",
            "x² gcd f'" to "(x²gcdf')",
        )) {
            val (program, diagnostics) = parse("fun evaluate(): Nat = $text\ntype Formula = $text")
            assertTrue(diagnostics.isEmpty(), "$text\n$diagnostics")
            assertEquals(expected, assertIs<FunDecl>(program.declarations.first()).body?.grouping(), text)
            assertEquals(expected, assertIs<TypeAliasDecl>(program.declarations.last()).body.grouping(), text)
        }
    }

    @Test fun explicitCallsFunctionValuesAndStatementBoundariesStayIntact() {
        val (program, diagnostics) = parse("""
            fun value(): Nat = sqrt
            fun call(): Nat = sqrt(x)
            fun bare(): Nat = id<Nat> gcd x
            fun variable(): Nat = sqrt x
            fun selection(): Nat = x!.size
            fun parentheses(): Nat = (a + b)!
        """.trimIndent())
        assertTrue(diagnostics.isEmpty(), diagnostics.toString())
        val bodies = program.declarations.map { (it as FunDecl).body }
        assertIs<Expr.Name>(bodies[0])
        assertIs<Expr.Call>(bodies[1])
        assertIs<Expr.TypeApply>(assertIs<Expr.Binary>(bodies[2]).left)
        assertEquals("sqrt x", bodies[3]?.render())
        assertEquals("x!.size", bodies[4]?.render())
        assertEquals("(a + b)!", bodies[5]?.render())
        for (text in listOf("x !", "x\n!", "x gcd\ny", "x\ngcd y", "sqrt\nx", "f x y")) {
            assertTrue(parse("fun bad(): Nat = $text").second.isNotEmpty(), text)
        }
    }

    @Test fun atSignsKeepAnnotationsAndProofActionsAndCannotCrossLines() {
        val (program, diagnostics) = parse("""
            fun choose(): Nat = x @ y
            @decisionFor(relation)
            fun decide(): Nat = y
            type Formula = x @ y
            @tactic
            fun custom(): Nat = x
            theorem law: True by proof { @rewrite(x @ y) @exact(refl) }
        """.trimIndent())
        assertTrue(diagnostics.isEmpty(), diagnostics.toString())
        assertNotNull(assertIs<FunDecl>(program.declarations[1]).decisionFor)
        assertNotNull(assertIs<FunDecl>(program.declarations[3]).tacticAnnotation)
        val actions = assertIs<ProofDecl>(program.declarations.last()).proof.statements
        assertEquals(2, actions.size)
        assertEquals("(x@y)", assertIs<ProofStmt.Action>(actions.first()).call.args.single().grouping())
        for (text in listOf("x@y", "x @y", "x@ y", "x\n @ y", "x @ \ny", "x/* gap */@ y", "x @/* gap */y")) {
            assertTrue(parse("fun bad(): Nat = ($text)").second.isNotEmpty(), text)
        }
    }

    @Test fun symbolsHaveUnicodeSpansAndRespectCommentsWhitespaceAndGenericDelimiters() {
        val symbol = Lexer(SourceFile("Symbol.lymx", "𝄞")).lex().first()
        assertEquals("𝄞", symbol.text)
        assertEquals(2, symbol.span.end.offset)
        for (text in listOf("x * * y", "x* /*gap*/ *y", "x⊗/*gap*/⊗y", "x*\n*y")) {
            assertTrue(parse("fun bad(): Nat = $text").second.isNotEmpty(), text)
        }
        assertTrue(parse("fun bad(): Nat = x**y", emptyList()).second.isNotEmpty())
        val (program, diagnostics) = parse("""
            fun nested(): Nat = value<Pair<Tag<x|>y>, Tag<x@@y>>>(x)
            fun string(): String = "operator(\"**\", infixl, 10)"
            fun use(): Nat = x**-y
            operator("**", infixr, 85) fun star(x: Nat, y: Nat): Nat = x
            operator("|>", infixl, 75) fun pipe(x: Nat, y: Nat): Nat = x
            operator("@@", infixl, 75) fun other(x: Nat, y: Nat): Nat = x
        """.trimIndent(), emptyList())
        assertTrue(diagnostics.isEmpty(), diagnostics.toString())
        assertEquals("(x**(-y))", assertIs<FunDecl>(program.declarations[2]).body?.grouping())
    }
}
