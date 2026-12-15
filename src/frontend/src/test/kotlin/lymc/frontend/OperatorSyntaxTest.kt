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
    )

    private fun parse(text: String, operators: List<SourceOperatorMetadata> = syntax) =
        Parser(Lexer(SourceFile("Symbols.lymx", text)).lex(), importedOperators = operators).parseProgram()

    private fun Expr.grouping(): String = when (this) {
        is Expr.Unary -> "($op${expr.grouping()})"
        is Expr.Binary -> "(${left.grouping()}$op${right.grouping()})"
        else -> render()
    }

    private fun TypeAst.grouping(): String = when (this) {
        is TypeAst.Operator -> "(${left?.grouping().orEmpty()}$op${right.grouping()})"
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
        )) {
            val (program, diagnostics) = parse("fun evaluate(): Nat = $text\ntype Formula = $text")
            assertTrue(diagnostics.isEmpty(), "$text\n$diagnostics")
            assertEquals(expected, assertIs<FunDecl>(program.declarations.first()).body?.grouping(), text)
            assertEquals(expected, assertIs<TypeAliasDecl>(program.declarations.last()).body.grouping(), text)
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
