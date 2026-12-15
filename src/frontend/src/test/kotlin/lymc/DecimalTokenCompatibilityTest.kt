package lymc

import java.math.BigInteger
import lymc.frontend.DiagnosticBag
import lymc.frontend.Lexer
import lymc.frontend.Parser
import lymc.frontend.SourceFile
import lymc.frontend.SourceLocation
import lymc.frontend.TokenKind
import lymc.frontend.ast.Expr
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.LevelAst
import lymc.frontend.ast.TypeAst
import lymc.frontend.ast.render
import lymc.frontend.decimalMagnitude
import lymc.frontend.readInteger
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DecimalTokenCompatibilityTest {
    @Test fun valueAndIndexShareTheDecimalRulesAndPreserveIndexSpelling() {
        val padded = "０".repeat(4097)
        for (digits in listOf(padded, padded + "٤", "٩" + "0".repeat(4096) + "６", "１２٣45".repeat(2049))) {
            val source = SourceFile("indexed.lym", "fun f(): Box<$digits> = $digits")
            val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
            assertTrue(diagnostics.isEmpty(), diagnostics.joinToString())
            val function = assertIs<FunDecl>(program.declarations.single())
            val index = assertIs<TypeAst.Literal>(assertIs<TypeAst.App>(function.returnType).args.single())
            val expected = BigInteger(digits)
            assertEquals(expected, assertIs<Expr.IntLiteral>(function.body).value)
            assertEquals(expected, index.value)
            assertEquals(digits, index.render())
        }
    }

    @Test fun impossibleMagnitudeReportsHostCapacityBeforeAllocating() {
        // A virtual digit sequence avoids allocating more than the JVM can represent.
        val oversized = object : CharSequence {
            override val length = Int.MAX_VALUE
            override fun get(index: Int) = '9'
            override fun subSequence(startIndex: Int, endIndex: Int): CharSequence = error("converted oversized input")
        }
        val token = Lexer(SourceFile("capacity.lym", "9")).lex().first()
        val diagnostics = DiagnosticBag()
        assertNull(token.readInteger(diagnostics) { decimalMagnitude(oversized) })
        val error = diagnostics.all().single()
        assertEquals("source.integer.capacity", error.code)
        assertEquals(token.span, error.span)
    }

    @Test fun firstBlockCommentTerminatorResumesTokenization() {
        val source = SourceFile("comment.lym", "/* outer /* marker */42")
        val (number, eof) = Lexer(source).lex()
        assertEquals(TokenKind.INT, number.kind)
        assertEquals("42", number.text)
        assertEquals(source.text.indexOf("42"), number.span.start.offset)
        assertEquals(TokenKind.EOF, eof.kind)
    }

    @Test fun lexerPreservesRawBmpTextAndUtf16Boundary() {
        val source = SourceFile("token-boundary.lym", "// 😀\n  -００١٢3x9  1𝟟3")
        val tokens = Lexer(source).lex()
        assertEquals(listOf(TokenKind.SYMBOL, TokenKind.INT, TokenKind.IDENT, TokenKind.INT,
            TokenKind.SYMBOL, TokenKind.INT, TokenKind.EOF), tokens.map { it.kind })

        val (sign, number, following) = tokens
        assertEquals("-", sign.text)
        assertEquals("００١٢3", number.text)
        assertEquals(SourceLocation(9, 2, 4, source.path), number.span.start)
        assertEquals(SourceLocation(14, 2, 9, source.path), number.span.end)
        assertEquals(number.span.end, following.span.start)
        assertEquals("x9", following.text)
        assertEquals("x9  1𝟟3", source.text.substring(number.span.end.offset))

        val (first, supplementary, last) = tokens.drop(3)
        assertEquals("1", first.text)
        assertEquals("3", last.text)
        assertEquals("𝟟", supplementary.text)
        assertEquals(2, supplementary.span.end.offset - supplementary.span.start.offset)
        assertEquals(2, supplementary.span.end.column - supplementary.span.start.column)
        assertEquals(first.span.end, supplementary.span.start)
        assertEquals(supplementary.span.end, last.span.start)
    }

    @Test fun termMagnitudesAndBoundedUniverseLevelsHaveDifferentConsumers() {
        val huge = "１２５０００００００００００００００００００"
        val source = SourceFile("token-value.lym", """
            fun main(): Int = $huge
            fun minus(): Int = -0012
            fun universeValue(): Type ０１ = Bool
        """.trimIndent())
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val (main, minus, universe) = program.declarations.filterIsInstance<FunDecl>()
        assertEquals(BigInteger("1250000000000000000000"), assertIs<Expr.IntLiteral>(main.body).value)
        val negation = assertIs<Expr.Unary>(minus.body)
        assertEquals("-", negation.op)
        assertEquals(BigInteger.valueOf(12), assertIs<Expr.IntLiteral>(negation.expr).value)
        assertEquals(1, assertIs<LevelAst.Fixed>(assertIs<TypeAst.Sort>(universe.returnType).level).value)

        val largest = source.copy(text = "fun universeValue(): Type 2147483646 = Bool")
        val (atLimit, limitErrors) = Parser(Lexer(largest).lex()).parseProgram()
        assertTrue(limitErrors.isEmpty(), limitErrors.joinToString("\n"))
        val returnType = assertIs<FunDecl>(atLimit.declarations.single()).returnType
        assertEquals(2147483646, assertIs<LevelAst.Fixed>(assertIs<TypeAst.Sort>(returnType).level).value)
        for (spelling in listOf("2147483647", "2147483648", "214748364８")) {
            val invalid = source.copy(text = "fun universeValue(): Type $spelling = Bool")
            val (_, errors) = Parser(Lexer(invalid).lex()).parseProgram()
            assertTrue(errors.any { "universe level" in it.message }, "$spelling\n${errors.joinToString("\n")}")
        }
        val successor = source.copy(text = "universe u\nfun universeValue(): Type (u + １) = Bool")
        val (_, successorErrors) = Parser(Lexer(successor).lex()).parseProgram()
        assertTrue(successorErrors.any { "universe successor must be '+ 1'" in it.message }, successorErrors.joinToString("\n"))
        val suffix = source.copy(text = "fun main(): Int = 12x")
        val (_, errors) = Parser(Lexer(suffix).lex()).parseProgram()
        assertTrue(errors.any { it.span?.start?.offset == suffix.text.indexOf('x') }, errors.joinToString("\n"))
        val supplementary = source.copy(text = "fun main(): Int = 𝟟")
        val (_, digitErrors) = Parser(Lexer(supplementary).lex()).parseProgram()
        assertTrue(digitErrors.any { it.span?.start?.offset == supplementary.text.indexOf("𝟟") },
            digitErrors.joinToString("\n"))
    }
}
