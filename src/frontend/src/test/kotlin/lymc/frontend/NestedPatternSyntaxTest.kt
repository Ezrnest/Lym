package lymc.frontend

import lymc.frontend.ast.Expr
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.Pattern
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class NestedPatternSyntaxTest {
    @Test fun nestedNullaryConstructorsRequireParenthesesWhileBareNamesRemainBindings() {
        val source = SourceFile("nested-patterns.lym", """
            fun read(value: Any): Nat = when (value) {
                case Outer(Option.none()) => 0
                case Outer(Option.some(number)) => number
                case Other(None) => 1
            }
        """.trimIndent())
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val cases = assertIs<Expr.When>(assertIs<FunDecl>(program.declarations.single()).body).cases
        val nullary = assertIs<Pattern.Constructor>(assertIs<Pattern.Constructor>(cases[0].pattern).args.single())
        assertEquals("Option.none", nullary.name)
        assertTrue(nullary.args.isEmpty())
        assertEquals("None", assertIs<Pattern.Binding>(assertIs<Pattern.Constructor>(cases[2].pattern).args.single()).name)

        val (_, rejected) = Parser(Lexer(source.copy(text = source.text.replace("Option.none()", "Option.none"))).lex()).parseProgram()
        val error = rejected.single { "requires parentheses" in it.message }
        assertEquals("nested-patterns.lym", error.span?.sourcePath)
        assertEquals(2, error.span?.start?.line)
    }
}
