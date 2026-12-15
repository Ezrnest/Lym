package lymc.frontend

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue
import lymc.frontend.ast.FormalInterfaceDecl
import lymc.frontend.ast.FormalObjectDecl
import lymc.frontend.ast.FormalProofMember
import lymc.frontend.ast.FormalValMember
import lymc.frontend.ast.ProofDecl

class InterfaceValueParserTest {
    private fun parse(text: String) = Parser(Lexer(SourceFile("Fields.lymx", text.trimIndent())).lex()).parseProgram()

    @Test fun distinguishesContextValuesAndAcceptsBothEmptyTheoremSpellings() {
        val (program, diagnostics) = parse("""
            interface Fields {
                val zero: Nat
                context val unit: Nat
                theorem first: zero == zero
                theorem second(): unit == unit
            }
            object Values: Fields {
                val zero: Nat = 0
                context val unit: Nat = 1
                theorem first(): zero == zero by proof { @exact(refl) }
                theorem second: unit == unit by proof { @exact(refl) }
            }
            theorem closed: true == true by proof { @exact(refl) }
            theorem typed<A: Type>: (x: A) -> x == x by proof { @intro(x) @exact(refl) }
        """)
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString())
        val fields = assertIs<FormalInterfaceDecl>(program.declarations[0]).members
        val implementations = assertIs<FormalObjectDecl>(program.declarations[1]).members
        for (members in listOf(fields, implementations)) {
            assertEquals(listOf(false, true), members.take(2).map { assertIs<FormalValMember>(it).isContext })
            assertTrue(members.drop(2).all { assertIs<FormalProofMember>(it).params.isEmpty() })
        }
        assertTrue(program.declarations.drop(2).all { assertIs<ProofDecl>(it).params.isEmpty() })
    }

    @Test fun incompleteObjectFieldsAndMissingTheoremColonsAreRejected() {
        val (_, missing) = parse("object Value: Fields { val zero: Nat }")
        assertTrue(missing.any { "object val 'zero' requires a body" in it.message })
        for (text in listOf("theorem missing True by proof { @exact(refl) }",
            "interface Bad { theorem missing True }", "interface Bad { val n = 0 }")) {
            assertTrue(parse(text).second.isNotEmpty(), text)
        }
    }
}
