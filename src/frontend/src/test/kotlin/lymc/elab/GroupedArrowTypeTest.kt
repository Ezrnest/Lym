package lymc.elab

import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue
import lymc.core.LymKernel
import lymc.frontend.SourceFile
import lymc.frontend.ast.TypeAliasDecl
import lymc.frontend.ast.TypeAst
import lymc.frontend.ast.render

class GroupedArrowTypeTest {
    private fun type(text: String): TypeAst {
        val program = parseLogic(SourceFile("Arrow.lym", "type T = $text"))
        return assertIs<TypeAliasDecl>(program.declarations.single()).body
    }

    @Test fun explicitGroupsRetainTheirWidthsAcrossEquivalentSpellings() {
        for ((text, expected) in listOf(
            "(A, B) -> C" to listOf(2),
            "fun(A, B): C #total" to listOf(2),
            "fun(A): B #total" to listOf(1),
            "A -> (B, C) -> D" to listOf(1, 2),
            "fun(A): (fun(B, C): D #total) #total" to listOf(1, 2),
            "fun(A)(B, C): D #total" to listOf(1, 2),
            "(A, B) -> C -> D" to listOf(2, 1),
            "fun(A)(B): C #total" to listOf(1, 1),
            "(A -> B, F<C, D>) -> E" to listOf(2),
            "A -> B -> C" to emptyList(),
            "(x: A) -> (y: B) -> C" to emptyList(),
        )) {
            val parsed = assertIs<TypeAst.Pi>(type(text))
            assertEquals(expected, parsed.parameterGroupSizes, text)
            assertEquals(expected, assertIs<TypeAst.Pi>(type(parsed.render())).parameterGroupSizes, text)
        }
        assertEquals("(A, B) -> C", type("fun(A, B): C #total").render())
        assertEquals("A -> B -> C", type("A -> B -> C").render())
        assertIs<TypeAst.Callable>(type("fun(A, B): C #nothrow"))
    }

    @Test fun dependentGroupBindsEachParameterInTheFollowingDomains() {
        val source = parseLogic(SourceFile("Dependent.lymx", """
            public type Arrow(A: Type, B: A -> Type) = (x: A, y: B(x)) -> B(x)
            public type Explicit(A: Type, B: A -> Type) = fun(x: A, y: B(x)): B(x) #total
        """.trimIndent()))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source)
        for (declaration in source.declarations) {
            val first = assertIs<TypeAst.Pi>(assertIs<TypeAliasDecl>(declaration).body)
            assertEquals(listOf(2), first.parameterGroupSizes)
            assertEquals("x", first.paramName)
            assertEquals("y", assertIs<TypeAst.Pi>(first.codomain).paramName)
            val item = elaborator.elaborate(declaration, kernel, { null }, { null })
            kernel.checkDeclaration(assertIs<DeclarationCandidate.Definition>(item).declaration)
        }
    }

    @Test fun aTotalGroupMustBeAppliedInOneCall() {
        for (annotation in listOf("(Tag, Tag) -> Tag", "fun(Tag, Tag): Tag #total")) {
            val program = parseLogic(SourceFile("Application.lymx", """
                public inductive class Tag: Type { case mark: Tag }
                public fun valid(f: $annotation, x: Tag): Tag = f(x, x)
                public fun invalid(f: $annotation, x: Tag): Tag = f(x)(x)
                public fun legacy(f: Tag -> Tag -> Tag, x: Tag): Tag = f(x, x)
            """.trimIndent()))
            val kernel = LymKernel.create()
            val elaborator = SourceElaborator(program)
            fun elaborate(index: Int) = elaborator.elaborate(program.declarations[index], kernel, { null }, { null })
            kernel.checkInductive(assertIs<DeclarationCandidate.Inductive>(elaborate(0)).inductive)
            for (index in listOf(1, 3)) {
                kernel.checkDeclaration(assertIs<DeclarationCandidate.Program>(elaborate(index)).definition)
            }
            val error = assertFailsWith<LogicDiagnostic> { elaborate(2) }
            assertContains(error.message.orEmpty(), "needs 2 arguments")
        }
    }

    @Test fun groupsRejectDuplicateNamesAndMalformedArrows() {
        for (text in listOf("(x: A, x: B) -> C", "fun(x: A)(x: B): C #total", "(x: A) -> (x: B, y: C) -> D")) {
            val error = assertFailsWith<LogicDiagnostic> { type(text) }
            assertContains(error.message.orEmpty(), "duplicate parameter")
        }
        for (text in listOf("() -> B", "fun(): B #total", "(A, B)", "(A, B) ->", "(A, ) -> C")) {
            val error = assertFailsWith<LogicDiagnostic> { type(text) }
            assertTrue(error.message.orEmpty().isNotBlank(), text)
        }
    }
}
