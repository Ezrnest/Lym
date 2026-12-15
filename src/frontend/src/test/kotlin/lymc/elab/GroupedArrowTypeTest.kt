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
import lymc.frontend.groupWidths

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
            "A -> B -> C" to listOf(1, 1),
            "(x: A) -> (y: B) -> C" to listOf(1, 1),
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

    @Test fun standaloneValueGroupingFollowsLongForwardChainsWithoutExpandingCycles() {
        val program = parseLogic(SourceFile("Names.lymx", buildString {
            repeat(2048) { appendLine("public val name$it = name${it + 1}") }
            appendLine("public val name2048 = { x: Nat, y: Nat -> x }")
            appendLine("private val left = right")
            appendLine("private val right = left")
        }))
        val symbols = standaloneSymbols(program, emptyMap(), emptyMap())
        assertEquals(listOf(2), symbols.first().single().valueShape.groupWidths())
        assertEquals(null, symbols.last().single().valueShape)
    }

    @Test fun aTotalGroupMustBeAppliedInOneCall() {
        for (annotation in listOf("(Tag, Tag) -> Tag", "fun(Tag, Tag): Tag #total")) {
            val program = parseLogic(SourceFile("Application.lymx", """
                public inductive class Tag: Type { case mark: Tag }
                public fun valid(f: $annotation, x: Tag): Tag = f(x, x)
                public fun invalid(f: $annotation, x: Tag): Tag = f(x)(x)
            """.trimIndent()))
            val kernel = LymKernel.create()
            val elaborator = SourceElaborator(program)
            fun elaborate(index: Int) = elaborator.elaborate(program.declarations[index], kernel, { null }, { null })
            kernel.checkInductive(assertIs<DeclarationCandidate.Inductive>(elaborate(0)).inductive)
            kernel.checkDeclaration(assertIs<DeclarationCandidate.Program>(elaborate(1)).definition)
            val error = assertFailsWith<LogicDiagnostic> { elaborate(2) }
            assertContains(error.message.orEmpty(), "needs 2 arguments")
        }
    }

    @Test fun consecutiveArrowsRequireSuccessiveCallsIncludingThroughLocalAliases() {
        for (annotation in listOf("Tag -> Tag -> Tag", "(a: Tag) -> (b: Tag) -> Tag", "fun(Tag)(Tag): Tag #total")) {
            val program = parseLogic(SourceFile("Curried.lymx", """
                public inductive class Tag: Type { case mark: Tag }
                public fun valid(f: $annotation, x: Tag): Tag = f(x)(x)
                public fun saved(f: $annotation, x: Tag): Tag { val g = f(x); return g(x) }
                public fun merged(f: $annotation, x: Tag): Tag = f(x, x)
                public fun alias(f: $annotation, x: Tag): Tag { val g = f; return g(x, x) }
                public ghost fun proof(f: $annotation, x: Tag): Tag = f(x, x)
                public type Index(F: Tag -> Tag -> Type, x: Tag) = F(x, x)
                public type Applied(F: Tag -> Tag -> Type, x: Tag) = F(x)(x)
            """.trimIndent()))
            val kernel = LymKernel.create()
            val elaborator = SourceElaborator(program)
            fun elaborate(index: Int) = elaborator.elaborate(program.declarations[index], kernel, { null }, { null })
            kernel.checkInductive(assertIs<DeclarationCandidate.Inductive>(elaborate(0)).inductive)
            for (index in 1..2) kernel.checkDeclaration(assertIs<DeclarationCandidate.Program>(elaborate(index)).definition)
            for (index in 3..6) {
                val error = assertFailsWith<LogicDiagnostic> { elaborate(index) }
                assertContains(error.message.orEmpty(), "needs 1 arguments")
            }
            kernel.checkDeclaration(assertIs<DeclarationCandidate.Definition>(elaborate(7)).declaration)
        }
    }

    @Test fun functionTypeAliasesKeepTheDeclaredWidthsOnParametersAndLocals() {
        val program = parseLogic(SourceFile("Alias.lymx", """
            public inductive class Tag: Type { case mark: Tag }
            public type Curried = Tag -> Tag -> Tag
            public type Together<A> = (A, A) -> A
            public fun first(f: Curried, x: Tag): Tag = f(x)(x)
            public fun second(f: Together<Tag>, x: Tag): Tag = f(x, x)
            public fun local(f: Curried, x: Tag): Tag { val g: Together<Tag> = { a, b -> f(a)(b) }; return g(x, x) }
            public fun nested(f: Tag -> Together<Tag>, x: Tag): Tag = f(x)(x, x)
            public fun merged(f: Curried, x: Tag): Tag = f(x, x)
            public fun split(f: Together<Tag>, x: Tag): Tag = f(x)(x)
            public fun wrongLocal(f: Together<Tag>, x: Tag): Tag { val g: Curried = f; return g(x, x) }
            public ghost fun wrongProof(f: Curried, x: Tag): Tag = f(x, x)
            public fun wrongResult(f: Tag -> Together<Tag>, x: Tag): Tag = f(x)(x)(x)
        """.trimIndent()))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(program)
        fun elaborate(index: Int) = elaborator.elaborate(program.declarations[index], kernel, { null }, { null })
        kernel.checkInductive(assertIs<DeclarationCandidate.Inductive>(elaborate(0)).inductive)
        for (index in 1..2) kernel.checkDeclaration(assertIs<DeclarationCandidate.Definition>(elaborate(index)).declaration)
        for (index in 3..6) kernel.checkDeclaration(assertIs<DeclarationCandidate.Program>(elaborate(index)).definition)
        for (index in 7..11) {
            val error = assertFailsWith<LogicDiagnostic> { elaborate(index) }
            assertContains(error.message.orEmpty(), "parameter group")
        }
    }

    @Test fun groupsRejectDuplicateNamesAndMalformedArrows() {
        for (text in listOf("(x: A, x: B) -> C", "fun(x: A)(x: B): C #total",
            "fun(x: A)(x: B): C #total #ensures { result == result }", "(x: A) -> (x: B, y: C) -> D")) {
            val error = assertFailsWith<LogicDiagnostic> { type(text) }
            assertContains(error.message.orEmpty(), "duplicate parameter")
        }
        for (text in listOf("() -> B", "fun(): B #total", "(A, B)", "(A, B) ->", "(A, ) -> C")) {
            val error = assertFailsWith<LogicDiagnostic> { type(text) }
            assertTrue(error.message.orEmpty().isNotBlank(), text)
        }
    }
}
