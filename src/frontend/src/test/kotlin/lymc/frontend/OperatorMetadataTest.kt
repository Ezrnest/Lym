package lymc.frontend

import lymc.elab.LogicDiagnostic
import lymc.elab.logicSymbols
import lymc.elab.parseLogic
import lymc.frontend.ast.FunDecl
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class OperatorMetadataTest {
    @Test
    fun parsedOperatorBindsItsAuthoredNameToTheCanonicalOperation() {
        val program = parseLogic(SourceFile("Operator.lymx", """
            package example
            public operator("+", infixl) fun add(left: Int, right: Int): Int = left
        """.trimIndent()))
        val function = assertIs<FunDecl>(program.declarations.single())
        val spec = assertNotNull(function.operatorSpec)
        assertEquals("+", spec.token)
        assertEquals(SourceOperatorFixity.INFIXL, spec.fixity)
        assertEquals(2, spec.span.start.line)
        val metadata = assertNotNull(SourceOperators.forDeclaration(function.name, function.params.size, function.span, spec))
        assertEquals("plus", metadata.canonicalName)
        assertEquals(65, metadata.precedence)
        val symbol = logicSymbols(program, function).single()
        assertEquals("example.add", symbol.name.value)
        assertEquals(metadata.canonicalName, symbol.operatorName)
    }

    @Test
    fun builtinShorthandUsesTheWrittenArityAndTheOriginalFieldIdentity() {
        val program = parseLogic(SourceFile("Operations.lymx", """
            package example
            public interface Both<A: Type> {
                operator("-") fun negate(x: A): A
                operator("-") fun subtract(x: A, y: A): A
                operator("+", infixl) fun combine(x: A, y: A): A
            }
            public operator("*") fun action(context base: Nat, x: Nat, y: Nat): Nat = x
        """.trimIndent()))
        val declarations = program.declarations.flatMap { logicSymbols(program, it) }
        assertEquals(mapOf("example.Both.negate" to "unaryMinus", "example.Both.subtract" to "minus",
            "example.Both.combine" to "plus", "example.action" to "times"),
            declarations.filter { it.operatorName != null }.associate { it.name.value to it.operatorName })
    }

    @Test
    fun aBareOperatorIsDiagnosedAtTheAuthoredKeyword() {
        val declarations = listOf(
            "operator fun plus(a: Int, b: Int): Int = a",
            "operator fun pow(a: Int, b: Int): Int = a",
            "interface Operations { operator fun plus(a: Int, b: Int): Int }",
            "object Operations { operator fun plus(a: Int, b: Int): Int = a }",
        )
        for (declaration in declarations) {
            val source = SourceFile("BareOperator.lymx", "package example\n$declaration")
            val failure = assertFailsWith<LogicDiagnostic> { parseLogic(source) }
            assertEquals(missingOperatorSpecMessage, failure.message)
            assertEquals(source.path, failure.span.sourcePath)
            assertEquals(2, failure.span.start.line)
            assertEquals(declaration.indexOf("operator") + 1, failure.span.start.column)
            assertEquals("operator", source.text.substring(failure.span.start.offset, failure.span.end.offset))
        }
    }

    @Test
    fun invalidArityFixityAndPrecedenceCannotProduceOperatorBindings() {
        val declarations = listOf(
            "operator(\"+\", infixl) fun add(a: Int): Int = a" to "expects 2 value parameter(s), found 1",
            "operator(\"+\", infixl, 65) fun add(a: Int, b: Int): Int = a" to "must not specify precedence",
            "operator(\"+\", infixr) fun add(a: Int, b: Int): Int = a" to "does not allow fixity infixr",
            "operator(\"⋆\", infixl) fun star(a: Int, b: Int): Int = a" to "must specify precedence",
            "operator(\"⋆\") fun star(a: Int, b: Int): Int = a" to "must specify fixity and precedence",
            "interface Bad { operator(\"*\") fun scale(a: Nat): Nat }" to "does not support arity 1",
            "interface Bad { operator(\"-\", prefix) fun minus(a: Nat, b: Nat): Nat }" to "expects 1 value parameter(s)",
        )
        for ((declaration, message) in declarations) {
            val invalid = SourceFile("InvalidOperator.lymx", declaration)
            val failure = assertFailsWith<LogicDiagnostic> {
                val program = parseLogic(invalid)
                logicSymbols(program, program.declarations.single())
            }
            assertContains(failure.message.orEmpty(), message)
            assertEquals(invalid.path, failure.span.sourcePath)
        }
    }

    @Test
    fun declarationIndexDoesNotAcceptAnOperatorWithoutMetadataInTheSourceTree() {
        val program = parseLogic(SourceFile("Operator.lymx", "operator(\"+\", infixl) fun add(a: Int, b: Int): Int = a"))
        val function = assertIs<FunDecl>(program.declarations.single()).copy(operatorSpec = null)
        val failure = assertFailsWith<LogicDiagnostic> { logicSymbols(program, function) }
        assertEquals(missingOperatorSpecMessage, failure.message)
    }
}
