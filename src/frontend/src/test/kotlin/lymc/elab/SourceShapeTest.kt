package lymc.elab

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import lymc.frontend.SourceFile
import lymc.frontend.SourceShape
import lymc.frontend.afterGroups
import lymc.frontend.groupWidths
import lymc.frontend.substitute

class SourceShapeTest {
    private fun symbols(source: String): Map<String, LogicSymbol> {
        val program = parseLogic(SourceFile("Shapes.lym", "package shapes\n" + source.trimIndent()))
        return logicSymbolsByDeclaration(listOf(program)).getValue(program).flatten().associateBy { it.sourceSpelling }
    }

    @Test fun declarationGroupsPreserveFollowingArrowsAndHigherOrderAliases() {
        val symbols = symbols("""
            public type Endo<A> = A -> A
            public type Binary<A> = (A, A) -> A
            public type Wrapped<A> = Endo<Binary<A>>
            public fun apply<A>(operation: Wrapped<A>)(left: A, right: A): A -> (A, A) -> A #total =
                { z -> { x, y -> z } }
        """)
        val item = symbols.getValue("apply")
        assertEquals(listOf(1, 2), item.parameterGroupSizes)
        assertEquals(listOf(1, 2), item.resultParameterGroups)
        val type = checkNotNull(item.functionShape)
        assertEquals(listOf(1, 2, 1, 2), type.groupWidths())
        val higherOrder = assertIs<SourceShape.Function>(type.parameters.single())
        assertEquals(symbols.getValue("Wrapped").aliasShape, higherOrder)
        val binary = symbols.getValue("Binary").aliasShape
        assertEquals(binary, higherOrder.parameters.single())
        assertEquals(binary, higherOrder.result)
        assertEquals(SourceShape.Parameter(0), type.afterGroups(4))
    }

    @Test fun substitutionDoesNotCaptureCallerParametersOrShadowedAliases() {
        val symbols = symbols("""
            public type Callback = (Nat, Nat) -> Nat
            public type Id<A> = A
            public type Action<A> = A -> Callback
            public type Shadow<Callback> = Callback
            public type Local = (Callback: Type) -> Callback
            public fun pass<A>(value: Id<A>): A #total = value
        """)
        val variable = SourceShape.Parameter(0)
        val pass = checkNotNull(symbols.getValue("pass").functionShape)
        assertEquals(variable, pass.parameters.single())
        assertEquals(variable, pass.result)
        assertEquals(variable, symbols.getValue("Shadow").aliasShape)
        assertNull(symbols.getValue("Local").aliasShape.afterGroups(1))
        val action = symbols.getValue("Action").aliasShape
        val specialized = pass.substitute(listOf(action))
        assertEquals(action, specialized.afterGroups(1))
        assertEquals(listOf(1, 1, 2), specialized.groupWidths())
    }

    @Test fun programFunctionTypesRetainAnEmptyGroupAndNestedCallableParameters() {
        val symbols = symbols("""
            public fun call(f: fun()(Nat, Nat): Nat #nothrow): Nat = f()(1, 2)
        """)
        val type = checkNotNull(symbols.getValue("call").functionShape)
        assertEquals(listOf(0, 2), type.parameters.single().groupWidths())
    }
}
