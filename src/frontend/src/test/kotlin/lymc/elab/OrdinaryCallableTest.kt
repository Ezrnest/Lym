package lymc.elab

import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue
import lymc.core.LName
import lymc.core.LymKernel
import lymc.frontend.CallableSignatureScope
import lymc.frontend.SourceFile
import lymc.frontend.ast.Program
import lymc.signature.CallableSignature
import lymc.sir.SirValue

/** A fixture with one overload must still install and call its signature-qualified name. */
internal fun Iterable<LName>.callableName(spelling: String): LName =
    single { it.value != spelling && it.sourceDeclarationSpelling() == spelling }

class OrdinaryCallableTest {
    private fun parse(path: String, text: String): Program =
        parseLogic(SourceFile(path, "package sample\n" + text.trimIndent()))

    private fun symbol(source: String): LogicSymbol {
        val program = parse("Identity.lymx", source)
        return logicSymbols(program, program.declarations.single()).single()
    }

    @Test fun aSecondFileAndAContextCandidateDoNotRenameTheOriginalCallable() {
        val first = parse("A.lymx", "public fun pick(value: Nat): Nat = value")
        val second = parse("B.lymx", "public fun pick(value: Bool): Bool = value")
        val contextual = parse("C.lymx", "public fun pick(value: Nat, context defaultValue: Nat): Nat = defaultValue")
        val single = logicSymbolsByDeclaration(listOf(first)).getValue(first).single().single()
        assertTrue(single.name.value.startsWith("sample.pick\$overload"))
        assertEquals(64, single.name.value.substringAfter("\$overload").length)
        assertEquals("pick", single.sourceSpelling)
        assertEquals("sample.pick", single.name.sourceDeclarationSpelling())
        val combined = logicSymbolsByDeclaration(listOf(second, contextual, first))
        assertEquals(single, combined.getValue(first).single().single())
        val names = bindLogicNames("sample", combined.values.flatten().flatten())
        assertEquals(3, names.getValue("pick").map { it.name }.distinct().size)
        assertTrue(names.getValue("sample.pick").isOrdinaryOverloadFamily())
    }

    @Test fun theSignatureUsesBoundVariablesAndParameterRoles() {
        val generic = symbol("""
            universe u
            public fun <T: Type u> apply(f: (x: T) -> T, y: T): T = f(y)
        """)
        val renamed = symbol("""
            universe unused, v
            public fun <U: Type v> apply(g: (z: U) -> U, z: U): U = z
        """)
        assertEquals(generic.name, renamed.name)
        assertNotEquals(generic.parameterNames, renamed.parameterNames)
        val ordinary = symbol("public fun choose(x: Nat): Nat = x")
        assertEquals(ordinary.name, symbol("import lym.core.Nat as N\npublic fun choose(n: N): N = n").name)
        assertNotEquals(ordinary.name, symbol("public fun choose(context x: Nat): Nat = x").name)
        assertNotEquals(ordinary.name, symbol("public fun choose(ghost x: Nat): Nat = 0").name)
        assertEquals("sample.choose", symbol("public ghost fun choose(x: Nat): Nat = x").name.value)
    }

    @Test fun qualifiedAndAliasedImportsUseTheExportingTypesOriginalOwner() {
        val wildcard = parse("A.lymx", "import first.*\npublic fun pick(x: Item): Item = x")
        val other = parse("B.lymx", "import second.*\npublic fun pick(x: Item): Item = x")
        val alias = parse("C.lymx", "import facade.Thing as T\npublic fun pick(x: T): T = x")
        val prefix = parse("D.lymx", "import facade.* as f\npublic fun pick(x: f.Thing): f.Thing = x")
        val qualified = parse("E.lymx", "import first.*\npublic fun pick(x: first.Item): first.Item = x")
        val facade = parseLogic(SourceFile("Facade.lymx", "package facade\npublic import first.Item as Thing"))
        val scope = CallableSignatureScope(listOf(wildcard, other, alias, prefix, qualified, facade),
            external = { mapOf("Item" to "$it.Item") })
        fun encoded(file: Program) = logicSymbols(file, file.declarations.single(), scope).single().name
        val original = encoded(wildcard)
        assertNotEquals(original, encoded(other))
        for (file in listOf(alias, prefix, qualified)) assertEquals(original, encoded(file))
        assertEquals(symbol("public fun pick(x: Item): Item = x").name,
            symbol("public fun pick(x: sample.Item): sample.Item = x").name)
    }

    @Test fun signaturesAndConflictsUseEveryFamilyInAMutualBlock() {
        val types = parseLogic(SourceFile("Types.lymx", """
            package paths
            mutual {
                public inductive class Start: Type {
                    case stop: Start
                    case next(tail: Edge): Start
                }
                public inductive class Edge: Type { case next(tail: Start): Edge }
            }
        """.trimIndent()))
        val wildcard = parse("A.lymx", "import paths.*\npublic fun keep(x: Edge): Edge = x")
        val alias = parse("B.lymx", "import paths.Edge as E\npublic fun keep(x: E): E = x")
        val scope = CallableSignatureScope(listOf(types, wildcard, alias))
        fun identity(file: Program) = logicSymbols(file, file.declarations.single(), scope).single().name
        assertEquals(identity(alias), identity(wildcard))
        assertNotEquals(symbol("public fun keep(x: Edge): Edge = x").name, identity(wildcard))

        val conflict = parseLogic(SourceFile("Other.lymx", "package paths\npublic fun Edge(x: Start): Start = x"))
        for (pair in listOf(listOf(types, conflict), listOf(conflict, types))) {
            val failure = assertFailsWith<LogicDiagnostic> { logicSymbolsByDeclaration(pair) }
            assertContains(failure.message.orEmpty(), "ordinary function 'paths.Edge' conflicts with another declaration")
        }
    }

    @Test fun aResultTypeCannotDisambiguateTwoCopiesOfTheSameSignature() {
        val original = parse("A.lymx", "public fun pick(x: Nat): Nat = x")
        val duplicate = parse("B.lymx", "public fun pick(y: Nat): Bool = true")
        val failure = assertFailsWith<LogicDiagnostic> { logicSymbolsByDeclaration(listOf(original, duplicate)) }
        assertContains(failure.message.orEmpty(), "duplicate callable signature for 'pick'")
        assertEquals("B.lymx", failure.span.sourcePath)
        val other = parse("C.lymx", "public type pick = Nat")
        for (pair in listOf(listOf(original, other), listOf(other, original))) {
            assertContains(assertFailsWith<LogicDiagnostic> { logicSymbolsByDeclaration(pair) }.message.orEmpty(),
                "conflicts with another declaration")
        }
    }

    @Test fun ordinaryCallsUseTheMatchingDeclarationAndRefuseAnOverloadedFunctionValue() {
        val source = parse("Pick.lymx", """
            public inductive class Tag: Type { case mark: Tag }
            public inductive class Other: Type { case mark: Other }
            public fun pick(value: Tag): Tag = value
            public fun pick(value: Other): Other = value
            public fun use(input: Other): Other = pick(input)
            public fun invalid(): Tag -> Tag = pick
            public fun named(input: Tag): Tag = pick(value = input)
        """)
        val kernel = LymKernel.create()
        val signatures = mutableMapOf<LName, CallableSignature>()
        val elaborator = SourceElaborator(source)
        fun check(index: Int) = elaborator.elaborate(source.declarations[index], kernel, signatures::get, { null })
        for (index in 0..1) kernel.checkInductive(assertIs<DeclarationCandidate.Inductive>(check(index)).inductive)
        val targets = (2..3).map { index ->
            val item = assertIs<DeclarationCandidate.Program>(check(index))
            kernel.checkDeclaration(item.definition)
            signatures[item.sir.name] = item.sir.callSignature
            item.sir.name
        }
        assertNotEquals(targets.first(), targets.last())
        val entry = assertIs<DeclarationCandidate.Program>(check(4))
        assertEquals(targets.last(), assertIs<SirValue.Call>(entry.sir.returned).name)
        assertContains(assertFailsWith<LogicDiagnostic> { check(5) }.message.orEmpty(), "ambiguous logical name 'pick'")
        val named = assertIs<DeclarationCandidate.Program>(check(6))
        assertEquals(targets.first(), assertIs<SirValue.Call>(named.sir.returned).name)
    }
}
