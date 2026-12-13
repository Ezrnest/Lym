package lymc.elab

import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.frontend.SourceFile
import lymc.frontend.ast.Expr
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.TypeAst
import lymc.signature.CallableSignature
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FunctionParameterGroupTest {
    @Test fun eachGroupIntroducesOneFunctionValue() {
        val source = parseLogic(SourceFile("Groups.lym", """
            fun pick(a: A)(b: B, c: C)(d: D): B #nothrow = b
            fun accept(f: fun(A)(B, C)(D): B #nothrow): B = f(a)(b, c)(d)
        """.trimIndent()))
        val pick = assertIs<FunDecl>(source.declarations.first())
        assertEquals(listOf(1, 2, 1), pick.parameterGroupSizes)
        assertEquals(listOf("a"), pick.params.map { it.name })
        val second = assertIs<Expr.Lambda>(pick.body)
        assertEquals(listOf("b", "c"), second.params.map { it.name })
        assertEquals("d", assertIs<Expr.Lambda>(second.body).params.single().name)
        val accept = assertIs<FunDecl>(source.declarations.last())
        val firstType = assertIs<TypeAst.Callable>(accept.params.single().type)
        val secondType = assertIs<TypeAst.Callable>(firstType.result)
        val thirdType = assertIs<TypeAst.Callable>(secondType.result)
        assertTrue(listOf(firstType, secondType, thirdType).all { it.noThrow })
        assertEquals(listOf(1, 2, 1), listOf(firstType, secondType, thirdType).map { it.params.size })
    }

    @Test fun totalFunctionsKeepDeclarationBoundariesInBothSourceModes() {
        for (extension in listOf("lym", "lymx")) {
            val total = if (extension == "lym") "#total" else ""
            val source = parseLogic(SourceFile("Groups.$extension", """
                public inductive class Tag: Type { case mark: Tag }
                public fun pick<A: Type>(a: A)(b: A, c: A)(d: A): A $total { return b }
                public fun direct(t: Tag): Tag $total = pick(t)(t, t)(t)
                public fun staged(t: Tag): Tag $total {
                    val f = pick(t)
                    val g = f(t, t)
                    return g(t)
                }
                public fun merged(t: Tag): Tag $total = pick(t, t, t, t)
                public fun split(t: Tag): Tag $total = pick(t)(t)(t)(t)
                public fun mergedTail(t: Tag): Tag $total = pick(t)(t, t, t)
                public fun splitAlias(t: Tag): Tag $total {
                    val f = pick(t)
                    return f(t)(t)(t)
                }
                public fun call(f: fun(Tag)(Tag, Tag): Tag #total, t: Tag): Tag $total = f(t)(t, t)
                public fun mergeParameter(f: fun(Tag)(Tag, Tag): Tag #total, t: Tag): Tag $total = f(t, t, t)
                public fun splitParameter(f: fun(Tag)(Tag, Tag): Tag #total, t: Tag): Tag $total {
                    val partial = f(t)
                    return partial(t)(t)
                }
                public fun mergedAlias(t: Tag): Tag $total {
                    val all = pick<Tag>
                    return all(t, t, t, t)
                }
            """.trimIndent()))
            val elaborator = SourceElaborator(source)
            val kernel = LymKernel.create()
            val signatures = mutableMapOf<LName, CallableSignature>()
            fun elaborate(index: Int) = elaborator.elaborate(source.declarations[index], kernel, signatures::get, { null })
            kernel.checkInductive(assertIs<DeclarationCandidate.Inductive>(elaborate(0)).inductive)
            val pick = assertIs<DeclarationCandidate.Program>(elaborate(1))
            kernel.checkDeclaration(pick.definition)
            signatures[pick.definition.name] = pick.sir.callSignature
            val lambda = assertIs<SirValue.Lambda>(pick.sir.returned)
            assertIs<SirValue.Lambda>(lambda.body)
            for (index in listOf(2, 3, 8)) {
                kernel.checkDeclaration(assertIs<DeclarationCandidate.Program>(elaborate(index)).definition)
            }
            for (index in listOf(4, 5, 6, 7, 9, 10, 11)) {
                val failure = assertFailsWith<LogicDiagnostic> { elaborate(index) }
                assertContains(failure.message.orEmpty(), "parameter group")
            }
        }
    }

    @Test fun localFunctionTypesKeepTheirGroupsAcrossAliasesAndPartialApplications() {
        for (prefix in listOf("", "ghost ")) {
            val source = parseLogic(SourceFile("Local.lymx", """
                public inductive class Tag: Type { case mark: Tag }
                public fun flat(a: Tag, b: Tag, c: Tag): Tag = a
                public ${prefix}fun valid(t: Tag): Tag {
                    val f: fun(Tag)(Tag, Tag): Tag #total = { a -> { b, c -> flat(a, b, c) } }
                    val g = f(t)
                    return g(t, t)
                }
                public ${prefix}fun merged(t: Tag): Tag {
                    val f: fun(Tag)(Tag, Tag): Tag #total = { a -> { b, c -> flat(a, b, c) } }
                    return f(t, t, t)
                }
                public ${prefix}fun split(t: Tag): Tag {
                    val f: fun(Tag)(Tag, Tag): Tag #total = { a -> { b, c -> flat(a, b, c) } }
                    val g = f(t)
                    return g(t)(t)
                }
                public ${prefix}fun regrouped(t: Tag): Tag {
                    val f: fun(Tag)(Tag, Tag): Tag #total = flat
                    return t
                }
            """.trimIndent()))
            val elaborator = SourceElaborator(source)
            val kernel = LymKernel.create()
            val signatures = mutableMapOf<LName, CallableSignature>()
            fun elaborate(index: Int) = elaborator.elaborate(source.declarations[index], kernel, signatures::get, { null })
            kernel.checkInductive(assertIs<DeclarationCandidate.Inductive>(elaborate(0)).inductive)
            val flat = assertIs<DeclarationCandidate.Program>(elaborate(1))
            kernel.checkDeclaration(flat.definition)
            signatures[flat.definition.name] = flat.sir.callSignature
            val valid = elaborate(2)
            kernel.checkDeclaration(if (prefix.isEmpty()) assertIs<DeclarationCandidate.Program>(valid).definition
                else assertIs<DeclarationCandidate.Definition>(valid).declaration)
            for (index in 3..5) {
                val failure = assertFailsWith<LogicDiagnostic> { elaborate(index) }
                assertContains(failure.message.orEmpty(), "parameter group")
            }
        }
    }

    @Test fun malformedGroupsDoNotDiscardSpecifications() {
        for ((text, expected) in listOf(
            "fun pick(a: A)(a: A): A = a" to "duplicate parameter",
            "fun pick(a: A)(): A #total = a" to "at least one parameter",
        )) {
            val error = assertFailsWith<LogicDiagnostic> { parseLogic(SourceFile("Groups.lym", text)) }
            assertContains(error.message.orEmpty(), expected)
        }
        val source = parseLogic(SourceFile("Groups.lym", "fun pick(a: A)(b: A): A #ensures { result == a } = a"))
        val worker = assertIs<FunDecl>(source.declarations.single()).effectGroupWorker()
        assertEquals(listOf("a", "b"), worker.params.map { it.name })
        assertIs<lymc.frontend.ast.Ensures>(worker.contracts.single())
    }

    @Test fun logicalApplicationsRetainDependentBindersAndGroupWidths() {
        val source = parseLogic(SourceFile("Dependent.lymx", """
            public ghost fun first(A: Type)(x: A, y: A): A { return x }
            public ghost fun keep(A: Type, x: A): A = first(A)(x, x)
            public ghost fun split(A: Type, x: A): A = first(A)(x)(x)
            public ghost fun merged(A: Type, x: A): A = first(A, x, x)
        """.trimIndent()))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source)
        val signatures = mutableMapOf<LName, CallableSignature>()
        fun elaborate(index: Int) = elaborator.elaborate(source.declarations[index], kernel, signatures::get, { null })
        for (index in 0..1) {
            val definition = assertIs<DeclarationCandidate.Definition>(elaborate(index))
            kernel.checkDeclaration(definition.declaration)
            signatures[definition.declaration.name] = checkNotNull(definition.callSignature)
        }
        for (index in 2..3) {
            assertContains(assertFailsWith<LogicDiagnostic> { elaborate(index) }.message.orEmpty(), "parameter group")
        }
    }

    @Test fun totalPostconditionsReferToTheFinalApplication() {
        val source = parseLogic(SourceFile("Postconditions.lym", """
            package lym.core
            universe u
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A, value, value>
            }
            public inductive class A: Type { case first: A; case second: A }
            public fun pick(a: A)(b: A, c: A): A #total
                #ensures { result == a } by proof { @exact(refl) } = a
            public fun automatic(a: A)(b: A, c: A): A #total #ensures { result == a } = a
            public fun invalid(a: A)(b: A, c: A): A #total #ensures { result == a } = b
            public ghost fun evidence(P: Prop)(h: P): P by proof { @exact(h) }
        """.trimIndent()))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source)
        fun elaborate(index: Int) = elaborator.elaborate(source.declarations[index], kernel, { null }, { null })
        for (index in 0..1) {
            kernel.checkInductive(assertIs<DeclarationCandidate.Inductive>(elaborate(index)).inductive)
        }
        for (index in 2..3) {
            val program = assertIs<DeclarationCandidate.Program>(elaborate(index))
            kernel.checkDeclaration(program.definition)
            val certificate = checkNotNull(program.certificate)
            kernel.checkDeclaration(certificate)
            val first = assertIs<LymTerm.Pi>(certificate.type)
            val result = assertIs<LymTerm.Let>(first.codomain)
            assertEquals(LymTerm.App(LymTerm.Const(program.definition.name), bound(0)), result.value)
            // Inside the two quantifiers the binders are a, result, b, c.
            val application = LymTerm.App(LymTerm.App(bound(2), bound(1)), bound(0))
            val equality = CorePrelude.eqType(first.domain, application, bound(3))
            assertEquals(LymTerm.Pi(first.domain, LymTerm.Pi(first.domain, equality)), result.body)
        }
        assertFailsWith<LogicDiagnostic> { elaborate(4) }
        val evidence = assertIs<DeclarationCandidate.Definition>(elaborate(5))
        kernel.checkDeclaration(evidence.declaration)
        assertEquals(LymTerm.Pi(bound(0), bound(1)), assertIs<LymTerm.Pi>(evidence.declaration.type).codomain)
    }
}
