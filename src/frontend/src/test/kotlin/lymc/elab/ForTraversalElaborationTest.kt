package lymc.elab

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.bound
import lymc.core.lccInductive
import lymc.core.lccTerm
import lymc.frontend.SourceFile
import lymc.frontend.ast.Decl
import lymc.signature.CallableSignature
import lymc.sir.EffectValueRefinement
import lymc.sir.RecordFieldBinding
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class ForTraversalElaborationTest {
    private fun equalityKernel() = LymKernel.create().apply {
        val equality = lccTerm { pi("A", sort(universe(0))) { pi("x", "A".v) { pi("y", "A".v) { prop } } } }
        checkInductive(lccInductive(CorePrelude.EQ.value, equality, parameterCount = 1, universeParameters = listOf(0)) {
            constructor(CorePrelude.EQ_REFL.value,
                pi("A", sort(universe(0))) { pi("x", "A".v) { eq("A".v, "x".v, "x".v, universe(0)) } })
        })
    }

    @Test fun anAliasedPullCaseProvesItsActualResultWithoutRepeatingTheCall() {
        val source = parseLogic(SourceFile("Observe.lym", """
            public inductive class Tag: Type { case ready: Tag }
            public inductive class Pull: Type {
                case end: Pull
                case item(value: Tag, next: Tag): Pull
            }
            public fun pull(input: Tag): Pull #total = Pull.item(input, input)
            public fun entry(input: Tag): Tag #nothrow = when (pull(input)) {
                case Pull.end => input
                case observed: Pull.item(value, next) => {
                    check { pull(input) == observed }
                    check { observed == Pull.item(value, next) }
                    next
                }
            }
        """.trimIndent()))
        val kernel = equalityKernel()
        val elaborator = SourceElaborator(source)
        val (tag, result, pull, entry) = source.declarations
        for (declaration in listOf(tag, result)) {
            val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkInductive(family.inductive)
        }
        val selected = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(pull, kernel, { null }, { null }))
        kernel.checkDeclaration(selected.definition)
        val subtype = EffectValueRefinement.family
        val accessors = listOf("value", "property").associate { field ->
            val name = subtype.child(field)
            name to RecordFieldBinding(subtype, name, name.child("\$accessor"))
        }
        val worker = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(entry, kernel,
            { selected.sir.callSignature.takeIf { _ -> it == selected.definition.name } }, accessors::get))
        val operations = worker.sir.blocks.map { it.end }
        val reply = operations.filterIsInstance<SirEffectTerminator.Evaluate>().single()
        assertEquals(selected.definition.name, assertIs<SirValue.Call>(reply.value).name)
        assertTrue(reply.observesResult)
        val match = operations.filterIsInstance<SirEffectTerminator.Match>().single()
        assertTrue(match.observesSubject)
        assertEquals(SirValue.Local(3), match.subject)
        val value = assertIs<SirEffectTerminator.Return>(match.cases[1].region.blocks.single().end).value
        assertEquals(SirValue.Local(6), value)
    }

    @Test fun projectsTheSelectedIteratorFromAnIndexedTraversal() {
        val source = parseLogic(SourceFile("Traversal.lym", """
            package lym.program.iteration
            public inductive class Tag: Type { case ready: Tag }
            public inductive class PullResult<A: Type, C: Type>: Type {
                case end: PullResult<A, C>
                case item(value: A, nextCursor: C): PullResult<A, C>
            }
            public inductive class Iterator(initial: Tag, next: Tag -> PullResult<Tag, Tag>)
            public inductive class TraversalWithLaws<spec: Tag>(iterator: Iterator)
            public fun traversal(this: Tag): TraversalWithLaws<this> #total =
                TraversalWithLaws<this>(Iterator(this, { _: Tag -> PullResult.end<Tag, Tag> }))
            public fun entry(input: Tag): Tag #nothrow {
                for (_ in input) { break }
                return input
            }
        """.trimIndent()))
        val kernel = equalityKernel()
        val elaborator = SourceElaborator(source)
        val namespace = LName("lym.program.iteration")
        val iterator = LymTerm.Const(namespace.child("Iterator"))
        val traversal = LymTerm.Const(namespace.child("TraversalWithLaws"))
        val tag = LymTerm.Const(namespace.child("Tag"))
        val pull = LymTerm.App(LymTerm.App(LymTerm.Const(namespace.child("PullResult")), tag), tag)
        val fields = mutableMapOf<LName, RecordFieldBinding>()
        val signatures = mutableMapOf<LName, CallableSignature>()
        fun elaborate(declaration: Decl) = elaborator.elaborate(declaration, kernel, signatures::get, fields::get)
        for (declaration in source.declarations.take(4)) {
            kernel.checkInductive(assertIs<DeclarationCandidate.Inductive>(elaborate(declaration)).inductive)
        }
        fun field(owner: LymTerm.Const, member: String, receiver: LymTerm, result: LymTerm, index: LymTerm? = null) {
            val name = owner.name.child(member)
            val accessor = RecordFieldBinding(owner.name, name, name.child("\$accessor"))
            val type = LymTerm.Pi(receiver, result)
            val projection = LymTerm.Const(name)
            val applied = if (index == null) projection else LymTerm.App(projection, bound(1))
            val body = LymTerm.Lam(receiver, LymTerm.App(applied, bound(0)))
            kernel.checkDeclaration(UncheckedDeclaration(accessor.accessor,
                index?.let { LymTerm.Pi(it, type) } ?: type, index?.let { LymTerm.Lam(it, body) } ?: body))
            fields[name] = accessor
        }
        field(iterator, "initial", iterator, tag)
        field(iterator, "next", iterator, LymTerm.Pi(tag, pull))
        field(traversal, "iterator", LymTerm.App(traversal, bound(0)), iterator, tag)
        val method = assertIs<DeclarationCandidate.Program>(elaborate(source.declarations[4]))
        kernel.checkDeclaration(method.definition)
        signatures[method.definition.name] = method.sir.callSignature

        val entry = assertIs<DeclarationCandidate.EffectProgram>(elaborate(source.declarations.last()))
        val prefix = entry.sir.blocks.takeWhile { it.end !is SirEffectTerminator.Loop }.map { block ->
            assertIs<SirEffectTerminator.Evaluate>(block.end).value
        }
        assertEquals(4, prefix.size)
        assertEquals(method.definition.name, assertIs<SirValue.Call>(prefix[0]).name)
        val selected = assertIs<SirValue.Projection>(prefix[1])
        assertEquals(traversal.name.child("iterator"), selected.field.projection)
        assertEquals(SirValue.Local(3), selected.receiver)
        assertEquals(listOf(SirValue.Local(4), SirValue.Local(4)), prefix.drop(2).map {
            assertIs<SirValue.Projection>(it).receiver
        })
        val loop = assertIs<SirEffectTerminator.Loop>(entry.sir.blocks[4].end)
        val pullCall = assertIs<SirValue.Apply>(assertIs<SirEffectTerminator.Evaluate>(loop.iteration.blocks.first().end).value)
        assertEquals(SirValue.Local(6), pullCall.function)
        val signature = entry.sir.partialLoopSignatures.getValue(0)
        assertEquals(listOf(SirValue.Local(4), SirValue.Local(6)), signature.captures)
        val applications = entry.loopWorkers.single().iteration.fold(mutableListOf<LymTerm.App>()) { found, term ->
            if (term is LymTerm.App && term.function is LymTerm.Let) found.add(term)
            found
        }
        val application = applications.single()
        val callable = assertIs<LymTerm.Let>(application.function)
        val projection = assertIs<LymTerm.App>(callable.body)
        val nextAccessor = LymTerm.Const(fields.getValue(iterator.name.child("next")).accessor)
        assertEquals(nextAccessor, projection.function)
        val iteration = CoreContext.empty.extend("other", iterator).extend("iterator", iterator)
            .extend("next", LymTerm.Pi(tag, pull)).extend("cursor", tag)
        val selectedApplication = LymTerm.App(LymTerm.App(nextAccessor, bound(2)), bound(0))
        val witness = CorePrelude.eqRefl(pull, application)
        kernel.checkTerm(iteration, witness, CorePrelude.eqType(pull, selectedApplication, application))
        val otherApplication = LymTerm.App(LymTerm.App(nextAccessor, bound(3)), bound(0))
        assertFailsWith<CoreKernelException> {
            kernel.checkTerm(iteration, witness, CorePrelude.eqType(pull, otherApplication, application))
        }
    }
}
