package lymc.elab

import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.level
import lymc.frontend.SourceFile
import lymc.sir.EffectCallSignature
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class AggregateLiteralElaborationTest {
    private val pair = LName("lym.core.Pair")
    private val list = LName("lym.core.List")
    private val tag = LymTerm.Const(LName("lym.core.Tag"))
    private val other = LName("lym.core.Other")
    private val imports = mapOf(
        "Product" to listOf(LogicNameBinding(pair)),
        "Sequence" to listOf(LogicNameBinding(list)),
        "Tag" to listOf(LogicNameBinding(tag.name)),
        "Other" to listOf(LogicNameBinding(other)),
        "Nat" to listOf(LogicNameBinding(CorePrelude.NAT)),
        "Int" to listOf(LogicNameBinding(CorePrelude.INT)),
    )

    @Test fun literalsKeepTheCheckedConstructorsEvenWhenTheirNamesAreShadowed() {
        val source = parseLogic(SourceFile("Program.lymx", """
            public fun pack(Pair: Tag, List: Tag): Product<Tag,Sequence<Tag>> {
                val sequence = [List, Pair]
                return (Pair, sequence)
            }
        """.trimIndent()))
        val kernel = kernel()
        val function = assertIs<DeclarationCandidate.Program>(
            SourceElaborator(source, imports).elaborate(source.declarations.single(), kernel, { null }, { null }),
        )
        kernel.checkDeclaration(function.definition)

        val binding = assertIs<SirValue.Let>(function.sir.returned)
        val first = assertIs<SirValue.Constructor>(binding.initializer)
        val second = assertIs<SirValue.Constructor>(first.fields[1])
        val end = assertIs<SirValue.Constructor>(second.fields[1])
        assertEquals(listOf(list.child("cons"), list.child("cons"), list.child("nil")), listOf(first.name, second.name, end.name))
        assertEquals(listOf(tag), first.genericArguments)
        assertEquals(listOf(level(0)), first.universes)
        assertEquals(listOf(SirValue.Local(1), SirValue.Local(0)), listOf(first.fields[0], second.fields[0]))
        assertEquals(emptyList(), end.fields)
        val result = assertIs<SirValue.Constructor>(binding.body)
        assertEquals(pair.child("intro"), result.name)
        assertEquals(listOf(SirValue.Local(0), SirValue.Local(2)), result.fields)
    }

    @Test fun numericListsInferTheElementTypeBeforeDefaultingLiterals() {
        val source = parseLogic(SourceFile("NumericLists.lymx", """
            private fun <A: Type> empty(): Sequence<A> #total = []
            public fun literalFirst(n: Nat): Sequence<Nat> {
                val values = [1, n]
                return values
            }
            public fun typedFirst(n: Nat): Sequence<Nat> {
                val values = [n, 1]
                return values
            }
            public fun defaultIntegers(): Sequence<Int> {
                val values = [1, 2]
                return values
            }
            public fun nested(n: Nat): Sequence<Sequence<Sequence<Nat>>> {
                val values = [[[]], [[1,n]]]
                return values
            }
            public fun pairs(n: Nat): Sequence<Product<Nat,Nat>> {
                val values = [(1,n), (n,1)]
                return values
            }
            public fun emptyCallFirst(n: Nat): Sequence<Sequence<Nat>> {
                val values = [empty(), [n]]
                return values
            }
        """.trimIndent()))
        val kernel = kernel()
        val elaborator = SourceElaborator(source, imports)
        val empty = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(source.declarations.first(), kernel, { null }, { null }))
        kernel.checkDeclaration(empty.definition)
        val inferred = source.declarations.drop(1).map { declaration ->
            val function = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(declaration, kernel,
                checkedCallable = { name -> empty.sir.callSignature.takeIf { name == empty.sir.name } },
                checkedAccessor = { null },
            ))
            kernel.checkDeclaration(function.definition)
            val binding = assertIs<SirValue.Let>(function.sir.returned)
            assertIs<SirValue.Constructor>(binding.initializer).genericArguments.single()
        }
        val nat = LymTerm.Const(CorePrelude.NAT)
        fun sequence(element: LymTerm) = LymTerm.App(LymTerm.Const(list, listOf(level(0))), element)
        val product = LymTerm.App(LymTerm.App(LymTerm.Const(pair, listOf(level(1), level(1))), nat), nat)
        assertEquals(listOf(nat, nat, CorePrelude.intType(), sequence(sequence(nat)), product, sequence(nat)), inferred)
    }

    @Test fun contextualEmptyListWorksInLogicAndWrongElementsAreRejected() {
        val source = parseLogic(SourceFile("Logic.lymx", """
            public ghost fun pack(value: Tag): Product<Sequence<Sequence<Tag>>,Tag> = ([[]], value)
            public fun wrong(good: Tag, bad: Other): Sequence<Tag> = [good, bad]
            public fun untyped(value: Tag): Tag {
                val empty = []
                return value
            }
        """.trimIndent()))
        val kernel = kernel()
        val elaborator = SourceElaborator(source, imports)
        val function = assertIs<DeclarationCandidate.Definition>(elaborator.elaborate(source.declarations[0], kernel, { null }, { null }))
        kernel.checkDeclaration(function.declaration)
        val failure = assertFailsWith<LogicDiagnostic> {
            elaborator.elaborate(source.declarations[1], kernel, { null }, { null })
        }
        assertEquals(2, failure.span.start.line)
        assertContains(failure.message.orEmpty(), "type mismatch")
        val untyped = assertFailsWith<LogicDiagnostic> {
            elaborator.elaborate(source.declarations[2], kernel, { null }, { null })
        }
        assertContains(untyped.message.orEmpty(), "list literal needs an expected List type or a typed element")
    }

    @Test fun aLaterReplyTypeCanConstrainAnEarlierEmptyOperandWithoutReorderingEvaluation() {
        val source = parseLogic(SourceFile("InferredList.lym", """
            public fun <A: Type> keep(prefix: Sequence<A>, value: A): A #total = value
            public fun entry(input: Tag): Tag #nothrow {
                val value = keep([], fetch(input))
                return value
            }
        """.trimIndent()))
        val fetch = LName("workers.fetch")
        val worker = EffectCallSignature(fetch, listOf(tag), tag, LymTerm.Const(fetch),
            LymTerm.Const(LName("lym.program.computation.PublishedCode.owner")))
        val kernel = kernel()
        val elaborator = SourceElaborator(source, imports + ("fetch" to listOf(LogicNameBinding(fetch))))
        val keep = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(source.declarations[0], kernel, { null }, { null }))
        kernel.checkDeclaration(keep.definition)
        val entry = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(source.declarations[1], kernel,
            checkedCallable = { name -> keep.sir.callSignature.takeIf { name == keep.sir.name } },
            checkedAccessor = { null },
            effectCall = { name -> worker.takeIf { name == fetch } },
        ))
        val blocks = entry.sir.blocks
        assertEquals(4, blocks.size)
        val first = assertIs<SirEffectTerminator.Evaluate>(blocks[0].end)
        val empty = assertIs<SirValue.Constructor>(first.value)
        assertEquals(list.child("nil"), empty.name)
        assertEquals(listOf(tag), empty.genericArguments)
        assertEquals(fetch, assertIs<SirEffectTerminator.Invoke>(blocks[1].end).target)
        val call = assertIs<SirValue.Call>(assertIs<SirEffectTerminator.Evaluate>(blocks[2].end).value)
        assertEquals(listOf(tag), call.genericArguments)
        assertEquals(listOf(SirValue.Local(3), SirValue.Local(4)), call.arguments)
    }

    @Test fun effectfulPairFieldsUseTheSameOrderedSlotsInEachValuePosition() {
        val source = parseLogic(SourceFile("OrderedPair.lym", """
            public fun keep(value: Product<Tag,Tag>): Product<Tag,Tag> #total = value
            public fun returned(first: Tag, second: Tag): Product<Tag,Tag> #nothrow =
                (fetchFirst(first), fetchSecond(second))
            public fun initialized(first: Tag, second: Tag): Product<Tag,Tag> #nothrow {
                val value = (fetchFirst(first), fetchSecond(second))
                return value
            }
            public fun applied(first: Tag, second: Tag): Product<Tag,Tag> #nothrow =
                keep((fetchFirst(first), fetchSecond(second)))
        """.trimIndent()))
        val first = LName("workers.first")
        val second = LName("workers.second")
        val owner = LymTerm.Const(LName("lym.program.computation.PublishedCode.owner"))
        val workers = listOf(first, second).associateWith { name ->
            EffectCallSignature(name, listOf(tag), tag, LymTerm.Const(name), owner)
        }
        val kernel = kernel()
        val elaborator = SourceElaborator(source, imports + mapOf(
            "fetchFirst" to listOf(LogicNameBinding(first)),
            "fetchSecond" to listOf(LogicNameBinding(second)),
        ))
        val keep = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(source.declarations.first(), kernel, { null }, { null }))
        kernel.checkDeclaration(keep.definition)
        for ((position, declaration) in source.declarations.drop(1).withIndex()) {
            val entry = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(declaration, kernel,
                checkedCallable = { name -> keep.sir.callSignature.takeIf { name == keep.sir.name } },
                checkedAccessor = { null }, effectCall = workers::get,
            ))
            val ends = entry.sir.blocks.map { it.end }
            assertEquals(3 + position, ends.size)
            val left = assertIs<SirEffectTerminator.Invoke>(ends[0])
            val right = assertIs<SirEffectTerminator.Invoke>(ends[1])
            assertEquals(first, left.target)
            assertEquals(second, right.target)
            assertEquals(listOf(SirValue.Local(2)), left.arguments)
            assertEquals(listOf(SirValue.Local(3)), right.arguments)
            val result = assertIs<SirEffectTerminator.Return>(ends.last()).value
            val pairValue = if (position == 0) result else assertIs<SirEffectTerminator.Evaluate>(ends[2]).value
            val construction = assertIs<SirValue.Constructor>(pairValue)
            assertEquals(pair.child("intro"), construction.name)
            assertEquals(listOf(tag, tag), construction.genericArguments)
            assertEquals(listOf(SirValue.Local(4), SirValue.Local(5)), construction.fields)
            if (position == 1) assertEquals(SirValue.Local(6), result)
            if (position == 2) {
                val call = assertIs<SirValue.Call>(assertIs<SirEffectTerminator.Evaluate>(ends[3]).value)
                assertEquals(keep.sir.name, call.name)
                assertEquals(listOf(SirValue.Local(6)), call.arguments)
                assertEquals(SirValue.Local(7), result)
            }
        }
    }

    private fun kernel(): LymKernel {
        val source = parseLogic(SourceFile("Core.lymx", """
            package lym.core
            universe u, v
            public inductive class Nat: Type {
                case Zero: Nat
                case Succ(pred: Nat): Nat
            }
            public inductive class Int: Type {
                case NonNeg(value: Nat): Int
                case NegSucc(value: Nat): Int
            }
            public inductive class Pair<A: Sort u, B: Sort v>(first: A, second: B): Sort max(1, max(u, v))
            public inductive class List<A: Type u>: Type u {
                case nil: List<A>
                case cons(head: A, tail: List<A>): List<A>
            }
            public inductive class Tag: Type { case mark: Tag }
            public inductive class Other: Type { case mark: Other }
        """.trimIndent()))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source)
        for (declaration in source.declarations) {
            val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkInductive(family.inductive)
        }
        val nat = checkNotNull(kernel.environment.lookupInductive(CorePrelude.NAT))
        kernel.registerNatPrimitives(nat, nat.constructors.single { it.name == CorePrelude.NAT.child("Zero") },
            nat.constructors.single { it.name == CorePrelude.NAT.child("Succ") })
        return kernel
    }
}
