package lymc.elab

import java.math.BigInteger
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.frontend.SourceFile
import lymc.sir.EffectCallSignature
import lymc.sir.SirEffectTerminator
import lymc.sir.SirFunction
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class OperatorElaborationTest {
    @Test
    fun operatorSelectionKeepsTheCheckedCalleeAndSourceOperandOrder() {
        val source = parseLogic(SourceFile("Operators.lymx", """
            public inductive class Tag: Type { case mark: Tag }
            public inductive class Other: Type { case mark: Other }
            public operator("⋆", infixl, 70) fun select(left: Tag, right: Tag): Tag = right
            public operator("⋆", infixl, 70) fun other(left: Other, right: Other): Other = left
            public fun choose(left: Tag, right: Tag): Tag = left ⋆ right
        """.trimIndent()))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source)
        val programs = mutableMapOf<LName, SirFunction>()
        for (declaration in source.declarations) {
            when (val item = elaborator.elaborate(declaration, kernel, { programs[it]?.callSignature }, { null })) {
                is DeclarationCandidate.Inductive -> kernel.checkInductive(item.inductive)
                is DeclarationCandidate.Program -> {
                    kernel.checkDeclaration(item.definition)
                    programs[item.sir.name] = item.sir
                }
                else -> error("unexpected declaration in operator test")
            }
        }
        val call = assertIs<SirValue.Call>(programs.getValue(programs.keys.callableName("choose")).returned)
        assertEquals(LName("select"), call.name)
        assertEquals(listOf(SirValue.Local(0), SirValue.Local(1)), call.arguments)
    }

    @Test
    fun onlyTheSelectedOperatorConsumesTheActualEffectRepliesInSourceOrder() {
        val source = parseLogic(SourceFile("EffectOperators.lym", """
            public inductive class Tag: Type { case mark: Tag }
            public inductive class Other: Type { case mark: Other }
            public operator("⋆", infixl, 70) fun other(left: Tag, right: Other): Tag #total = left
            public operator("⋆", infixl, 70) fun select(left: Tag, right: Tag): Tag #total = right
            public fun choose(first: Tag, second: Tag): Tag #nothrow = fetchLeft(first) ⋆ fetchRight(second)
        """.trimIndent()))
        val tag = LymTerm.Const(LName("Tag"))
        val left = LName("workers.left")
        val right = LName("workers.right")
        val owner = LymTerm.Const(LName("lym.program.computation.PublishedCode.owner"))
        val workers = listOf(left, right).associateWith { name ->
            EffectCallSignature(name, listOf(tag), tag, LymTerm.Const(name), owner)
        }
        val imports = mapOf("fetchLeft" to listOf(LogicNameBinding(left)), "fetchRight" to listOf(LogicNameBinding(right)))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source, imports)
        val programs = mutableMapOf<LName, SirFunction>()
        val checkedCallable = { name: LName -> programs[name]?.callSignature }
        for (declaration in source.declarations.dropLast(1)) {
            when (val item = elaborator.elaborate(declaration, kernel, checkedCallable, { null })) {
                is DeclarationCandidate.Inductive -> kernel.checkInductive(item.inductive)
                is DeclarationCandidate.Program -> {
                    kernel.checkDeclaration(item.definition)
                    programs[item.sir.name] = item.sir
                }
                else -> error("unexpected declaration in operator test")
            }
        }
        val entry = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(source.declarations.last(), kernel,
            checkedCallable = checkedCallable, checkedAccessor = { null }, effectCall = workers::get,
        ))
        val blocks = entry.sir.blocks
        assertEquals(4, blocks.size)
        assertEquals(listOf(null, tag, tag, tag), blocks.map { it.replyType })
        val first = assertIs<SirEffectTerminator.Invoke>(blocks[0].end)
        val second = assertIs<SirEffectTerminator.Invoke>(blocks[1].end)
        val evaluation = assertIs<SirEffectTerminator.Evaluate>(blocks[2].end)
        assertEquals(listOf(left, right), listOf(first.target, second.target))
        assertEquals(listOf(1, 2, 3), listOf(first.next.target, second.next.target, evaluation.next.target))
        assertEquals(listOf(SirValue.Local(2)), first.arguments)
        assertEquals(listOf(SirValue.Local(3)), second.arguments)
        val call = assertIs<SirValue.Call>(evaluation.value)
        assertEquals(LName("select"), call.name)
        assertEquals(listOf(SirValue.Local(4), SirValue.Local(5)), call.arguments)
        assertEquals(SirValue.Local(6), assertIs<SirEffectTerminator.Return>(blocks[3].end).value)
    }

    @Test
    fun operatorLiteralUsesThePeerReplyTypeInAnUnannotatedBinding() {
        val source = parseLogic(SourceFile("LiteralOperator.lym", """
            package lym.core
            public inductive class Nat: Type {
                case Zero: Nat
                case Succ(pred: Nat): Nat
            }
            public operator("+", infixl) fun select(left: Nat, right: Nat): Nat #total = right
            public fun choose(input: Nat): Nat #nothrow {
                val result = fetch(input) + 1
                return result
            }
        """.trimIndent()))
        val (family, operator, entry) = source.declarations
        val fetch = LName("workers.fetch")
        val nat = LymTerm.Const(CorePrelude.NAT)
        val signature = EffectCallSignature(fetch, listOf(nat), nat, LymTerm.Const(fetch),
            LymTerm.Const(LName("lym.program.computation.PublishedCode.owner")))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source, mapOf("fetch" to listOf(LogicNameBinding(fetch))))
        val checkedFamily = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(family, kernel, { null }, { null }))
        kernel.checkInductive(checkedFamily.inductive)
        val checkedNat = checkNotNull(kernel.environment.lookupInductive(CorePrelude.NAT))
        kernel.registerNatPrimitives(checkedNat, checkedNat.constructors.single { it.name == CorePrelude.NAT.child("Zero") },
            checkedNat.constructors.single { it.name == CorePrelude.NAT.child("Succ") })
        val select = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(operator, kernel, { null }, { null }))
        kernel.checkDeclaration(select.definition)
        val use = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(entry, kernel,
            checkedCallable = { select.sir.callSignature.takeIf { _ -> it == select.sir.name } },
            checkedAccessor = { null }, effectCall = { signature.takeIf { _ -> it == fetch } },
        ))
        val blocks = use.sir.blocks
        assertEquals(3, blocks.size)
        assertEquals(fetch, assertIs<SirEffectTerminator.Invoke>(blocks[0].end).target)
        val call = assertIs<SirValue.Call>(assertIs<SirEffectTerminator.Evaluate>(blocks[1].end).value)
        assertEquals(select.sir.name, call.name)
        assertEquals(listOf(SirValue.Local(3), SirValue.Natural(BigInteger.ONE)), call.arguments)
    }
}
