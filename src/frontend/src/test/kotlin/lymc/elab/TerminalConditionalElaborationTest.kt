package lymc.elab

import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.frontend.SourceFile
import lymc.sir.EffectCallSignature
import lymc.sir.ExceptionAncestry
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import lymc.sir.effectTargets
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class TerminalConditionalElaborationTest {
    private val failure = LName("lym.core.Failure")
    private val tag = LymTerm.Const(LName("lym.core.Tag"))
    private val later = LName("workers.later")
    private val selection = "if (flag) { throw left } else { throw right }"

    @Test
    fun catcherSuppliesTheResultTypeOfAnAllThrowingConditional() {
        assertTerminalSelection(elaborate(source(selection)))
    }

    @Test
    fun branchesAndMatchesJoinAnOpenSortResultWithEarlyReturn() {
        val program = parseLogic(SourceFile("OpenSelection.lym", """
            package lym.core
            universe u
            public inductive class Bool: Type { case true: Bool; case false: Bool }
            public fun <A: Sort u> choose(flag: Bool, first: A, second: A): A #nothrow {
                val chosen = if (flag) first else second
                return when (flag) { case true => { return chosen }; case false => second }
            }
        """.trimIndent()))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(program)
        val (bool, choose) = program.declarations
        val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(bool, kernel, { null }, { null }))
        kernel.checkInductive(family.inductive)
        val worker = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(choose, kernel, { null }, { null }))
        assertIs<SirEffectTerminator.Branch>(worker.sir.blocks[0].end)
        val matched = assertIs<SirEffectTerminator.Match>(worker.sir.blocks[1].end)
        assertIs<SirEffectTerminator.FunctionReturn>(
            matched.cases.single { it.constructor == LName("lym.core.Bool.true") }.region.blocks.last().end)
        val result = generateSequence(worker.definition.type) { (it as? LymTerm.Pi)?.codomain }.last()
        val head = generateSequence(result) { (it as? LymTerm.App)?.function }.last()
        assertEquals(listOf(CoreLevel.Param(0)), assertIs<LymTerm.Const>(head).levels)
    }

    @Test
    fun cleanupResumesAnOpenSortResultOrEarlyReturn() {
        val program = parseLogic(SourceFile("OpenCleanup.lym", """
            package lym.core
            universe u
            public inductive class Bool: Type { case true: Bool; case false: Bool }
            public inductive class Unit: Type { case unit: Unit }
            public fun <A: Sort u> choose(flag: Bool, first: A, second: A): A #nothrow {
                return try { if (flag) { return first } else second } finally {}
            }
        """.trimIndent()))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(program)
        val (bool, unit, choose) = program.declarations
        for (declaration in listOf(bool, unit)) {
            val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkInductive(family.inductive)
        }
        val worker = assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(choose, kernel, { null }, { null }))
        val cleanup = assertIs<SirEffectTerminator.Cleanup>(worker.sir.blocks.first().end)
        val conditional = assertIs<SirEffectTerminator.Branch>(cleanup.protected.blocks.first().end)
        assertIs<SirEffectTerminator.FunctionReturn>(conditional.whenTrue.blocks.last().end)
        assertEquals(conditional.joinedType, cleanup.protectedResult)
        assertEquals(LymTerm.Const(LName("lym.core.Unit")), cleanup.cleanupResult)
        assertIs<SirEffectTerminator.Return>(worker.sir.blocks.last().end)
    }

    @Test
    fun allThrowingOperandStillChecksLaterArgumentsWithoutEmittingTheCall() {
        val program = elaborate(source("keep($selection, later(fallback))"))
        val direct = elaborate(source(selection))
        assertTerminalSelection(program)
        assertEquals(emptyList(), effectTargets(program.sir.blocks))
        assertEquals(direct.definition, program.definition)

        val invalid = source("keep($selection, right)")
        val problem = assertFailsWith<LogicDiagnostic> { elaborate(invalid) }
        assertEquals(invalid.text.lastIndexOf("right"), problem.span.start.offset, problem.message)
    }

    private fun assertTerminalSelection(program: DeclarationCandidate.EffectProgram) {
        val blocks = program.sir.blocks
        assertEquals(listOf(null, tag), blocks.map { it.replyType })
        val handle = assertIs<SirEffectTerminator.Handle>(blocks.first().end)
        assertEquals(tag, handle.joinedType)
        val branch = assertIs<SirEffectTerminator.TerminalBranch>(handle.protected.blocks.single().end)
        assertEquals(SirValue.Local(2), branch.guard)
        assertEquals(SirValue.Local(3), assertIs<SirEffectTerminator.Raise>(branch.whenTrue.blocks.single().end).value)
        assertEquals(SirValue.Local(4), assertIs<SirEffectTerminator.Raise>(branch.whenFalse.blocks.single().end).value)
        assertEquals(SirValue.Local(5), assertIs<SirEffectTerminator.Return>(handle.handler.blocks.single().end).value)
        assertEquals(SirValue.Local(6), assertIs<SirEffectTerminator.Return>(blocks.last().end).value)
    }

    private fun source(protected: String) = SourceFile("TerminalConditional.lym", """
        package lym.core
        public inductive class Bool: Type { case true: Bool; case false: Bool }
        public inductive class Failure: Type { case stop: Failure }
        public inductive class Tag: Type { case mark: Tag }
        public fun keep(first: Tag, second: Tag): Tag #total = second
        public fun entry(flag: Bool, left: Failure, right: Failure, fallback: Tag): Tag #nothrow {
            val chosen = try {
                $protected
            } catch { case caught: Failure => fallback }
            return chosen
        }
    """.trimIndent())

    private fun elaborate(input: SourceFile): DeclarationCandidate.EffectProgram {
        val program = parseLogic(input)
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(program, mapOf("later" to listOf(LogicNameBinding(later))))
        val (bool, signal, data, keep, entry) = program.declarations
        for (declaration in listOf(bool, signal, data)) {
            val item = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkInductive(item.inductive)
        }
        val function = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(keep, kernel, { null }, { null }))
        kernel.checkDeclaration(function.definition)
        val owner = LymTerm.Const(LName("lym.program.computation.PublishedCode.owner"))
        val worker = EffectCallSignature(later, listOf(tag), tag, LymTerm.Const(later), owner)
        return assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(entry, kernel,
            checkedCallable = { name -> function.sir.callSignature.takeIf { name == function.sir.name } },
            checkedAccessor = { null }, effectCall = { name -> worker.takeIf { name == later } },
            exceptionClass = { if (it == failure) ExceptionAncestry.EXCEPTION else null },
        ))
    }
}
