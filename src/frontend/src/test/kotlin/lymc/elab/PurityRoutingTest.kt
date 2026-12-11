package lymc.elab

import lymc.core.LymKernel
import lymc.frontend.SourceFile
import lymc.frontend.ast.Decl
import lymc.frontend.ast.FunDecl
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PurityRoutingTest {
    @Test
    fun purityAloneKeepsTheEffectWorker() {
        val source = parseLogic(SourceFile("Purity.lym", """
            public inductive class Tag: Type { case mark: Tag }
            public fun identity(value: Tag): Tag #pure = value
            public fun totalIdentity(value: Tag): Tag #pure #terminating #nothrow = value
            public fun terminatingIdentity(value: Tag): Tag #pure #terminating = value
        """.trimIndent()))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source)
        fun elaborate(declaration: Decl) = elaborator.elaborate(declaration, kernel, { null }, { null })

        val (tag, pure, total, terminating) = source.declarations
        kernel.checkInductive(assertIs<DeclarationCandidate.Inductive>(elaborate(tag)).inductive)

        assertTrue(assertIs<FunDecl>(pure).usesEffectWorker)
        val worker = assertIs<DeclarationCandidate.EffectProgram>(elaborate(pure))
        assertTrue(worker.sir.pure)
        assertFalse(worker.noThrow)
        assertNull(worker.access)

        assertFalse(assertIs<FunDecl>(total).usesEffectWorker)
        assertIs<DeclarationCandidate.Program>(elaborate(total))

        assertTrue(assertIs<FunDecl>(terminating).usesEffectWorker)
        val terminatingWorker = assertIs<DeclarationCandidate.EffectProgram>(elaborate(terminating))
        assertTrue(terminatingWorker.sir.pure)
        assertTrue(terminatingWorker.terminating)
        assertFalse(terminatingWorker.noThrow)
    }
}
