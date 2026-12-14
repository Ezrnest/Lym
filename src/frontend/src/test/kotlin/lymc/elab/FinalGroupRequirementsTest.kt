package lymc.elab

import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.frontend.SourceFile
import lymc.signature.CallableSignature
import lymc.sir.SirValue

class FinalGroupRequirementsTest {
    private class Fixture {
        private val source = parseLogic(SourceFile("Final.lym", """
            package lym.core
            universe u
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A, value, value>
            }
            public inductive class Tag: Type { case one: Tag; case two: Tag }
            public fun pick(a: Tag)(ignored: Tag)(b: Tag, c: Tag): Tag #total
                #requires static { same: a == b }
                #ensures { result == b } by proof { @exact(same) }
            {
                val checked = check { a == b } by proof { @exact(same) }
                return a
            }
            public fun automatic(x: Tag): Tag #total = pick(x)(x)(x, x)
            public fun staged(x: Tag, y: Tag): Tag #total #requires static { given: x == y } {
                val partial = pick(x)
                val finalStep = partial(x)
                return finalStep(y, x) using (same = given)
            }
            public ghost fun logical(x: Tag, y: Tag, h: x == y): Tag =
                pick(x)(x)(y, x) using (same = h)
            public fun missing(x: Tag, y: Tag): Tag #total = pick(x)(x)(y, x)
            public fun missingAlias(x: Tag, y: Tag): Tag #total {
                val partial = pick(x)(x)
                return partial(y, x)
            }
            public fun invalid(x: Tag, y: Tag, h: x == x): Tag #total =
                pick(x)(x)(y, x) using (same = h)
            public fun early(x: Tag, h: x == x): Tag #total =
                (pick(x)(x) using (same = h))(x, x)
            public fun erased(x: Tag): Tag #total {
                val raw: (Tag, Tag) -> Tag = pick(x)(x)
                return raw(x, x)
            }
        """.trimIndent()))
        val kernel = LymKernel.create()
        private val elaborator = SourceElaborator(source)
        private val signatures = mutableMapOf<LName, CallableSignature>()
        fun elaborate(index: Int) = elaborator.elaborate(source.declarations[index], kernel, signatures::get, { null })
        fun program(index: Int): DeclarationCandidate.Program {
            val item = assertIs<DeclarationCandidate.Program>(elaborate(index))
            kernel.checkDeclaration(item.definition)
            signatures[item.definition.name] = item.sir.callSignature
            return item
        }
        init {
            for (index in 0..1) kernel.checkInductive(assertIs<DeclarationCandidate.Inductive>(elaborate(index)).inductive)
        }
        val pick = program(2)
    }

    @Test fun evidenceIsAnErasedOperandOfTheFinalApplicationAndItsCertificate() {
        val fixture = Fixture()
        val pick = fixture.pick
        assertTrue(pick.sir.callSignature.requirements.isEmpty())
        val partial = assertIs<SirValue.Lambda>(pick.sir.returned)
        assertEquals(1, partial.binders.size)
        assertEquals(3, assertIs<SirValue.Lambda>(partial.body).binders.size)
        val certificate = checkNotNull(pick.certificate)
        fixture.kernel.checkDeclaration(certificate)
        val result = assertIs<LymTerm.Let>(assertIs<LymTerm.Pi>(certificate.type).codomain)
        var post = result.body
        repeat(4) { post = assertIs<LymTerm.Pi>(post).codomain }
        assertIs<LymTerm.App>(post)

        val direct = assertIs<SirValue.Apply>(fixture.program(3).sir.returned)
        assertEquals(3, direct.arguments.size)
        assertIs<SirValue.Proof>(direct.arguments.last())
        val staged = assertIs<SirValue.Let>(fixture.program(4).sir.returned)
        val finalStep = assertIs<SirValue.Let>(staged.body)
        assertIs<SirValue.Proof>(assertIs<SirValue.Apply>(finalStep.body).arguments.last())
        fixture.kernel.checkDeclaration(assertIs<DeclarationCandidate.Definition>(fixture.elaborate(5)).declaration)
    }

    @Test fun partialApplicationsCannotDropOrDischargeTheLastPremiseEarly() {
        val fixture = Fixture()
        for (index in 6..7) {
            val failure = assertFailsWith<LogicDiagnostic> { fixture.elaborate(index) }
            assertContains(failure.message.orEmpty(), "missing static evidence for precondition 'same'")
        }
        for (index in 8..10) assertFailsWith<LogicDiagnostic> { fixture.elaborate(index) }
    }
}
