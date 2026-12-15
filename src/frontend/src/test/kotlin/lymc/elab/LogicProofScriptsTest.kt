package lymc.elab

import lymc.core.CoreInterfaceEntry
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.lccInductive
import lymc.core.lccTerm
import lymc.core.prop
import lymc.frontend.SourceFile
import lymc.frontend.spanOf
import lymc.signature.preludeName
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LogicProofScriptsTest {
    @Test
    fun branchConsequencesAreSharedAndRebasedOnlyInsideTheirScope() {
        val common = LogicScope().extend("P", prop()).extend("p", bound(0))
        var queries = 0
        val branch = common.extend("q", bound(1)).withFact(bound(0), constructorEquation = true).withDerivedFacts {
            queries++
            listOf(bound(1), bound(0))
        }
        val changed = branch.extend("r", bound(2)).refineFacts(3, mapOf(1 to bound(0)))
        val sibling = common.extend("r", bound(1)).enterProofBlock(branch, spanOf("", 0, 0, "Other.lymx"))
        assertEquals(listOf(bound(1)), changed.constructorEquations().toList())
        assertTrue(sibling.constructorEquations().none())
        assertTrue(branch.leaveValueBlock(common).localFacts().none())
        assertEquals(0, queries)
        assertEquals(listOf(bound(1)), sibling.localFacts().toList())
        assertEquals(listOf(bound(1), bound(0), bound(1)), changed.localFacts().toList())
        assertEquals(listOf(bound(0), bound(1), bound(0)), branch.localFacts().toList())
        assertEquals(1, queries)
    }

    @Test
    fun leavingADeepValueBlockRestoresShadowedNamesWithoutLosingReplySlots() {
        val root = LogicScope().extend("x", prop(), isContext = true)
        var branch = root.withAlias("other", root.valueAt(0))
        repeat(128) { branch = branch.extend("v$it", prop()) }
        branch = branch.extend("x", prop(), isGhost = true)
        assertTrue(branch.isGhostLocal("x"))
        assertTrue(branch.localPosition(checkNotNull(branch.local("x"))) == 129)
        assertTrue(branch.localPosition(checkNotNull(branch.local("other"))) == 0)
        val restored = branch.leaveValueBlock(root)
        assertTrue(restored.context === branch.context)
        assertTrue(restored.bindings.size == 130)
        assertTrue(restored.localPosition(checkNotNull(restored.local("x"))) == 0)
        assertTrue(restored.visibleContextPositions().single() == 0)
        assertNull(restored.local("other"))
        assertNull(restored.local("v127"))
        assertTrue(branch.isGhostLocal("x"))
        assertTrue(root.bindings.size == 1)
    }

    @Test
    fun returningFromATailRestoresTheSelectedGoalsVisibility() {
        val root = LogicScope().extend("shared", prop())
        val captured = root.extend("first", prop()).hideBindings(listOf(0))
        val selected = root.extend("second", prop())
        val entered = selected.enterProofBlock(captured, spanOf("", 0, 0, "Tail.lymx"))

        assertNull(entered.local("shared"))
        assertTrue(entered.localEvidence().any { it == selected.local("shared") })
        assertNotNull(entered.proofNamesFrom(selected).local("shared"))
    }

    @Test
    fun firstRollsBackFailedBindingsAndContinuesFromTheChosenGoal() {
        val source = """
            public theorem keep(P: Prop): P -> P by proof {
                @first() {
                    @try() { @intro(discarded) @assumption(missing) }
                    @try() { @intro(kept) }
                }
                @sequence() { @exact(kept) }
            }
        """
        checkProof(source)
        val leaked = assertFailsWith<LogicDiagnostic> { checkProof(source.replace("@exact(kept)", "@exact(discarded)")) }
        assertContains(leaked.message.orEmpty(), "unknown logical name 'discarded'")
        checkProof("""
            public theorem keep(A: Type, a: A, b: A, equal: a == b): a == b by proof {
                @first() {
                    @try() { @exact(refl) }
                    @try() { @assumption(equal) }
                }
            }
        """, equalityKernel())
    }

    @Test
    fun logicalLocalAliasesRetainTheDefinitionUsedByDependentEvidence() {
        val source = """
            public theorem keep(T: Type, P: T -> Prop, value: T, other: T, evidence: P(value)): P(value) by proof {
                @exact({
                    val selected = value
                    val checked: P(selected) = evidence
                    checked
                })
            }
        """
        checkProof(source)
        assertFailsWith<LogicDiagnostic> { checkProof(source.replace("selected = value", "selected = other")) }
    }

    @Test
    fun haveChecksEvidenceBeforeBindingAndKeepsNestedFactsLocal() {
        val source = """
            public theorem keep(P: Prop, Q: Prop, fact: P): P by proof {
                @have(fact, P) {
                    @have(inner, P) { @exact(fact) }
                    @exact(inner)
                }
                @exact(fact)
            }
        """
        checkProof(source)

        val escaped = assertFailsWith<LogicDiagnostic> { checkProof(source.replace("    @exact(fact)\n", "    @exact(inner)\n")) }
        assertContains(escaped.message.orEmpty(), "unknown logical name 'inner'")

        val invalid = assertFailsWith<LogicDiagnostic> {
            checkProof(source.replace("@have(inner, P) { @exact(fact) }", "@have(inner, Q) { @exact(fact) }"))
        }
        assertContains(invalid.message.orEmpty(), "type mismatch")
    }

    @Test
    fun contradictionActionsEliminateCheckedEvidenceOfFalse() {
        val imports = mapOf("False" to listOf(LogicNameBinding(CorePrelude.FALSE_PROP)))
        fun check(source: String) {
            val kernel = LymKernel.create().apply {
                checkInductive(lccInductive(CorePrelude.FALSE_PROP.value, prop()) {})
            }
            checkProof(source, kernel, imports)
        }
        val local = """
            public theorem absurd(P: Prop, Q: Prop, positive: P, negative: P -> False): Q by proof {
                @contradiction()
            }
        """
        check(local)
        check(local.replace("@contradiction()", "@exfalso(negative(positive))"))
        check(local.replace("@contradiction()", "@unreachable() { @exact(negative(positive)) }"))
        check(local.replace("negative: P -> False", "negative: False"))

        val unmatched = assertFailsWith<LogicDiagnostic> { check(local.replace("negative: P", "negative: Q")) }
        assertContains(unmatched.message.orEmpty(), "could not find local evidence of False")
        assertFailsWith<LogicDiagnostic> { check(local.replace("@contradiction()", "@exfalso(positive)")) }
    }

    @Test
    fun aGhostCallChecksDependentPremisesInOrder() {
        val source = """
            public ghost fun guarded(P: Prop, valid: (h: P) -> Prop): P
                #requires { premise: P }
                #requires { next: valid(premise) }
            by proof { @exact(premise) }

            public theorem applyGuarded(P: Prop, valid: (h: P) -> Prop, passed: P, ok: valid(passed)): P by proof {
                @exact(guarded(P, valid) using (premise = passed))
            }
        """.trimIndent()

        fun check(text: String) {
            val program = parseLogic(SourceFile("Guarded.lym", text))
            val kernel = LymKernel.create()
            val elaborator = SourceElaborator(program)
            val candidate = elaborator.elaborate(program.declarations.first(), kernel, { null }, { null })
            val definition = assertIs<DeclarationCandidate.Definition>(candidate)
            val signature = assertNotNull(definition.callSignature)
            assertTrue(signature.requirements.all { it.isStatic })
            kernel.checkDeclaration(definition.declaration)
            val proof = elaborator.elaborate(program.declarations.last(), kernel,
                { name -> signature.takeIf { name == definition.declaration.name } }, { null })
            val declaration = assertIs<DeclarationCandidate.Theorem>(proof).declaration
            kernel.checkTheorem(declaration.name, declaration.type, checkNotNull(declaration.value), declaration.universeParameters)
        }

        check(source)
        val missing = assertFailsWith<LogicDiagnostic> { check(source.replace(", ok: valid(passed)", "")) }
        assertContains(missing.message.orEmpty(), "missing static evidence for precondition 'next'")
    }

    @Test
    fun calcChecksTheAuthoredStepsInTheSharedGoalState() {
        val source = """
            public theorem chain(A: Type, a: A, b: A, c: A, ab: a == b, bc: b == c): a == c by proof {
                @calc(A, a, b, c)
                @onGoal(2) { @exact(bc) }
                @exact(ab)
            }
        """
        checkProof(source, equalityKernel())
        val wrongEndpoint = assertFailsWith<LogicDiagnostic> {
            checkProof(source.replace("@calc(A, a, b, c)", "@calc(A, a, b, b)"), equalityKernel())
        }
        assertContains(wrongEndpoint.message.orEmpty(), "@calc last endpoint")
        val wrongLink = assertFailsWith<LogicDiagnostic> {
            checkProof(source.replace("@exact(bc)", "@exact(ab)"), equalityKernel())
        }
        assertContains(wrongLink.message.orEmpty(), "type mismatch")
        val incomplete = assertFailsWith<LogicDiagnostic> {
            checkProof(source.replace("@calc(A, a, b, c)", "@calc(A, a)"), equalityKernel())
        }
        assertContains(incomplete.message.orEmpty(), "@calc expects a carrier and at least two endpoints")

        checkProof("""
            public theorem single(A: Type, a: A, b: A, ab: a == b): a == b by proof {
                @calc(A, a, b)
                @exact(ab)
            }
        """, equalityKernel())
    }

    @Test
    fun aFailedAlternativeDoesNotKeepItsSubgoalsOrChangeTheSelectedPosition() {
        val source = """
            public theorem blocked(first: false == false, second: true == false): false == false by proof { @exact(refl) }
            public theorem accepted(first: false == false, second: true == true): false == false by proof { @exact(refl) }
            public theorem composed(answer: true == true): false == false by proof {
                @first() {
                    @try() { @apply(blocked) @exact(refl) @solve() }
                    @try() { @apply(accepted) @onGoal(2) { @solve() } @exact(refl) }
                }
            }
        """
        checkProof(source, booleanEqualityKernel())
        val missing = assertFailsWith<LogicDiagnostic> {
            checkProof(source.replace("@onGoal(2)", "@onGoal(3)"), booleanEqualityKernel())
        }
        assertContains(missing.message.orEmpty(), "no subgoal at position 3")
    }

    @Test
    fun solverIgnoresIrrelevantRuleHeadsAndUsesAvailableLocalEvidence() {
        val otherRules = List(32) { "other$it" }
        val declarations = otherRules.joinToString("\n") { name ->
            "public theorem $name(): true == true by proof { @exact(refl) }"
        }
        checkProof("""
            $declarations
            public theorem used(): false == false by proof { @exact(refl) }
            public theorem selected(): false == false by proof { @solve(${(otherRules + "used").joinToString()}) }
        """, booleanEqualityKernel())
        val local = "public theorem reuse(P: Prop, evidence: P): P by proof { @solve() }"
        checkProof(local)
        assertFailsWith<LogicDiagnostic> { checkProof(local.replace("@solve()", "@solve(unavailable)")) }
    }

    @Test
    fun simplificationRequiresAVisibleIffReflexivitySignature() {
        val refl = preludeName("lym.logic.iffRefl")
        val type = lccTerm { pi("P", prop) { const(iff)("P".v, "P".v) } }
        val source = "public theorem same(P: Prop): Iff(P, P) by proof { @simp() }"
        val imports = mapOf("Iff" to listOf(LogicNameBinding(iff)), "iffRefl" to listOf(LogicNameBinding(refl)))
        for (theorem in listOf(true, false)) {
            val kernel = LymKernel.create()
            kernel.installIffHelper(refl, type, theorem)
            val hidden = assertFailsWith<LogicDiagnostic> { checkProof(source, kernel, imports - "iffRefl") }
            assertContains(hidden.message.orEmpty(), "requires checked logical support")
            checkProof(source, kernel, imports)
        }
    }

    @Test
    fun aPublishedRefutationSuppliesTheFalseBranchFact() {
        val kernel = booleanEqualityKernel()
        kernel.checkInductive(lccInductive(CorePrelude.FALSE_PROP.value, prop()) {})
        val bool = CorePrelude.boolType()
        val flag = LymTerm.Const(falseConstructor)
        val test = CorePrelude.eqType(bool, flag, LymTerm.Const(trueConstructor))
        val refutation = lccTerm {
            pi("P", prop) { pi("same", const(iff)(test, "P".v)) { pi("yes", "P".v) { CorePrelude.falseType() } } }
        }
        kernel.installIffHelper(boolFalseRefutation, refutation, theorem = true)
        val scope = LogicScope().extend("P", prop()).extend("same", lccTerm { const(iff)(test, bound(0)) }).withFact(bound(0))
        val branch = scope.withBooleanConsequences(kernel.typeQueries(), CorePrelude.eqRefl(bool, flag))
        kernel.checkTerm(branch.context, branch.localFacts().first(), LymTerm.Pi(bound(1), CorePrelude.falseType()))
    }

    private val iff = LName("lym.logic.Iff")

    private fun LymKernel.installIffHelper(name: LName, type: LymTerm, theorem: Boolean) {
        val relation = lccTerm { pi("P", prop) { pi("Q", prop) { prop } } }
        installPinnedCoreInterface(listOf(
            CoreInterfaceEntry.Signature(iff, relation, emptyList(), false, emptySet()),
            CoreInterfaceEntry.Signature(name, type, emptyList(), theorem, emptySet()),
        ))
    }

    private fun equalityKernel() = LymKernel.create().apply {
        val signature = lccTerm { pi("A", sort(universe(0))) { pi("x", "A".v) { pi("y", "A".v) { prop } } } }
        checkInductive(lccInductive(CorePrelude.EQ.value, signature, parameterCount = 1, universeParameters = listOf(0)) {
            constructor(CorePrelude.EQ_REFL.value,
                pi("A", sort(universe(0))) { pi("x", "A".v) { eq("A".v, "x".v, "x".v, universe(0)) } })
        })
    }

    private fun booleanEqualityKernel() = equalityKernel().apply {
        checkInductive(lccInductive(CorePrelude.BOOL.value, lccTerm { type(0) }) {
            constructor(CorePrelude.BOOL.child("true").value, CorePrelude.boolType())
            constructor(CorePrelude.BOOL.child("false").value, CorePrelude.boolType())
        })
    }

    private fun checkProof(
        source: String, kernel: LymKernel = LymKernel.create(), imports: Map<String, List<LogicNameBinding>> = emptyMap(),
    ) {
        val program = parseLogic(SourceFile("Have.lymx", source.trimIndent()))
        val elaborator = SourceElaborator(program, imports)
        for (sourceDeclaration in program.declarations) {
            val candidate = elaborator.elaborate(sourceDeclaration, kernel, { null }, { null })
            val declaration = assertIs<DeclarationCandidate.Theorem>(candidate).declaration
            kernel.checkTheorem(declaration.name, declaration.type, checkNotNull(declaration.value), declaration.universeParameters)
        }
    }
}
