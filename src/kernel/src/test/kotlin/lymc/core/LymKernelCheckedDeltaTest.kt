package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertFalse
import kotlin.test.assertFailsWith
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LymKernelCheckedDeltaTest {
    @Test fun sourceImplementationOnlyReopensItsCheckedReachableDefinitionsOnAFork() {
        val helper = LName("source.helper")
        val caller = LName("source.caller")
        val unrelated = LName("source.unrelated")
        val imported = LName("dependency.hidden")
        val bool = CorePrelude.boolType()
        val yes = CorePrelude.trueValue()
        fun source(): LymKernel = kernelWithTestData().also { kernel ->
            kernel.checkDeclaration(UncheckedDeclaration(imported, bool, yes))
            kernel.checkDeclaration(UncheckedDeclaration(unrelated, bool, yes))
            kernel.checkDeclaration(UncheckedDeclaration(helper, bool, LymTerm.Const(imported)))
            kernel.checkDeclaration(UncheckedDeclaration(caller, bool, LymTerm.Const(helper)))
            kernel.finishModule(listOf(caller, helper, unrelated, imported), emptyList(), emptySequence())
        }
        val kernel = source()
        val implementation = kernel.sourceCoreImplementation(caller) { it in setOf(caller, helper, unrelated) }
        assertEquals(setOf(caller, helper), implementation.declarations.keys)
        assertTrue(imported in implementation.externalReferences)
        val queries = kernel.typeQueries().implementationQueries(implementation)
        assertEquals(LymTerm.Const(imported), queries.whnf(CoreContext.empty, LymTerm.Const(caller)))
        assertEquals(LymTerm.Const(unrelated), queries.whnf(CoreContext.empty, LymTerm.Const(unrelated)))
        assertFalse(kernel.hasVisibleEquation(caller))
        assertFalse(kernel.hasVisibleEquation(helper))
        assertFailsWith<CoreKernelException> { source().typeQueries().implementationQueries(implementation) }
        assertFailsWith<CoreKernelException> { kernel.sourceCoreImplementation(imported) { it != imported } }
    }

    @Test fun deltaCountsSharedLeavesOnceAcrossTypeAndBody() {
        val kernel = kernelWithTestData()
        val name = LName("delta.identity")
        val bool = CorePrelude.boolType()
        val type = LymTerm.Pi(bool, bool)
        val body = LymTerm.Lam(bool, LymTerm.BVar(0))
        kernel.checkDeclaration(UncheckedDeclaration(name, type, body))
        assertEquals(setOf(CorePrelude.BOOL), termDependencies(type, body))
        assertNull(CheckedEnvironmentDelta.capture(kernel.environment, setOf(name), termNodeLimit = 3))
        assertEquals(4L, CheckedEnvironmentDelta.capture(kernel.environment, setOf(name), termNodeLimit = 4)?.termNodes)
    }

    @Test fun scopeIndependentHeadsSurviveSealingAndNewObservers() {
        val kernel = kernelWithTestData()
        val hidden = LName("delta.hidden")
        val exported = LName("delta.exported")
        val bool = CorePrelude.boolType()
        val yes = CorePrelude.trueValue()
        for (name in listOf(hidden, exported)) kernel.checkDeclaration(UncheckedDeclaration(name, bool, yes))
        fun local() = LymTerm.Let(bool, yes, LymTerm.BVar(0))
        val stable = local()
        val privateHead = LymTerm.Const(hidden)
        val publicHead = LymTerm.Const(exported)
        for (term in listOf(stable, privateHead, publicHead)) assertEquals(yes, kernel.whnfChecked(term))
        kernel.finishModule(listOf(hidden), listOf(exported), emptySequence())
        assertEquals(privateHead, kernel.whnfChecked(privateHead))
        repeat(2) {
            val reads = mutableSetOf<LName>()
            kernel.observeUnfoldings(reads::add) {
                kernel.withSpeculativeNormalizationLimit(100, 1) {
                    assertEquals(yes, kernel.whnfChecked(stable))
                    assertFailsWith<CoreTransformBudgetExceeded> { kernel.whnfChecked(local()) }
                }
                assertEquals(yes, kernel.whnfChecked(publicHead))
                assertFalse(kernel.isDefEq(CoreContext.empty, privateHead, yes))
            }
            assertEquals(setOf(exported), reads)
        }
    }

    @Test fun nestedObserversAndTheirForksReportReadsOnlyDuringTheirLifetimes() {
        val kernel = kernelWithTestData()
        val names = List(3) { LName("delta.read$it") }
        for (name in names) kernel.checkDeclaration(UncheckedDeclaration(name, CorePrelude.boolType(), CorePrelude.trueValue()))
        kernel.finishModule(emptyList(), names.take(2), emptySequence())
        val outer = mutableSetOf<LName>()
        val inner = mutableSetOf<LName>()
        lateinit var fork: LymKernel
        kernel.observeUnfoldings(outer::add) {
            kernel.observeUnfoldings(inner::add, allDefinitions = true) {
                fork = kernel.copy()
                fork.whnfChecked(LymTerm.Const(names[0]))
                fork.whnfChecked(LymTerm.Const(names[2]))
            }
            fork.whnfChecked(LymTerm.Const(names[1]))
        }
        fork.whnfChecked(LymTerm.Const(names[2]))
        assertEquals(names.take(2).toSet(), outer)
        assertEquals(setOf(names[0], names[2]), inner)
    }

    @Test fun newlyExportedEquationsAreReportedEvenWhenTheOriginalQueryWasCached() {
        val name = LName("delta.published")
        val kernel = kernelWithTestData()
        val yes = CorePrelude.trueValue()
        kernel.checkDeclaration(UncheckedDeclaration(name, CorePrelude.boolType(), yes))
        val term = LymTerm.Const(name)
        val reads = mutableSetOf<LName>()
        kernel.observeUnfoldings(reads::add) {
            assertEquals(yes, kernel.whnfChecked(term))
            assertTrue(reads.isEmpty())
            kernel.finishModule(emptyList(), listOf(name), emptySequence())
            assertEquals(yes, kernel.whnfChecked(term))
        }
        assertEquals(setOf(name), reads)
    }

    @Test fun replayReopensOnlyTheTheoremsOriginalScope() {
        val kernel = kernelWithTestData()
        val name = LName("delta.private")
        val theorem = LName("delta.originalProof")
        val bool = CorePrelude.boolType()
        val yes = CorePrelude.trueValue()
        val hidden = LymTerm.Const(name)
        val level = CoreLevel.Fixed(1)
        val goal = CorePrelude.eqType(bool, hidden, yes, level)
        val proof = CorePrelude.eqRefl(bool, yes, level)
        kernel.checkDeclaration(UncheckedDeclaration(name, bool, yes))
        kernel.checkTheorem(theorem, goal, proof)
        kernel.finishModule(listOf(name), emptyList(), sequenceOf(theorem))
        assertEquals(hidden, kernel.whnfChecked(hidden))
        kernel.replayTheorem(checkNotNull(kernel.environment.lookup(theorem)), proof)
        assertEquals(hidden, kernel.whnfChecked(hidden))
        assertFailsWith<CoreKernelException> { kernel.checkTerm(CoreContext.empty, proof, goal) }
    }

    @Test fun sourceReadTrackingKeepsSealedBodiesClosedAndDistinguishesGeneratedEquations() {
        val sealed = LName("observed.function")
        val exported = LName("observed.equation")
        val generated = LName("observed.worker")
        val names = setOf(sealed, exported, generated)
        val kernel = kernelWithTestData()
        for (name in names) kernel.checkDeclaration(UncheckedDeclaration(name, CorePrelude.boolType(), CorePrelude.trueValue()))
        kernel.finishModule(listOf(sealed), listOf(exported), emptySequence())
        fun observed(all: Boolean): Set<LName> {
            val read = mutableSetOf<LName>()
            kernel.observeUnfoldings({ read.add(it) }, all) {
                assertNull(kernel.visibleDefinition(sealed))
                assertTrue(kernel.visibleDefinition(generated) != null)
                assertTrue(kernel.isDefEq(CoreContext.empty, LymTerm.Const(exported), CorePrelude.trueValue()))
            }
            return read.intersect(names)
        }
        assertEquals(setOf(exported), observed(false))
        assertEquals(setOf(exported, generated), observed(true))
    }


    @Test fun checkingOneProofAllowsReuseOnlyWithItsOriginalDependencies() {
        val name = LName("delta.value")
        val proof = LName("delta.checked")
        val original = kernelWithTestData().apply {
            checkDeclaration(UncheckedDeclaration(name, CorePrelude.boolType(), CorePrelude.trueValue()))
        }
        val checked = original.copy().apply {
            checkDeclaration(UncheckedDeclaration(proof, CorePrelude.boolType(), LymTerm.Const(name)))
        }
        val delta = checkNotNull(CheckedEnvironmentDelta.capture(checked.environment, setOf(proof)))
        val same = original.copy()
        assertTrue(same.installCheckedDelta(delta))
        assertSame(checked.environment.lookup(proof), same.environment.lookup(proof))
        val distinct = kernelWithTestData().apply {
            checkDeclaration(UncheckedDeclaration(name, CorePrelude.boolType(), CorePrelude.falseValue()))
        }
        val before = distinct.environment
        assertFalse(distinct.installCheckedDelta(delta))
        assertSame(before, distinct.environment)
    }
    @Test fun aRestrictedDeltaMustBeClosedUnderItsOwnConstants() {
        val name = LName("delta.data")
        val result = LName("delta.result")
        val base = kernelWithTestData()
        val checked = base.copy().apply {
            checkDeclaration(UncheckedDeclaration(name, CorePrelude.boolType(), CorePrelude.trueValue()))
            checkDeclaration(UncheckedDeclaration(result, CorePrelude.boolType(), LymTerm.Const(name)))
        }
        val delta = checkNotNull(CheckedEnvironmentDelta.capture(checked.environment, setOf(name, result)))
        val before = base.environment
        assertFalse(base.installCheckedDelta(delta, setOf(result)))
        assertSame(before, base.environment)
        assertTrue(base.installCheckedDelta(delta, setOf(name)))
    }

}
