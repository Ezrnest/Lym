package lymc.core

import java.math.BigInteger
import kotlin.test.*

class KernelDeclarationExtensionTest {
    @Test fun diagnosticTermsBoundSharedTreesAndKeepSmallTypeErrorsReadable() {
        var goal: LymTerm = LymTerm.Const(LName("P"))
        repeat(100) { goal = LymTerm.Pi(null, goal, goal) }
        val preview = goal.renderDiagnostic()
        assertTrue(preview.startsWith("(Pi _ : "))
        assertTrue(preview.length <= 1024)
        assertContains(preview, "…")
        val hugeText = LymTerm.Literal(CoreLiteral.TextValue("x".repeat(10_000)))
        assertContains(hugeText.renderDiagnostic(), "…")
        val mixed = universeParam(0).succ().imax(universeParam(1))
        assertEquals("imax((w + 1), z)", mixed.renderDiagnostic { listOf("w", "z")[it] })
        var shared = mixed
        repeat(100) { shared = CoreLevel.Max(shared, shared) }
        val levels = shared.renderDiagnostic { "?$it" }
        assertContains(levels, "…")
        assertTrue(levels.length <= 1024)
        val kernel = LymKernel.create()
        kernel.checkTerm(CoreContext.empty, prop(), type(0))
        val rejected = assertFailsWith<CoreKernelException> { kernel.checkTerm(CoreContext.empty, prop(), prop()) }
        assertContains(rejected.message.orEmpty(), "type mismatch: inferred Sort 1, expected Prop")
    }

    private val empty = CoreContext.empty
    private val statement = lccTerm { pi("P", prop()) { pi("p", "P".v) { "P".v } } }
    private val proof = lccTerm { lam("P", prop()) { lam("p", "P".v) { "p".v } } }

    @Test fun compactIntegerBootstrapUsesTheCheckedSignedConstructors() {
        val kernel = kernelWithNat()
        val nat = LymTerm.Const(CorePrelude.NAT)
        val intName = CorePrelude.INT
        val int = LymTerm.Const(intName)
        val nonNegative = intName.child("NonNeg")
        val negativeSuccessor = intName.child("NegSucc")
        val signedConstructor = LymTerm.Pi("value", nat, int)
        val malformed = kernel.copy()
        malformed.checkInductive(lccInductive(intName.value, type(0)) {
            constructor(nonNegative.value, signedConstructor)
            constructor(negativeSuccessor.value, int)
        })
        val rejection = assertFailsWith<CoreKernelException> { malformed.registerIntPrimitives() }
        assertContains(rejection.message.orEmpty(), "invalid checked integer bundle")
        assertNull(malformed.environment.intPrimitives)

        kernel.installTestIntegerFamily()
        kernel.registerIntPrimitives()
        val recursor = assertNotNull(kernel.environment.lookupInductive(intName)).recursor
        for ((name, value) in listOf(nonNegative to 3L, negativeSuccessor to -4L)) {
            val term = LymTerm.App(LymTerm.Const(name), CorePrelude.natLiteral(3))
            val literal = LymTerm.Literal(CoreLiteral.IntValue(BigInteger.valueOf(value)))
            assertEquals(int, kernel.infer(empty, term))
            assertEquals(literal, kernel.whnf(empty, term))
            val view = assertNotNull(kernel.typeQueries().constructorView(empty, recursor, term))
            assertEquals(name, view.name)
            assertEquals(listOf(CorePrelude.natLiteral(3)), view.fields)
        }
    }

    @Test fun ordinaryDefinitionsAndTheoremsPreserveSuccessfulClosedInference() {
        val kernel = LymKernel.create()
        val inferred = kernel.infer(empty, proof)
        kernel.checkDeclaration(lccDefinition("Append.id", statement, proof))
        assertSame(inferred, kernel.infer(empty, proof))
        kernel.checkTheorem(LName("Append.first"), statement, proof)
        assertSame(inferred, kernel.infer(empty, proof))

        val differentProof = LymTerm.App(LymTerm.Lam(statement, LymTerm.BVar(0)), proof)
        val second = LName("Append.second")
        kernel.checkTheorem(second, statement, differentProof)
        assertEquals(LDeclarationKind.CHECKED_THEOREM, kernel.environment.lookup(second)?.kind)
        val wrong = lccTerm { lam("P", prop()) { lam("p", "P".v) { "P".v } } }
        val invalid = LName("Append.invalid")
        assertFailsWith<CoreKernelException> { kernel.checkTheorem(invalid, statement, wrong) }
        assertNull(kernel.environment.lookup(invalid))
        assertFailsWith<CoreKernelException> { kernel.checkTheorem(second, statement, proof) }
    }

    @Test fun checkedTheoremsRetainScopedInferenceUntilEquationVisibilityChanges() {
        val kernel = LymKernel.create()
        val name = LName("Append.localAlias")
        val alias = LymTerm.Const(name)
        kernel.checkDeclaration(lccDefinition(name.value, type(0), prop()))
        val reader = kernel.copy()
        val context = empty.extend("P", prop())
        val application = LymTerm.App(
            LymTerm.Lam(alias, LymTerm.Lam(bound(0), bound(0))), bound(0),
        )
        val inferred = kernel.infer(context, application)
        val readerInferred = reader.infer(context, application)

        val theorem = LName("Append.point")
        kernel.checkTheorem(theorem, statement, proof)
        reader.importFrom(kernel)
        assertSame(inferred, kernel.infer(context, application))
        assertSame(readerInferred, reader.infer(context, application))
        assertEquals(statement, reader.infer(context, LymTerm.Const(theorem)))
        assertFailsWith<CoreKernelException> { reader.checkTerm(context, application, bound(0)) }

        kernel.finishModule(listOf(name), emptyList(), emptySequence())
        reader.importFrom(kernel)
        assertFailsWith<CoreKernelException> { reader.infer(context, application) }
    }

    @Test fun failedLookupsAndModuleTransactionsCannotSupplyDeclarationEvidence() {
        val kernel = LymKernel.create()
        val name = LName("Append.pending")
        val reference = LymTerm.Const(name)
        val register = lccDefinition(name.value, type(0), prop())
        val invalid = lccDefinition("Append.invalid", reference, type(0))
        val fork = kernel.copy()
        assertFailsWith<CoreKernelException> { kernel.infer(empty, reference) }
        assertFailsWith<CoreKernelException> { kernel.whnf(empty, reference) }
        assertFailsWith<CoreKernelException> { kernel.checkModule(LymCoreModule(listOf(
            LymCoreItem.Declaration(register), LymCoreItem.Declaration(invalid)))) }
        assertNull(kernel.environment.lookup(name))
        assertFailsWith<CoreKernelException> { kernel.infer(empty, reference) }
        kernel.checkDeclaration(register)
        assertEquals(type(0), kernel.infer(empty, reference))
        assertEquals(prop(), kernel.whnf(empty, reference))
        assertFailsWith<CoreKernelException> { fork.infer(empty, reference) }
    }

    @Test fun constructorQueriesSeeOnlyTheUnpublishedSignature() {
        val kernel = LymKernel.create()
        val name = LName("Append.PendingFamily")
        val family = LymTerm.Const(name, listOf(level(0)))
        val preview = kernel.constructorTypeQueries(name, type(universeParam(0)), listOf(0))
        val context = empty.extend("field", family)
        assertEquals(type(0), preview.infer(empty, family))
        assertEquals(family, preview.infer(context, bound(0)))
        assertSame(kernel.environment, preview.environment)
        assertNull(preview.environment.lookup(name))
        assertFailsWith<CoreKernelException> { kernel.infer(context, bound(0)) }
    }

    @Test fun cachedClosedApplicationStillObservesUnfoldingsAndSealedEquations() {
        val kernel = LymKernel.create()
        val name = LName("Append.alias")
        val alias = LymTerm.Const(name)
        kernel.checkDeclaration(lccDefinition(name.value, type(0), prop()))
        val application = LymTerm.App(LymTerm.Lam(alias, LymTerm.BVar(0)), statement)
        assertEquals(alias, kernel.infer(empty, application))
        kernel.checkTheorem(LName("Append.first"), statement, proof)
        val reads = mutableSetOf<LName>()
        kernel.observeUnfoldings(reads::add, allDefinitions = true) {
            assertEquals(alias, kernel.infer(empty, application))
            assertContains(reads, name)
            reads.clear()
            kernel.checkTheorem(LName("Append.second"), statement, proof)
            assertEquals(alias, kernel.infer(empty, application))
            assertContains(reads, name)
        }
        kernel.finishModule(listOf(name), emptyList(), emptySequence())
        assertFailsWith<CoreKernelException> { kernel.infer(empty, application) }
    }

    @Test fun aCompileTimeImplementationReportsOnlyEquationsFromTheCallingEnvironment() {
        val kernel = LymKernel.create()
        val setting = LName("Options.setting")
        val helper = LName("Strategy.helper")
        val entry = LName("Strategy.pick")
        kernel.checkDeclaration(UncheckedDeclaration(setting, type(0), prop()))
        kernel.finishModule(emptyList(), listOf(setting), emptySequence())
        kernel.installImportedSignature(CoreInterfaceEntry.Signature(entry, type(0), emptyList(), false, emptySet()))
        val implementation = kernel.checkCoreImplementation(listOf(
            CoreInterfaceEntry.Definition(UncheckedDeclaration(helper, type(0), LymTerm.Const(setting))),
            CoreInterfaceEntry.Definition(UncheckedDeclaration(entry, type(0), LymTerm.Const(helper))),
        ), setOf(entry))
        val reads = mutableSetOf<LName>()
        val outside = mutableSetOf<LName>()
        kernel.observeSourceEquations(outside::add, includeLocal = false) {
            kernel.observeSourceEquations(reads::add, includeLocal = true) {
                val queries = kernel.typeQueries().implementationQueries(implementation)
                assertEquals(prop(), queries.whnf(empty, LymTerm.Const(entry)))
                assertEquals(setOf(setting), reads)
            }
            assertEquals(setOf(setting), outside)
        }
        assertNull(kernel.environment.lookup(helper))
        assertFalse(kernel.hasVisibleEquation(entry))
        assertEquals(LymTerm.Const(entry), kernel.whnf(empty, LymTerm.Const(entry)))
    }

    @Test fun implementationOrdersPrivateAliasesBetweenFamiliesWithoutExportingThem() {
        val kernel = LymKernel.create()
        val leaf = LName("Impl.Leaf")
        val wrapper = LName("Impl.Wrapper")
        val payload = LName("Impl.payload")
        kernel.checkInductive(lccInductive(leaf.value, type(0)) {
            constructor(leaf.child("nil").value, LymTerm.Const(leaf))
        })
        kernel.checkDeclaration(UncheckedDeclaration(payload, type(0), LymTerm.Const(leaf)))
        kernel.checkInductive(lccInductive(wrapper.value, type(0)) {
            constructor(wrapper.child("pack").value, LymTerm.Pi(LymTerm.Const(payload), LymTerm.Const(wrapper)))
        })
        val unrelated = LName("Impl.unrelated")
        kernel.checkDeclaration(UncheckedDeclaration(unrelated, type(0), prop()))
        val assumption = LName("Impl.assumption")
        kernel.checkDeclaration(UncheckedDeclaration(assumption, statement, transparency = CoreTransparency.OPAQUE, trusted = true))
        val names = kernel.environment.allDeclarations().mapTo(hashSetOf()) { it.name }
        val roots = setOf(wrapper.child("rec"), wrapper.child("pack"))
        kernel.finishModule(listOf(payload), emptyList(), emptySequence())
        val projection = kernel.projectCoreImplementation(names, roots)
        assertTrue(projection.externalReferences.isEmpty())
        assertEquals(listOf(leaf, payload, wrapper), projection.entries.map { item ->
            when (item) {
                is CoreInterfaceEntry.Inductives -> item.block.inductives.single().name
                is CoreInterfaceEntry.Definition -> item.declaration.name
                else -> fail("unexpected entry $item")
            }
        })
        assertTrue(kernel.selectedInterfaceEquations(names).isEmpty())
        assertEquals(LymTerm.Const(payload), kernel.whnfChecked(LymTerm.Const(payload)))
        for (invalid in listOf(emptySet(), roots + assumption, roots + LName("Impl.absent"))) {
            assertFailsWith<CoreKernelException> { kernel.projectCoreImplementation(names, invalid) }
        }
        assertFailsWith<CoreKernelException> { kernel.projectCoreImplementation(names - wrapper.child("pack"), roots) }
    }

    @Test fun repeatedInterfaceProjectionKeepsEquationsAndTrustInTheirOwnScope() {
        val assumption = LName("Interface.assumption")
        val helper = LName("Interface.helper")
        val exported = LName("Interface.exported")
        val theorem = LName("Interface.theorem")
        val base = LymKernel.create()
        base.checkDeclaration(UncheckedDeclaration(assumption, statement, transparency = CoreTransparency.OPAQUE, trusted = true))
        val producer = base.copy()
        producer.checkDeclaration(UncheckedDeclaration(helper, type(0), prop()))
        producer.checkDeclaration(UncheckedDeclaration(exported, type(0), LymTerm.Const(helper)))
        producer.checkTheorem(theorem, statement, LymTerm.Const(assumption))
        val delta = assertNotNull(CheckedEnvironmentDelta.capture(producer.environment, setOf(helper, exported, theorem)))
        val projector = delta.interfaceProjector(producer.environment)
        val roots = setOf(exported, theorem)
        val transparent = assertNotNull(projector.project(roots, setOf(exported)))
        val opaque = assertNotNull(projector.project(roots, emptySet()))
        assertEquals(LymTerm.Const(helper), transparent.declarations.getValue(exported).value)
        assertNotNull(transparent.declarations[helper])
        assertNull(opaque.declarations.getValue(exported).value)
        assertNull(opaque.declarations[helper])
        for (projection in listOf(transparent, opaque)) {
            assertEquals(setOf(assumption), projection.declarations.getValue(theorem).proofDependencies)
            assertTrue(base.copy().installCheckedDelta(projection))
        }
    }
}
