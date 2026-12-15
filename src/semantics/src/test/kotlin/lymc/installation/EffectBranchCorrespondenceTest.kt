package lymc.installation

import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.UncheckedInductiveBlock
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.lccInductive
import lymc.core.lccTerm
import lymc.core.level
import lymc.core.prop
import lymc.core.type
import lymc.core.weaken
import lymc.sir.ProgramLocalDefinition
import lymc.sir.EffectCore
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectCase
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectJoin
import lymc.sir.SirEffectRegion
import lymc.sir.SirEffectTerminator
import lymc.sir.SirFunction
import lymc.sir.SirNormalEdge
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame

class EffectBranchCorrespondenceTest {
    @Test fun composedScopesKeepEachActualAndTheOuterRewrite() {
        val base = EffectPointScope.Values(listOf(bound(3)))
        val special = base.map { term -> term.abstractOccurrences(bound(3))?.instantiateArguments(listOf(bound(1))) ?: term }
        val domain = prop()
        val source = LymTerm.Lam(domain, LymTerm.App(bound(1), LymTerm.App(bound(2), bound(3))))
        val captured = special.append(domain, bound(0)).weaken(2)
        val first = captured.append(domain, bound(0))
        val second = captured.append(domain, bound(1))

        assertEquals(LymTerm.Lam(domain, LymTerm.App(bound(1), LymTerm.App(bound(3), bound(4)))), first.term(source))
        assertSame(first.term(source), first.term(source))
        assertEquals(LymTerm.Lam(domain, LymTerm.App(bound(2), LymTerm.App(bound(3), bound(4)))), second.term(source))
        assertFailsWith<CoreKernelException> { first.omit().term(bound(0)) }

        val selected = base.map { term -> if (term is LymTerm.Lam && term.body is LymTerm.Lam) LymTerm.Lam(term.domain, bound(0)) else term }
        val identity = LymTerm.Lam(domain, bound(0))
        assertEquals(bound(3), selected.append(domain, identity).weaken(1).append(domain, bound(3)).term(source))
    }

    @Test fun literalGuardRequiresTheExactCheckedCoreConstructor() {
        val kernel = computationKernel()
        val name = LName("fixture.select")
        val yes = CorePrelude.BOOL.child("true")
        val no = CorePrelude.BOOL.child("false")
        val literal = SirValue.Constructor(CorePrelude.BOOL, yes)
        val parameter = SirValue.Local(EffectCore.ambientBinders)
        fun returned(tag: LName) = SirEffectRegion(listOf(SirEffectBlock(null,
            SirEffectTerminator.Return(SirValue.Constructor(CorePrelude.BOOL, tag)))))
        fun verify(guard: SirValue, coreGuard: LymTerm) {
            val checked = kernel.copy()
            val signature = lccTerm { pi("S", type(0)) { pi("E", type(0)) { pi("input", bool) {
                const(EffectCore.computation, level(0))("S".v, "E".v, bool)
            } } } }
            val body = lccTerm { lam("S", type(0)) { lam("E", type(0)) { lam("input", bool) {
                val motive = lam("guard", bool) { const(EffectCore.computation, level(0))("S".v, "E".v, bool) }
                val done = const(EffectCore.done, level(0))
                val selected = const(CorePrelude.BOOL.child("rec"), level(2))(motive,
                    done("S".v, "E".v, bool, const(yes)), done("S".v, "E".v, bool, const(no)), coreGuard)
                val join = lam("result", bool) { done("S".v, "E".v, bool, "result".v) }
                const(EffectCore.bind, level(0))("S".v, "E".v, bool, bool, selected, join)
            } } } }
            checked.checkDeclaration(UncheckedDeclaration(name, signature, body))
            val bool = CorePrelude.boolType()
            val blocks = listOf(
                SirEffectBlock(null, SirEffectTerminator.Branch(guard, bool, returned(yes), returned(no), SirNormalEdge(1))),
                SirEffectBlock(bool, SirEffectTerminator.Return(SirValue.Local(EffectCore.ambientBinders + 1))),
            )
            val sir = SirEffectFunction(name, listOf(bool), bool, blocks)
            val declaration = checkNotNull(checked.environment.lookup(name))
            val issued = checkEffectProgramCorrespondence(sir, declaration, checked, { _, _, _ -> null }, emptyMap(), emptyMap(),
                argumentAccessor = { error("unexpected argument projection '$it'") }, ghostParametersOf = { emptySet() })
            val proofScope = issued.context.extend("extra", bool)
            val entry = issued.proofPoints.entry(addedBinders = 1)
            val join = assertIs<EffectProofStep.Bind>(entry.step(checked, proofScope))
            assertEquals(bool, join.reply)
            val selected = entry.resume(join.next, bound(0))
            val exit = assertIs<EffectProofStep.Exit>(selected.step(checked, proofScope))
            assertEquals(bound(0), exit.value)
            assertEquals(false, exit.raised)
        }

        verify(parameter, bound(0))
        verify(literal, LymTerm.Const(yes))
        assertContains(assertFailsWith<CoreKernelException> { verify(literal, LymTerm.Const(no)) }.message.orEmpty(),
            "branch guard changes its SIR operand")
        val withField = SirValue.Constructor(CorePrelude.BOOL, yes, fields = listOf(parameter))
        assertContains(assertFailsWith<CoreKernelException> { verify(withField, LymTerm.Const(yes)) }.message.orEmpty(),
            "branch guard changes its SIR operand")
    }

    @Test fun specializesTheWholeBindGoalUsingACheckedRecursiveSelection() {
        val kernel = computationKernel()
        val count = CorePrelude.NAT
        val zero = count.child("Zero")
        val more = count.child("Succ")
        val countType = LymTerm.Const(count)
        kernel.checkInductive(lccInductive(count.value, type(0)) {
            constructor(zero.value, const(count))
            constructor(more.value, pi("tail", const(count)) { const(count) })
        })
        val family = assertNotNull(kernel.environment.lookupInductive(count))
        kernel.registerNatPrimitives(family, family.constructors[0], family.constructors[1])
        val name = LName("fixture.selectCount")
        val boolType = CorePrelude.boolType()
        val yes = CorePrelude.BOOL.child("true")
        val no = CorePrelude.BOOL.child("false")
        val signature = lccTerm { pi("S", type(0)) { pi("E", type(0)) { pi("input", const(count)) {
            const(EffectCore.computation, level(0))("S".v, "E".v, bool)
        } } } }
        val body = lccTerm { lam("S", type(0)) { lam("E", type(0)) { lam("input", const(count)) {
            val result = const(EffectCore.computation, level(0))("S".v, "E".v, bool)
            val motive = lam("guard", const(count)) { result.weaken(1) }
            val done = const(EffectCore.done, level(0))
            val empty = done("S".v, "E".v, bool, const(yes))
            val nonempty = lam("tail", const(count)) {
                lam("recursive", result.weaken(1)) { done("S".v, "E".v, bool, const(no)) }
            }
            val selected = const(count.child("rec"), level(2))(motive, empty, nonempty, "input".v)
            val join = lam("output", bool) { done("S".v, "E".v, bool, "output".v) }
            const(EffectCore.bind, level(0))("S".v, "E".v, bool, bool, selected, join)
        } } } }
        kernel.checkDeclaration(UncheckedDeclaration(name, signature, body))
        fun case(constructor: LName, binders: List<LymTerm>, output: LName) = SirEffectCase(constructor, binders,
            SirEffectRegion(listOf(SirEffectBlock(null, SirEffectTerminator.Return(SirValue.Constructor(CorePrelude.BOOL, output))))))
        val cases = listOf(case(zero, emptyList(), yes), case(more, listOf(countType), no))
        val firstParameter = EffectCore.ambientBinders
        val selection = SirEffectTerminator.Match(SirValue.Local(firstParameter), countType, cases,
            SirEffectJoin(boolType, SirNormalEdge(1)))
        val sir = SirEffectFunction(name, listOf(countType), boolType, listOf(SirEffectBlock(null, selection),
            SirEffectBlock(boolType, SirEffectTerminator.Return(SirValue.Local(firstParameter + 1)))))
        val issued = checkEffectProgramCorrespondence(sir, checkNotNull(kernel.environment.lookup(name)), kernel,
            { _, _, _ -> null }, emptyMap(), emptyMap(), { error("unexpected argument projection '$it'") },
            ghostParametersOf = { emptySet() })

        val resultType = applyConstant(EffectCore.computation, listOf(level(0)), listOf(bound(2), bound(1), boolType))
        val scope = issued.context.extend("property", LymTerm.Pi(resultType, prop()))
            .extend("law", LymTerm.Pi(resultType.weaken(1), LymTerm.App(bound(1), bound(0))))
        val code = issued.proofPoints.entry(2)
        val bind = assertIs<EffectProofStep.Bind>(code.step(kernel, scope))
        val goal = LymTerm.App(bound(1), code.computation)
        val input = LymTerm.App(LymTerm.Const(more), LymTerm.Const(zero))
        assertIs<LymTerm.Literal>(kernel.whnf(scope, input))
        val concrete = code.specialize { term -> term.abstractOccurrences(bound(2))?.instantiateArguments(listOf(input)) ?: term }
        val concreteBind = assertIs<EffectProofStep.Bind>(concrete.step(kernel, scope))
        assertNull(proveEffectBindSelection(kernel, scope, concrete, concrete.first(concreteBind.first),
            { LymTerm.App(bound(1), concrete.computation) }) { _, _, _ ->
            error("a concrete constructor must enter its checked branch before literal compaction")
        })
        var arms = 0
        val proof = assertNotNull(proveEffectBindSelection(kernel, scope, code, code.first(bind.first), { goal }) { inner, specialize, specialized ->
            arms++
            val specializedBind = assertIs<EffectProofStep.Bind>(specialized.step(kernel, inner))
            val prefix = specialized.first(specializedBind.first)
            assertNull(proveEffectBindSelection(kernel, inner, specialized, prefix, { specialize(goal) }) { _, _, _ ->
                error("a known guard must enter its checked branch directly")
            })
            val checked = assertNotNull(prefix.checkedSelection())
            assertNotNull(proveCheckedEffectSelection(kernel, inner, prefix, checked, { specialize(goal) }) { entered, _, arm ->
                val exit = assertIs<EffectProofStep.Exit>(arm.step(kernel, entered))
                assertEquals(LymTerm.Const(if (arms == 1) yes else no), exit.value)
                LymTerm.App(specialize(bound(0)), specialized.computation)
            })
        })
        assertEquals(2, arms)
        kernel.checkTerm(scope, proof, goal)
        assertNull(proveEffectBindSelection(kernel, scope, code, EffectProofCode.structural(bind.first), { goal }) { _, _, _ ->
            error("a recursive selection needs checked branch evidence")
        })
    }

    @Test fun mutualEffectArmsCannotConsumeRecursiveResultsOrChangeHiddenBranches() {
        val source = LymTerm.Const(LName("fixture.Source"))
        val packet = LymTerm.Const(LName("fixture.Packet"))
        val ready = source.name.child("ready")
        val emit = packet.name.child("emit")
        val name = LName("fixture.receive")
        val kernel = computationKernel()
        kernel.checkInductiveBlock(UncheckedInductiveBlock(listOf(
            UncheckedInductive(source.name, type(0), listOf(UncheckedConstructor(ready, source))),
            UncheckedInductive(packet.name, type(0), listOf(UncheckedConstructor(emit, LymTerm.Pi(source, packet)))),
        )))
        val yes = CorePrelude.BOOL.child("true")
        val boolType = CorePrelude.boolType()
        val proposition = LymTerm.Pi(prop(), LymTerm.Pi(bound(0), bound(1)))
        val identity = LymTerm.Lam(prop(), LymTerm.Lam(bound(0), bound(0)))
        val signature = lccTerm { pi("S", type(0)) { pi("E", type(0)) { pi("input", packet) {
            const(EffectCore.computation, level(0))("S".v, "E".v, bool)
        } } } }
        val returned = SirEffectRegion(listOf(SirEffectBlock(null,
            SirEffectTerminator.Return(SirValue.Constructor(CorePrelude.BOOL, yes)))))
        val case = SirEffectCase(emit, listOf(source), returned)
        val parameter = EffectCore.ambientBinders
        fun verify(
            companion: LymTerm = proposition, evidence: LymTerm = identity, consume: Boolean = false,
            arms: List<SirEffectCase> = listOf(case),
        ) {
            val checked = kernel.copy()
            val body = lccTerm { lam("S", type(0)) { lam("E", type(0)) { lam("input", packet) {
                val motive = lam("x", packet) { const(EffectCore.computation, level(0))("S".v, "E".v, bool) }
                val done = const(EffectCore.done, level(0))
                val branch = lam("value", source) { lam("hidden", proposition) {
                    val result = done("S".v, "E".v, bool, const(yes))
                    if (consume) LymTerm.Let(proposition, "hidden".v, result.weaken(1)) else result
                } }
                val chosen = const(packet.name.child("rec"), level(2))(
                    LymTerm.Lam(source, companion), motive, evidence, branch, "input".v)
                val join = lam("result", bool) { done("S".v, "E".v, bool, "result".v) }
                const(EffectCore.bind, level(0))("S".v, "E".v, bool, bool, chosen, join)
            } } } }
            // All variants, including the ones below, are ordinary well-typed Core.
            checked.checkDeclaration(UncheckedDeclaration(name, signature, body))
            val selection = SirEffectTerminator.Match(SirValue.Local(parameter), packet, arms,
                SirEffectJoin(boolType, SirNormalEdge(1)))
            val sir = SirEffectFunction(name, listOf(packet), boolType, listOf(SirEffectBlock(null, selection),
                SirEffectBlock(boolType, SirEffectTerminator.Return(SirValue.Local(parameter + 1)))))
            val issued = checkEffectProgramCorrespondence(sir, checkNotNull(checked.environment.lookup(name)), checked,
                { _, _, _ -> null }, emptyMap(), emptyMap(), { error("unexpected argument projection '$it'") },
                ghostParametersOf = { emptySet() })

            checkBooleanProjection(issued, checked)
        }

        verify()
        fun reject(reason: String, run: () -> Unit) {
            val error = assertFailsWith<CoreKernelException>(block = run)
            assertContains(error.message.orEmpty(), "program correspondence")
            assertContains(error.message.orEmpty(), reason)
        }
        reject("companion motive") { verify(companion = LymTerm.Let(prop(), proposition, bound(0))) }
        reject("companion case") { verify(evidence = LymTerm.Let(proposition, identity, bound(0))) }
        reject("implicit recursive result") { verify(consume = true) }
        reject("constructor cases") { verify(arms = listOf(SirEffectCase(ready, emptyList(), returned), case)) }
    }

    @Test fun anIndexedSelectionBindsTheActualIndexAndSubjectTogether() {
        val kernel = computationKernel()
        val packet = LymTerm.Const(LName("fixture.Envelope"))
        val emit = packet.name.child("emit")
        val name = LName("fixture.unpack")
        val boolType = CorePrelude.boolType()
        val yes = LymTerm.Const(CorePrelude.BOOL.child("true"))
        val input = LymTerm.App(packet, yes)
        kernel.checkInductive(UncheckedInductive(packet.name, LymTerm.Pi(boolType, type(0)), listOf(
            UncheckedConstructor(emit, LymTerm.Pi(boolType, LymTerm.App(packet, bound(0)))),
        )))
        val signature = lccTerm { pi("S", type(0)) { pi("E", type(0)) { pi("input", input) {
            const(EffectCore.computation, level(0))("S".v, "E".v, bool)
        } } } }
        fun verify(index: LymTerm = yes, alteredMotive: Boolean = false) {
            val checked = kernel.copy()
            val body = lccTerm { lam("S", type(0)) { lam("E", type(0)) { lam("input", input) {
                val motive = lam("flag", bool) { lam("message", packet("flag".v)) {
                    val result = if (alteredMotive) LymTerm.Let(type(0), boolType, bound(0)) else bool
                    const(EffectCore.computation, level(0))("S".v, "E".v, result)
                } }
                val done = const(EffectCore.done, level(0))
                val branch = lam("flag", bool) { done("S".v, "E".v, bool, "flag".v) }
                val chosen = const(packet.name.child("rec"), level(2))(motive, branch, index, "input".v)
                val join = lam("result", bool) { done("S".v, "E".v, bool, "result".v) }
                const(EffectCore.bind, level(0))("S".v, "E".v, bool, bool, chosen, join)
            } } } }
            checked.checkDeclaration(UncheckedDeclaration(name, signature, body))
            val local = SirValue.Local(EffectCore.ambientBinders + 1)
            val returned = SirEffectRegion(listOf(SirEffectBlock(null, SirEffectTerminator.Return(local))))
            val selection = SirEffectTerminator.Match(SirValue.Local(EffectCore.ambientBinders), input,
                listOf(SirEffectCase(emit, listOf(boolType), returned)), SirEffectJoin(boolType, SirNormalEdge(1)))
            val sir = SirEffectFunction(name, listOf(input), boolType, listOf(SirEffectBlock(null, selection),
                SirEffectBlock(boolType, SirEffectTerminator.Return(local))))
            val issued = checkEffectProgramCorrespondence(sir, checkNotNull(checked.environment.lookup(name)), checked,
                { _, _, _ -> null }, emptyMap(), emptyMap(), { error("unexpected argument projection '$it'") },
                ghostParametersOf = { emptySet() })
            checkBooleanProjection(issued, checked)
        }
        verify()
        // Both variants still have the original Core type.
        assertContains(assertFailsWith<CoreKernelException> { verify(LymTerm.Let(boolType, yes, bound(0))) }
            .message.orEmpty(), "indices of its evaluated subject")
        assertContains(assertFailsWith<CoreKernelException> { verify(alteredMotive = true) }
            .message.orEmpty(), "computation motive")
    }

    private fun checkBooleanProjection(issued: CheckedEffectBody, checked: LymKernel) {
        val boolType = CorePrelude.boolType()
        val scope = issued.context
        val code = issued.proofPoints.entry(0)
        val bind = assertIs<EffectProofStep.Bind>(code.step(checked, scope))
        val first = code.first(bind.first)
        val actual = assertNotNull(first.checkedSelection())
        val result = applyConstant(EffectCore.computation, listOf(level(0)), listOf(bound(2), bound(1), boolType))
        val predicate = LymTerm.Pi(result, prop())
        fun related(left: LymTerm, right: LymTerm) = LymTerm.Pi(predicate, LymTerm.Pi(
            LymTerm.App(bound(0), left.weaken(1)), LymTerm.App(bound(1), right.weaken(2))))
        val (exposed, proof) = assertNotNull(projectCheckedEffectSelection(checked, scope, first, actual, result, ::related) {
            inner, specialize, arm ->
            assertEquals(scope.size + 1, inner.size)
            val value = arm.computation
            value to LymTerm.Lam(specialize(predicate), LymTerm.Lam(LymTerm.App(bound(0), value.weaken(1)), bound(0)))
        })
        checked.checkTerm(scope, exposed, result)
        checked.checkTerm(scope, proof, related(exposed, first.computation))
    }

    @Test fun pureCallRequiresTheExactEvaluatedLocalDefinition() {
        val kernel = computationKernel()
        val bool = CorePrelude.boolType()
        val keep = LName("fixture.keep")
        val keepSir = SirFunction(keep, emptyList(), listOf(bool), bool, SirValue.Local(0), 0)
        kernel.checkDeclaration(UncheckedDeclaration(keep, LymTerm.Pi(bool, bool), LymTerm.Lam(bool, bound(0))))
        val keepDefinition = checkNotNull(kernel.environment.lookup(keep))
        val keepBody = checkProgramCorrespondence(keepSir, keepDefinition, kernel,
            { null }, { null }) { emptySet() }
        val purePrograms = mapOf(keep to ProgramBinding(keepSir, keepDefinition, null, keepBody, null))

        val name = LName("fixture.use")
        val firstParameter = EffectCore.ambientBinders
        val call = SirValue.Call(keep, emptyList(), emptyList(), listOf(SirValue.Local(firstParameter + 2)))
        val blocks = listOf(
            SirEffectBlock(null, SirEffectTerminator.Evaluate(SirValue.Local(firstParameter), bool, SirNormalEdge(1))),
            SirEffectBlock(bool, SirEffectTerminator.Evaluate(SirValue.Local(firstParameter + 1), bool, SirNormalEdge(2))),
            SirEffectBlock(bool, SirEffectTerminator.Evaluate(call, bool, SirNormalEdge(3))),
            SirEffectBlock(bool, SirEffectTerminator.Return(SirValue.Local(firstParameter + 4))),
        )
        val sir = SirEffectFunction(name, listOf(bool, bool), bool, blocks)
        fun verify(argument: LymTerm) {
            val checked = kernel.copy()
            val signature = lccTerm { pi("S", type(0)) { pi("E", type(0)) { pi("left", bool) { pi("right", bool) {
                const(EffectCore.computation, level(0))("S".v, "E".v, bool)
            } } } } }
            val body = lccTerm { lam("S", type(0)) { lam("E", type(0)) { lam("left", bool) { lam("right", bool) {
                val done = const(EffectCore.done, level(0))
                val bind = const(EffectCore.bind, level(0))
                val afterLeft = lam("first", bool) {
                    val afterRight = lam("second", bool) {
                        val result = lam("result", bool) { done("S".v, "E".v, bool, "result".v) }
                        bind("S".v, "E".v, bool, bool, done("S".v, "E".v, bool, const(keep)(argument)), result)
                    }
                    bind("S".v, "E".v, bool, bool, done("S".v, "E".v, bool, "right".v), afterRight)
                }
                bind("S".v, "E".v, bool, bool, done("S".v, "E".v, bool, "left".v), afterLeft)
            } } } } }
            checked.checkDeclaration(UncheckedDeclaration(name, signature, body))
            checkEffectProgramCorrespondence(sir, checkNotNull(checked.environment.lookup(name)), checked,
                { _, _, _ -> null }, emptyMap(), emptyMap(), { error("unexpected argument projection '$it'") }, purePrograms,
                ghostParametersOf = { emptySet() })
        }

        verify(bound(1))
        verify(ProgramLocalDefinition(bool, bound(1)).use(1))
        val wrongInitializer = ProgramLocalDefinition(bool, bound(0)).use(1)
        val wrongSlot = ProgramLocalDefinition(bool, bound(1)).use(0)
        for (argument in listOf(wrongInitializer, wrongSlot)) {
            assertContains(assertFailsWith<CoreKernelException> { verify(argument) }.message.orEmpty(),
                "pure call changes authored argument 1")
        }
    }

    @Test fun functionApplicationKeepsTheCheckedFunctionAndRetainedOperands() {
        val name = LName("fixture.exercise")
        val producer = LName("fixture.produce")
        val truth = LName("fixture.Truth")
        val witness = truth.child("intro")
        val bool = CorePrelude.boolType()
        val evidence = LymTerm.Const(truth)
        val callable = LymTerm.Pi(bool, LymTerm.Pi(evidence, bool))
        val left = SirValue.Local(EffectCore.ambientBinders + 1)
        val produced = SirEffectTerminator.Evaluate(SirValue.Call(producer, emptyList(), emptyList(), listOf(left)),
            callable, SirNormalEdge(1))
        val localFunction = SirValue.Local(EffectCore.ambientBinders + 3)
        val applied = SirEffectTerminator.Evaluate(SirValue.Apply(localFunction, listOf(left, SirValue.Proof(LymTerm.Const(witness)))),
            bool, SirNormalEdge(2))
        val sir = SirEffectFunction(name, listOf(callable, bool, bool), bool, listOf(
            SirEffectBlock(null, produced),
            SirEffectBlock(callable, applied),
            SirEffectBlock(bool, SirEffectTerminator.Return(SirValue.Local(EffectCore.ambientBinders + 4))),
        ))

        fun install(function: String, argument: String): CheckedModule = ModuleInstallation().install("fixture") {
            computationInductives { inductive(it) }
            inductive(lccInductive(truth.value, prop()) { constructor(witness.value, const(truth)) })
            val producerSir = SirFunction(producer, emptyList(), listOf(bool), callable,
                SirValue.Lambda(listOf(bool, evidence), SirValue.Local(0)), 0)
            program(producerSir, UncheckedDeclaration(producer, LymTerm.Pi(bool, callable),
                LymTerm.Lam(bool, LymTerm.Lam(bool, LymTerm.Lam(evidence, bound(2))))))
            val signature = lccTerm { pi("S", type(0)) { pi("E", type(0)) { pi("fallback", callable) {
                pi("left", bool) { pi("right", bool) { const(EffectCore.computation, level(0))("S".v, "E".v, bool) } }
            } } } }
            val body = lccTerm { lam("S", type(0)) { lam("E", type(0)) { lam("fallback", callable) {
                lam("left", bool) { lam("right", bool) {
                    val done = const(EffectCore.done, level(0))
                    val bind = const(EffectCore.bind, level(0))
                    val afterProducer = lam("produced", callable) {
                        val result = lam("result", bool) { done("S".v, "E".v, bool, "result".v) }
                        val applied = function.v(argument.v, const(witness))
                        bind("S".v, "E".v, bool, bool, done("S".v, "E".v, bool, applied), result)
                    }
                    bind("S".v, "E".v, callable, bool, done("S".v, "E".v, callable, const(producer)("left".v)), afterProducer)
                } }
            } } } }
            effectProgram(sir, UncheckedDeclaration(name, signature, body), exported = true)
        }

        val entry = checkNotNull(install("produced", "left").effectExecutionEntryOf(name))
        val application = checkNotNull(entry.applicationOf(applied))
        val runtimeBool = RuntimeDataType(CorePrelude.BOOL)
        assertEquals(RuntimeCallable(runtimeBool, RuntimeCallable(null, runtimeBool)), application.callable)
        assertEquals(application.callable, entry.runtimeParameterTypeOf(0))
        assertEquals(application.callable, entry.pureCallOf(produced)?.target?.resultType)
        assertEquals(runtimeBool, application.result)
        assertEquals(2, application.steps)
        assertEquals(listOf(left), application.arguments)
        assertEquals(null, entry.applicationOf(produced))
        assertContains(assertFailsWith<CoreKernelException> { install("fallback", "left") }.message.orEmpty(),
            "function application changes the checked local function")
        assertContains(assertFailsWith<CoreKernelException> { install("produced", "right") }.message.orEmpty(),
            "function application changes argument 1")
    }

    private fun computationKernel(): LymKernel = LymKernel.create().apply {
        computationInductives { checkInductive(it) }
    }

    private fun computationInductives(install: (UncheckedInductive) -> Unit) {
        install(lccInductive(CorePrelude.BOOL.value, type(0)) {
            constructor(CorePrelude.BOOL.child("true").value, bool)
            constructor(CorePrelude.BOOL.child("false").value, bool)
        })
        // The two Computation constructor signatures used by the fixtures.
        val universe = CoreLevel.Param(0)
        val resultSort = type(universe)
        val family = lccTerm { pi("S", type(0)) { pi("E", type(0)) { pi("A", resultSort) { type(CoreLevel.Succ(universe)) } } } }
        install(lccInductive(EffectCore.computation.value, family, parameterCount = 2, universeParameters = listOf(universe.id)) {
            val computation = const(EffectCore.computation, universe)
            constructor(EffectCore.done.value, pi("S", type(0)) { pi("E", type(0)) { pi("A", resultSort) {
                pi("value", "A".v) { computation("S".v, "E".v, "A".v) }
            } } })
            constructor(EffectCore.bind.value, pi("S", type(0)) { pi("E", type(0)) { pi("X", resultSort) { pi("A", resultSort) {
                pi("first", computation("S".v, "E".v, "X".v)) {
                    val next = pi("reply", "X".v) { computation("S".v, "E".v, "A".v) }
                    pi("next", next) { computation("S".v, "E".v, "A".v) }
                }
            } } } })
        })
    }
}
