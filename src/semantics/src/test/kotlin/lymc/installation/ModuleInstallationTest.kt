package lymc.installation

import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.bound
import lymc.core.level
import lymc.core.prop
import lymc.core.type
import lymc.core.universeParam
import lymc.core.weaken
import lymc.signature.CallPhase
import lymc.signature.CallRequirement
import lymc.signature.CallableSignature
import lymc.signature.RuntimeDecisionArgument
import lymc.signature.RuntimeRequirement
import lymc.signature.RuntimeRequirementFailure
import lymc.sir.NominalAllocationOperand
import lymc.sir.SirFunction
import lymc.sir.SirValue
import java.util.concurrent.CancellationException
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull
import kotlin.test.assertSame

class ModuleInstallationTest {
    private val n = LName("m.Count")
    private val zero = n.child("empty")
    private val step = n.child("step")
    private val count = LymTerm.Const(n)
    private val family = UncheckedInductive(n, type(0), listOf(
        UncheckedConstructor(zero, count), UncheckedConstructor(step, LymTerm.Pi(count, count)),
    ))

    @Test fun runtimeDecisionSigningUsesTheActualErasedPrefixAndPreviousProof() {
        val kernel = LymKernel.create()
        val universe = universeParam(0)
        val decidable = LymTerm.Const(decisionFamily)
        val positive = LymTerm.Const(decidable.name.child("isTrue"))
        kernel.checkInductive(UncheckedInductive(decidable.name, LymTerm.Pi(prop(), type(0)), listOf(
            UncheckedConstructor(positive.name, LymTerm.Pi(prop(), LymTerm.Pi(bound(0), LymTerm.App(decidable, bound(1))))),
        ), parameterCount = 1))
        val ready = LymTerm.Const(LName("guard.Ready"), listOf(universe))
        val values = listOf(type(universe), bound(0), bound(1))
        kernel.checkInductive(UncheckedInductive(ready.name, values.foldRight(prop(), LymTerm::Pi), emptyList(),
            parameterCount = values.size, universeParameters = listOf(0)))
        val premise = listOf(bound(2), bound(1), bound(0)).fold(ready as LymTerm, LymTerm::App)
        val decision = LName("guard.decide")
        val parameters = values + premise
        val decisionType = parameters.foldRight(LymTerm.App(decidable, premise.weaken(1)) as LymTerm, LymTerm::Pi)
        val evidence = LymTerm.App(LymTerm.App(positive, premise.weaken(1)), bound(0))
        kernel.checkDeclaration(UncheckedDeclaration(decision, decisionType, parameters.foldRight(evidence as LymTerm, LymTerm::Lam),
            universeParameters = listOf(0)))
        val binding = ImportedPureCall.install(checkNotNull(kernel.environment.lookup(decision)),
            CallableSignature(CallPhase.PROGRAM, 1, parameters.size, emptyList()), kernel, null, postcondition = null)
        val failure = LymTerm.Const(LName("guard.Failure"))
        val allocation = NominalAllocationOperand(failure, emptyList(), failure, failure, failure, failure)
        val signed = RuntimeRequirement(decision.value, listOf(1, 2, 3).map { RuntimeDecisionArgument.Parameter(it) },
            RuntimeRequirementFailure(failure.name.value, emptyList()),
            listOf(universe), listOf(bound(3)))
        fun sign(runtime: RuntimeRequirement, domains: List<LymTerm> = parameters + premise.weaken(1)) {
            val requirements = listOf(CallRequirement("prior", true), CallRequirement("check", false, runtime))
            checkRuntimeRequirements(LName("guard.target"), CallableSignature(CallPhase.PROGRAM, 1, values.size, requirements),
                domains, kernel, { binding }, { allocation }, universeParameters = listOf(0))
        }
        sign(signed)
        assertContains(assertFailsWith<CoreKernelException> { sign(signed, parameters) }.message.orEmpty(),
            "differ from its checked telescope")
        assertContains(assertFailsWith<CoreKernelException> { sign(signed.copy(decisionStaticArguments = emptyList())) }.message.orEmpty(),
            "incompatible decision telescope")
        assertContains(assertFailsWith<CoreKernelException> { sign(signed.copy(decisionUniverses = listOf(universeParam(1)))) }.message.orEmpty(),
            "outside the authored telescope")
        assertFailsWith<CoreKernelException> {
            sign(signed.copy(decisionArguments = listOf(2, 1, 3).map { RuntimeDecisionArgument.Parameter(it) }))
        }
        val forged = signed.copy(decisionArguments = listOf(RuntimeDecisionArgument.Literal(bound(2))) + signed.decisionArguments.drop(1))
        assertContains(assertFailsWith<CoreKernelException> { sign(forged) }.message.orEmpty(), "unsupported runtime literal")
        val missing = signed.copy(decisionArguments = listOf(RuntimeDecisionArgument.Observation(0)) + signed.decisionArguments.drop(1))
        assertContains(assertFailsWith<CoreKernelException> { sign(missing) }.message.orEmpty(), "unavailable entry observation")
    }

    @Test fun automaticDecisionsOnlyAuthorizeTheCheckedEliminationInTheSelectingFile() {
        val installation = ModuleInstallation()
        val decidable = LName("lym.logic.Decidable")
        val positive = decidable.child("isTrue")
        val negative = decidable.child("isFalse")
        val falsity = LymTerm.Const(CorePrelude.FALSE_PROP)
        val negativeProof = LymTerm.Pi(bound(0), falsity)
        val decision = LymTerm.Const(decidable)
        fun constructor(name: LName, proof: LymTerm) =
            UncheckedConstructor(name, LymTerm.Pi(prop(), LymTerm.Pi(proof, LymTerm.App(decision, bound(1)))))
        val logic = installation.install("logic") {
            inductive(UncheckedInductive(CorePrelude.FALSE_PROP, prop(), emptyList()))
            inductive(UncheckedInductive(decidable, LymTerm.Pi(prop(), type(0)), listOf(
                constructor(positive, bound(0)), constructor(negative, negativeProof),
            ), parameterCount = 1))
        }
        val proposition = LName("policy.Ready")
        val ready = LymTerm.Const(proposition)
        val witness = proposition.child("ok")
        val publicDecision = LName("policy.decide")
        val privateDecision = LName("policy.hidden")
        val readyDecision = LymTerm.App(decision, ready)
        val policy = installation.install("policy", listOf(logic)) {
            val source = sourceFile(setOf(decidable, positive))
            source.declaration {
                inductive(UncheckedInductive(proposition, prop(), listOf(UncheckedConstructor(witness, ready))))
                for ((name, exported) in listOf(publicDecision to true, privateDecision to false)) {
                    val proof = LymTerm.Const(witness)
                    val body = SirValue.Constructor(decidable, positive, genericArguments = listOf(ready),
                        fields = listOf(SirValue.Proof(proof)))
                    val term = LymTerm.App(LymTerm.App(LymTerm.Const(positive), ready), proof)
                    program(SirFunction(name, emptyList(), emptyList(), readyDecision, body, 0),
                        UncheckedDeclaration(name, readyDecision, term), exported = exported, decisionFor = proposition)
                }
            }
            source.declaration {
                assertEquals(listOf(publicDecision, privateDecision),
                    queryDecisions(proposition, setOf(proposition)).map { it.program })
            }
            file(setOf(proposition)) {
                assertEquals(listOf(publicDecision), queryDecisions(proposition, setOf(proposition)).map { it.program })
            }
        }

        val recursor = LymTerm.Const(decidable.child("rec"), listOf(level(1)))
        val selected = listOf(ready, LymTerm.Lam(readyDecision, prop()), LymTerm.Lam(ready, ready),
            LymTerm.Lam(LymTerm.Pi(ready, falsity), ready), LymTerm.Const(publicDecision)).fold(recursor as LymTerm, LymTerm::App)
        val result = LName("client.Result")
        val client = installation.install("client", listOf(policy)) {
            file {
                assertEquals(emptyList(), queryDecisions(proposition, setOf(proposition)))
            }
            file(setOf(proposition)) {
                val found = queryDecisions(proposition, setOf(proposition)).single()
                assertEquals(publicDecision, found.program)
                assertEquals(emptyList(), found.parameterPositions)
                define(UncheckedDeclaration(result, prop(), selected))
            }
        }
        assertEquals(prop(), client.typeOf(result))
        val denied = assertFailsWith<CoreKernelException> {
            installation.install("foreign", listOf(policy, logic)) {
                file(setOf(proposition, decidable)) {
                    define(UncheckedDeclaration(LName("foreign.raw"), readyDecision, LymTerm.Const(publicDecision)))
                }
            }
        }
        assertContains(denied.message.orEmpty(), "declaration '$publicDecision' is not visible")
    }

    @Test fun reuseChecksTheExactTransitivePublications() {
        val original = ModuleInstallation()
        val base = original.install("base") {}
        val middle = original.install("middle", listOf(base)) {}
        val client = original.install("client", listOf(middle)) {}

        val request = ModuleInstallation()
        assertFailsWith<CoreKernelException> { request.reuse(client) }
        assertNull(request.lookup("client"))
        request.reuse(base)
        request.reuse(middle)
        request.reuse(client)
        assertSame(client, request.lookup("client"))

        request.install("base") {}
        val stale = assertFailsWith<CoreKernelException> { request.reuse(client) }
        assertContains(stale.message.orEmpty(), "stale or foreign import 'base'")
    }

    @Test fun cancelInsideInductiveThenRetryPublishesTheWholeGroup() {
        val store = ModuleInstallation()
        var checkpoints = 0
        assertFailsWith<CancellationException> {
            store.install("m", checkpoint = {
                if (++checkpoints == 2) {
                    assertNull(store.lookup("m"))
                    throw CancellationException()
                }
            }) { inductive(family) }
        }
        assertEquals(2, checkpoints)
        assertNull(store.lookup("m"))
        val accepted = store.install("m") { inductive(family) }
        val clean = ModuleInstallation().install("m") { inductive(family) }
        assertEquals(setOf(n, zero, step, n.child("rec")), accepted.exports)
        for (export in accepted.exports) assertEquals(clean.typeOf(export), accepted.typeOf(export))
        assertFailsWith<CancellationException> {
            store.install("m") { inductive(family); throw CancellationException() }
        }
        assertSame(accepted, store.lookup("m"))
    }

    @Test fun cancelAtFinalPublicationKeepsThePreviousModuleUntilRetry() {
        val store = ModuleInstallation()
        val previous = store.install("m") {}
        val first = UncheckedDeclaration(LName("m.First"), type(0), prop())
        val last = UncheckedDeclaration(LName("m.Last"), type(0), prop())
        var allCandidatesChecked = false
        assertFailsWith<CancellationException> {
            store.install("m", checkpoint = {
                if (allCandidatesChecked) {
                    assertSame(previous, store.lookup("m"))
                    throw CancellationException()
                }
            }) {
                define(first)
                define(last)
                allCandidatesChecked = true
            }
        }
        assertSame(previous, store.lookup("m"))
        val retried = store.install("m") { define(first); define(last) }
        assertEquals(setOf(first.name, last.name), retried.exports)
    }

    @Test fun importedProofsReplayAndPrivateNamesAndUnapprovedAxiomsFail() {
        val store = ModuleInstallation()
        val p = LName("base.P")
        val hidden = LName("base.hidden")
        val thm = LName("base.identity")
        val library = store.install("base", explicitAxioms = setOf(p)) {
            define(UncheckedDeclaration(p, prop(), trusted = true))
            define(UncheckedDeclaration(hidden, type(0), prop()), exported = false)
            val goal = LymTerm.Pi(prop(), LymTerm.Pi(bound(0), bound(1)))
            val evidence = LymTerm.Lam(prop(), LymTerm.Lam(bound(0), bound(0)))
            theorem(UncheckedDeclaration(thm, goal, evidence))
        }
        library.replay(thm)
        val client = store.install("client", listOf(library)) {
            define(UncheckedDeclaration(LName("client.Q"), prop(), LymTerm.Const(p)))
        }
        assertEquals(setOf(p), client.trustedAxioms)
        assertNull(library.typeOf(hidden))
        assertFailsWith<CoreKernelException> {
            store.install("client", listOf(library)) {
                define(UncheckedDeclaration(LName("client.Q"), type(0), LymTerm.Const(hidden)))
            }
        }
        assertFailsWith<CoreKernelException> {
            store.install("client") { define(UncheckedDeclaration(p, prop(), trusted = true)) }
        }
        assertSame(client, store.lookup("client"))
    }

    @Test fun namesTrustAndQueryKernelsCannotBypassIssuance() {
        val store = ModuleInstallation()
        val p = LName("m.P")
        val fake = UncheckedDeclaration(p, prop(), trusted = true)
        val hidden = LName("m.Hidden")
        val a = LName("m.a")
        assertFailsWith<CoreKernelException> { store.install("m") { define(UncheckedDeclaration(p, prop())) } }
        assertFailsWith<CoreKernelException> {
            store.install("m") {
                queryKernel().checkDeclaration(fake)
                define(UncheckedDeclaration(a, prop(), LymTerm.Const(p)))
            }
        }
        assertFailsWith<CoreKernelException> {
            store.install("m", explicitAxioms = setOf(a)) {
                define(UncheckedDeclaration(hidden, type(0), prop()), exported = false)
                define(UncheckedDeclaration(a, LymTerm.Const(hidden), trusted = true))
            }
        }
        assertFailsWith<CoreKernelException> {
            store.install("m") {
                define(UncheckedDeclaration(hidden, type(0), prop()), exported = false)
                define(UncheckedDeclaration(a, type(0), LymTerm.Const(hidden)), typeAlias = true)
            }
        }
        assertNull(store.lookup("m"))
    }

    @Test fun aVisibleFamilyPermitsItsPublishedGeneratedEliminator() {
        val store = ModuleInstallation()
        val tag = LymTerm.Const(LName("m.Tag"))
        val mark = tag.name.child("mark")
        val recursor = tag.name.child("rec")
        fun library(hidden: Set<LName>) = store.install("m") {
            inductive(UncheckedInductive(tag.name, type(0), listOf(UncheckedConstructor(mark, tag))), hiddenMembers = hidden)
        }
        val elimination = listOf(LymTerm.Lam(tag, tag), bound(0), bound(0))
            .fold(LymTerm.Const(recursor, listOf(level(1))) as LymTerm, LymTerm::App)
        val declaration = UncheckedDeclaration(LName("client.keep"), LymTerm.Pi(tag, tag), LymTerm.Lam(tag, elimination))
        fun client(dependency: CheckedModule) = store.install("client", listOf(dependency)) {
            file(setOf(tag.name)) { define(declaration) }
        }

        assertEquals(declaration.type, client(library(emptySet())).typeOf(declaration.name))
        assertContains(assertFailsWith<CoreKernelException> { client(library(setOf(mark))) }.message.orEmpty(),
            "declaration '$recursor' is not visible in this scope")
    }

    @Test fun generatedCaseDomainsInheritVisibilityFromTheCheckedConstructor() {
        val store = ModuleInstallation()
        val payload = LymTerm.Const(LName("m.Payload"))
        val tag = LymTerm.Const(LName("m.Tag"))
        val library = store.install("m") {
            inductive(UncheckedInductive(payload.name, type(0), emptyList()))
            inductive(UncheckedInductive(tag.name, type(0), listOf(
                UncheckedConstructor(tag.name.child("mark"), LymTerm.Pi(payload, tag)),
            )))
        }
        val entry = LName("client.keep")
        val signature = LymTerm.Pi(tag, tag)
        fun client(body: LymTerm, imports: Set<LName> = setOf(tag.name)) = store.install("client", listOf(library)) {
            val recursor = LymTerm.Const(tag.name.child("rec"), listOf(level(1)))
            val elimination = listOf(LymTerm.Lam(tag, tag), LymTerm.Lam(payload, body), bound(0))
                .fold(recursor as LymTerm, LymTerm::App)
            file(imports) { define(UncheckedDeclaration(entry, signature, LymTerm.Lam(tag, elimination))) }
        }

        assertEquals(signature, client(bound(1)).typeOf(entry))
        val annotatedBody = LymTerm.Let(payload, bound(0), bound(2))
        assertEquals(signature, client(annotatedBody, setOf(tag.name, payload.name)).typeOf(entry))
        assertContains(assertFailsWith<CoreKernelException> { client(annotatedBody) }.message.orEmpty(),
            "declaration '${payload.name}' is not visible in this scope")
    }

    @Test fun aLogicalSignatureCannotDescribeAValueParameterAsEvidence() {
        val store = ModuleInstallation()
        val name = LName("m.keep")
        val functionType = LymTerm.Pi(type(0), LymTerm.Pi(bound(0), bound(1)))
        val body = LymTerm.Lam(type(0), LymTerm.Lam(bound(0), bound(0)))
        val declaration = UncheckedDeclaration(name, functionType, body)
        val signature = CallableSignature(CallPhase.LOGIC_ONLY, 1, 1, listOf(CallRequirement("evidence", isStatic = true)))
        val error = assertFailsWith<CoreKernelException> {
            store.install("m") { define(declaration, signature = signature) }
        }
        assertContains(error.message.orEmpty(), "precondition parameter 2 of '$name' must be a proposition")
        assertNull(store.lookup("m"))
    }

    @Test fun onlyExportedEquationsUnfoldInDependentClients() {
        val store = ModuleInstallation()
        val alias = LName("m.Alias")
        val value = LName("client.value")
        fun publish(transparent: Boolean) = store.install("m") {
            define(UncheckedDeclaration(alias, type(1), type(0)), exportEquation = transparent)
        }
        fun client(dependency: CheckedModule) = store.install("client", listOf(dependency)) {
            define(UncheckedDeclaration(value, LymTerm.Const(alias), prop()))
        }
        assertFailsWith<CoreKernelException> {
            store.install("multipleFiles") {
                define(UncheckedDeclaration(alias, type(1), type(0)))
                finishFile()
                define(UncheckedDeclaration(value, LymTerm.Const(alias), prop()))
            }
        }
        assertNull(store.lookup("multipleFiles"))
        assertFailsWith<CoreKernelException> { client(publish(false)) }
        assertEquals(LymTerm.Const(alias), client(publish(true)).typeOf(value))
    }

    @Test fun discardedFileCanRetryAfterASiblingClosesItsScope() {
        val store = ModuleInstallation()
        val alias = LName("pkg.Alias")
        val result = LName("pkg.result")
        val tentative = LName("pkg.beforeReference")
        val checked = store.install("pkg") {
            fun InstallationTransaction.client() {
                define(UncheckedDeclaration(tentative, type(0), prop()))
                define(UncheckedDeclaration(result, LymTerm.Const(alias), prop()))
            }
            assertFailsWith<CoreKernelException> { file { client() } }
            assertNull(environment.lookup(tentative))
            file { define(UncheckedDeclaration(alias, type(1), type(0)), exportEquation = true) }
            file(setOf(alias)) { client() }
            assertNull(store.lookup("pkg"))
        }
        assertEquals(setOf(alias, tentative, result), checked.exports)
    }

    @Test fun onlyPublishedPreludeTheoremsCanEnterWithoutLocalEvidence() {
        val store = ModuleInstallation()
        val name = LName("base.identity")
        val proposition = LymTerm.Pi(prop(), LymTerm.Pi(bound(0), bound(1)))
        val signature = UncheckedDeclaration(name, proposition)
        assertFailsWith<CoreKernelException> {
            store.installBundledPrelude("<prelude>") { theorem(signature) }
        }
        assertFailsWith<CoreKernelException> {
            store.installBundledPrelude("<prelude>", PreludeOrigin.PUBLICATION) {
                theorem(signature.copy(type = type(0)))
            }
        }
        assertNull(store.lookup("<prelude>"))
        val published = store.installBundledPrelude("<prelude>", PreludeOrigin.PUBLICATION) {
            sourceFile(emptySet()).declaration { theorem(signature) }
        }
        assertEquals(proposition, published.typeOf(name))
        assertNull(published.localDeclarationEvidence(name))
        val claim = LName("customer.claim")
        val customer = store.install("customer", listOf(published)) {
            theorem(UncheckedDeclaration(claim, proposition, LymTerm.Const(name)))
        }
        val replay = customer.replayDependencies(claim)
        assertEquals(setOf(name), replay.opaqueTheorems)
        assertEquals(setOf(claim), replay.certificates.keys)
        assertEquals(emptySet(), replay.axioms)
    }

    @Test fun proofCandidatesMustRespectEachFilesSelectedDeclarations() {
        val store = ModuleInstallation()
        val identity = LymTerm.Pi(prop(), LymTerm.Pi(bound(0), bound(1)))
        val evidence = LymTerm.Lam(prop(), LymTerm.Lam(bound(0), bound(0)))
        val selected = LName("base.selected")
        val other = LName("base.other")
        val sibling = LName("pkg.sibling")
        val claim = LName("pkg.claim")
        val base = store.install("base", explicitAxioms = setOf(other)) {
            theorem(UncheckedDeclaration(selected, identity, evidence))
            define(UncheckedDeclaration(other, identity, trusted = true))
        }
        val result = store.install("pkg", listOf(base)) {
            file { theorem(UncheckedDeclaration(sibling, identity, evidence), exported = false) }
            for (inaccessible in listOf(other, sibling, claim)) {
                assertFailsWith<CoreKernelException> {
                    file(setOf(selected)) {
                        theorem(UncheckedDeclaration(claim, identity, LymTerm.Const(inaccessible)))
                    }
                }
                assertNull(environment.lookup(claim))
            }
            val shared = mutableSetOf(sibling)
            val imports = mutableSetOf(selected)
            val client = sourceFile(imports, sharedNames = shared)
            imports.clear()
            imports.add(other)
            client.declaration {
                theorem(UncheckedDeclaration(claim, identity, LymTerm.Const(selected)))
            }
            assertEquals(setOf(sibling), shared)
            val peer = sourceFile(sharedNames = shared)
            shared.clear()
            shared.add(other)
            for (file in listOf(client, peer)) {
                assertFailsWith<CoreKernelException> {
                    file.declaration { theorem(UncheckedDeclaration(LName("pkg.hidden"), identity, LymTerm.Const(other))) }
                }
            }
            assertFailsWith<CoreKernelException> {
                peer.declaration { theorem(UncheckedDeclaration(LName("pkg.leak"), identity, LymTerm.Const(claim))) }
            }
            peer.declaration { theorem(UncheckedDeclaration(LName("pkg.use"), identity, LymTerm.Const(sibling))) }
        }
        result.replay(claim)
    }

    @Test fun aVisibleEquationDoesNotGrantDirectUseOfItsAxiom() {
        val store = ModuleInstallation()
        val identity = LymTerm.Pi(prop(), LymTerm.Pi(bound(0), bound(1)))
        val hidden = LName("base.hidden")
        val published = LName("base.published")
        val claim = LName("client.claim")
        val base = store.install("base", explicitAxioms = setOf(hidden)) {
            define(UncheckedDeclaration(hidden, identity, trusted = true), exported = false)
            define(UncheckedDeclaration(published, identity, LymTerm.Const(hidden)), exportEquation = true)
        }
        val error = assertFailsWith<CoreKernelException> {
            store.install("client", listOf(base)) {
                val forged = LymTerm.Let(identity, LymTerm.Const(published), LymTerm.Const(hidden))
                theorem(UncheckedDeclaration(claim, identity, forged))
            }
        }
        assertContains(error.message.orEmpty(), "declaration '$hidden' is not visible")
        val client = store.install("client", listOf(base)) {
            theorem(UncheckedDeclaration(claim, identity, LymTerm.Const(published)))
        }
        assertEquals(setOf(hidden), client.replayDependencies(claim).axioms)
    }

    @Test fun replayUsesTheOriginalConversionScopeWithoutOpeningItToClients() {
        val store = ModuleInstallation()
        val alias = LName("base.Goal")
        val claim = LName("base.claim")
        val goal = LymTerm.Const(alias)
        val evidence = LymTerm.Lam(prop(), LymTerm.Lam(bound(0), bound(0)))
        val base = store.install("base") {
            file {
                define(UncheckedDeclaration(alias, prop(), LymTerm.Pi(prop(), LymTerm.Pi(bound(0), bound(1)))))
                theorem(UncheckedDeclaration(claim, goal, evidence))
            }
        }
        base.replay(claim)
        assertFailsWith<CoreKernelException> {
            store.install("client", listOf(base)) {
                file(setOf(alias)) { theorem(UncheckedDeclaration(LName("client.claim"), goal, evidence)) }
            }
        }
    }

    @Test fun axiomQueryFollowsCheckedProofsAndPrivateDefinitions() {
        val store = ModuleInstallation()
        val identity = LymTerm.Pi(prop(), LymTerm.Pi(bound(0), bound(1)))
        val used = LName("m.used")
        val unused = LName("m.unused")
        val helper = LName("m.helper")
        val first = LName("m.first")
        val last = LName("m.last")
        val checked = store.install("m", explicitAxioms = setOf(used, unused)) {
            define(UncheckedDeclaration(used, identity, trusted = true))
            define(UncheckedDeclaration(unused, identity, trusted = true))
            define(UncheckedDeclaration(helper, identity, LymTerm.Const(used)), exported = false)
            theorem(UncheckedDeclaration(first, identity, LymTerm.Const(helper)))
            theorem(UncheckedDeclaration(last, identity, LymTerm.Const(first)))
        }
        assertEquals(setOf(used, unused), checked.trustedAxioms)
        assertEquals(setOf(used), checked.axiomsOf(last))
        assertEquals(setOf(unused), checked.axiomsOf(unused))
        assertNull(checked.axiomsOf(helper))
    }

    @Test fun sourceFilesInterleaveWithoutSharingLocalConversionScopes() {
        val store = ModuleInstallation()
        val goalName = LName("pkg.Goal")
        val b = LName("pkg.fromB")
        val a = LName("pkg.fromA")
        val goal = LymTerm.Const(goalName)
        val proposition = LymTerm.Pi(prop(), LymTerm.Pi(bound(0), bound(1)))
        val evidence = LymTerm.Lam(prop(), LymTerm.Lam(bound(0), bound(0)))
        val checked = store.install("pkg") {
            val first = sourceFile(setOf(b))
            val second = sourceFile(setOf(goalName))
            first.declaration { define(UncheckedDeclaration(goalName, prop(), proposition)) }
            assertFailsWith<CoreKernelException> {
                second.declaration { theorem(UncheckedDeclaration(a, goal, evidence)) }
            }
            second.declaration { theorem(UncheckedDeclaration(b, LymTerm.Pi(goal, goal), LymTerm.Lam(goal, bound(0)))) }
            first.declaration { theorem(UncheckedDeclaration(a, goal, LymTerm.App(LymTerm.Const(b), evidence))) }
        }
        checked.replay(a)
        checked.replay(b)
    }

    @Test fun aStaleWriterCannotOverwriteAConcurrentCommit() {
        val store = ModuleInstallation()
        lateinit var current: CheckedModule
        assertFailsWith<CoreKernelException> {
            store.install("m") {
                current = store.install("m") { inductive(family) }
            }
        }
        assertSame(current, store.lookup("m"))
    }
}
