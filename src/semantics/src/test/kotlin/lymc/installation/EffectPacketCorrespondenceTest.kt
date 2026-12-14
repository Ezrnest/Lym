package lymc.installation

import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedInductive
import lymc.core.bound
import lymc.core.lccInductive
import lymc.core.lccTerm
import lymc.core.level
import lymc.core.max
import lymc.core.prop
import lymc.core.type
import lymc.core.weaken
import lymc.signature.CallPhase
import lymc.signature.CallRequirement
import lymc.signature.CallableSignature
import lymc.signature.NominalFieldName
import lymc.sir.CallableContract
import lymc.sir.CallableGuarantees
import lymc.sir.EffectArgumentTelescope
import lymc.sir.EffectCallOperands
import lymc.sir.EffectCallbackType
import lymc.sir.EffectEntryObservation
import lymc.sir.EffectEntryPath
import lymc.sir.EffectRequirement
import lymc.sir.EffectValuePacket
import lymc.sir.NominalFieldOperand
import lymc.sir.RecordFieldBinding
import lymc.sir.SirHeapProjection
import lymc.sir.withoutVirtualReceiver

class EffectPacketCorrespondenceTest {
    @Test fun callbackRepliesOpenOnlyDataProjectionsAndPreserveTheAmbientScope() {
        val nat = LymTerm.Const(CorePrelude.NAT)
        val parameters = listOf("x", "y").map { CoreBinding(it, nat) to level(0) }
        fun stable(goal: LymTerm, proof: LymTerm) = CorePrelude.eqType(goal, proof, proof, level(0))
        // The telescope is outer, x, y, agrees, stable. The reply adds its own local binder.
        val agrees = CorePrelude.eqType(nat, bound(1), bound(2))
        val requirements = listOf(EffectRequirement("agrees", agrees),
            EffectRequirement("stable", stable(agrees.weaken(1), bound(0))))
        fun reply(outer: LymTerm, x: LymTerm, y: LymTerm) =
            LymTerm.Pi("local", CorePrelude.eqType(nat, x, outer), LymTerm.App(LymTerm.Const(LName("fixture.Box")), y.weaken(1)))
        val signature = EffectCallbackType.Signature(parameters, reply(bound(2), bound(1), bound(0)), level(0), requirements)
        val accessor = RecordFieldBinding.Companion::accessorName
        val recovered = assertNotNull(EffectCallbackType.shape(signature.handleType(accessor)))
        assertEquals(requirements, recovered.requirements)
        val zero = LymTerm.Const(CorePrelude.ZERO)
        val specialized = recovered.instantiate(listOf(zero))
        val goal = CorePrelude.eqType(nat, bound(1), zero)
        assertEquals(stable(goal.weaken(1), bound(0)), specialized.requirements.last().proposition)
        assertEquals(reply(zero, bound(2), bound(0)), specialized.resultFor(listOf(bound(2), bound(0))))

        val fields = specialized.weaken(1).unpack(bound(0), accessor)
        val hidden = stable(CorePrelude.eqType(nat, fields.first(), zero), fields[2])
        assertNull(specialized.withResult(LymTerm.Pi("hidden", hidden, nat)))
    }

    @Test fun anAppliedSlotResultKeepsItsOuterElementTypeAndInnerValueIndex() {
        val stored = LymTerm.Const(LName("fixture.Stored"))
        fun result(type: LymTerm, index: LymTerm) = LymTerm.App(LymTerm.App(stored, type), index)

        // The source scope is A, receiver, next. The slot result lives in A, next.
        val source = result(bound(2), bound(0))
        assertEquals(result(bound(1), bound(0)), source.withoutVirtualReceiver(1))
        assertNull(result(bound(2), bound(1)).withoutVirtualReceiver(1))
    }

    @Test fun anEmptyPacketHasNoCarriedOperands() {
        fun reject(message: String): Nothing = throw CoreKernelException(message)
        val check = EffectPacketCorrespondence({ error("empty packets have no projections") },
            { _, _, _ -> error("empty packets have no fields") }, ::reject)
        assertEquals(emptyList(), check.packetValues(EffectCallOperands.pack(emptyList(), emptyList()), emptyList()))
        assertFailsWith<CoreKernelException> { check.packetValues(bound(0), emptyList()) }
    }

    @Test fun anErasedIndexKeepsItsCheckedSortWhenMovedIntoTheLogicalPacket() {
        val kernel = LymKernel.create()
        val u = CoreLevel.Param(0)
        val v = CoreLevel.Param(1)
        val pair = LName("lym.core.Pair")
        val pairType = lccTerm { pi("A", sort(u)) { pi("B", sort(v)) { sort(level(1).max(u.max(v))) } } }
        kernel.checkInductive(lccInductive(pair.value, pairType, parameterCount = 2, universeParameters = listOf(u.id, v.id)) {
            constructor(pair.child("intro").value, pi("A", sort(u)) { pi("B", sort(v)) {
                pi("first", "A".v) { pi("second", "B".v) { const(pair, u, v)("A".v, "B".v) } }
            } })
        })

        val indexDomain = bound(0)
        val valueDomain = bound(1)
        val authoredContext = CoreContext.empty.extend("A", LymTerm.Sort(u))
        val indexSort = assertIs<LymTerm.Sort>(kernel.infer(authoredContext, indexDomain)).level
        val projection = SirHeapProjection.Field(NominalFieldName(LName("fixture.Cell"), "contents"))
        val observation = EffectEntryObservation(0, projection, bound(2), indexSort)
        val authored = EffectArgumentTelescope(listOf(valueDomain), emptyList(),
            typeParameters = listOf(CoreBinding("A", LymTerm.Sort(u)), CoreBinding("index", indexDomain)),
            parameterSorts = listOf(indexSort), entryObservations = listOf(observation)).withValueIndexSorts(listOf(indexSort))

        val specialized = authored.atUniverses(mapOf(u.id to level(2)))
        val (packet, _) = specialized.moveValueIndices(listOf(bound(0)), valueDomain, listOf(1))
        val scope = CoreContext.empty.extend("A", type(1)).extend("index", bound(0)).extend("value", bound(1))
            .extend("observed", bound(2))
        val entered = packet.weakenAmbient(3)
        fun accessor(field: LName): LName = error("packing does not read '$field'")
        val type = entered.argumentType(::accessor)
        assertEquals(listOf(level(2), level(2)), type.constantApplication()?.first?.levels)
        assertEquals(observation.copy(type = bound(5), sort = level(2)), entered.entryObservations.single())
        val operands = listOf(bound(2), bound(1), bound(0))
        kernel.checkTerm(scope, entered.pack(operands, ::accessor), type)
        val decoded = entered.decodeOperands(operands)
        assertEquals(listOf(bound(2)), decoded.valueIndices)
        assertEquals(listOf(bound(1)), decoded.values)
        assertEquals(listOf(bound(0)), decoded.observations)
        assertEquals(listOf(bound(1), bound(0)), decoded.declarationOperands)
    }

    @Test fun observationsPrecedeProofsAndStayOutsideTheAuthoredResultTelescope() {
        val nat = LymTerm.Const(CorePrelude.NAT)
        val projection = SirHeapProjection.Field(NominalFieldName(LName("fixture.Cell"), "contents"))
        val observation = EffectEntryObservation(0, projection, nat, level(1))
        val premise = EffectRequirement("matches", CorePrelude.eqType(nat, bound(0), bound(1), level(1)))
        val telescope = EffectArgumentTelescope(listOf(nat, nat), listOf(premise), entryObservations = listOf(observation))
        val operands = listOf(bound(3), bound(2), bound(1), bound(0))
        fun accessor(field: LName): LName = field.child("\$accessor")
        val packed = telescope.pack(operands, ::accessor)
        val recovered = telescope.checkedConstructorArguments(packed, ::accessor, { term, head, arity ->
            val application = checkNotNull(term.constantApplication())
            assertEquals(head, application.first)
            assertEquals(arity, application.second.size)
            application.second
        }, { error(it) })
        assertEquals(operands, recovered)
        val decoded = telescope.decodeOperands(recovered)
        assertEquals(operands.take(2), decoded.values)
        assertEquals(listOf(operands[2]), decoded.observations)
        assertEquals(operands, decoded.declarationOperands)
        assertEquals(operands.take(2), decoded.workerValues)
        assertEquals(listOf(3), telescope.proofSlots)

        val result = telescope.resultFamily(bound(1), ::accessor)
        assertEquals(telescope.unpack(bound(0), ::accessor).first(), result.body)
        assertEquals(bound(3), telescope.resultInWorkerScope(bound(1)))
        val slot = assertNotNull(telescope.virtualArguments())
        assertEquals(listOf(observation), slot.entryObservations)
        assertEquals(listOf(nat), slot.parameterTypes)
        val slotOperands = slot.decodeOperands(operands.drop(1))
        assertEquals(listOf(operands[1]), slotOperands.values)
        assertEquals(listOf(operands[2]), slotOperands.observations)
        assertEquals(listOf(2), slot.proofSlots)

        val indexedType = LymTerm.Const(LName("fixture.Indexed"))
        val dependent = EffectArgumentTelescope(listOf(nat, nat), listOf(premise),
            entryObservations = listOf(observation.copy(type = LymTerm.App(indexedType, bound(1)))))
        assertNull(dependent.virtualArguments())
        val captured = dependent.captureFirst(bound(2))
        val specialized = observation.copy(type = LymTerm.App(indexedType, bound(3)))
        assertEquals(specialized, captured.entryObservations.single())
        assertEquals(listOf(nat, specialized.type, premise.proposition), captured.workerDomains)
    }

    @Test fun checksAnImportedObservationAgainstItsAuthoredReceiverAndProjection() {
        val kernel = LymKernel.create()
        val receiver = LymTerm.Const(LName("fixture.Cell"))
        val value = LymTerm.Const(LName("fixture.Value"))
        val ready = LymTerm.Const(LName("fixture.Ready"))
        for (domain in listOf(receiver, value)) kernel.checkInductive(UncheckedInductive(domain.name, type(0), emptyList()))
        kernel.checkInductive(UncheckedInductive(ready.name, LymTerm.Pi(value, prop()), emptyList(), parameterCount = 1))
        val field = NominalFieldName(receiver.name, "contents")
        val projection = SirHeapProjection.Field(field)
        val signature = CallableSignature(CallPhase.EFFECTFUL, 0, 1, listOf(CallRequirement("ready", true)))
        val layouts = HeapObservationLayouts({ _, requested, actual ->
            assertEquals(field, requested)
            assertEquals(receiver, actual)
            NominalFieldOperand(field, value, value, value)
        }, { _, _ -> null })
        val premise = LymTerm.App(ready, bound(0))
        fun admit(path: EffectEntryPath, domain: LymTerm, result: LymTerm = value): CheckedEffectInterface {
            val type = LymTerm.Pi(receiver, LymTerm.Pi(domain, LymTerm.Pi(premise, result)))
            val contract = CallableContract.effect(type, signature, CallableGuarantees(false, true, false),
                null, emptyList(), entryObservations = listOf(path))
            return CheckedEffectInterface.imported(PublishedEffectSignature(LName("fixture.read"), contract, null, emptySet()),
                kernel, null, layouts)
        }
        val path = EffectEntryPath(0, projection)
        val checked = admit(path, value)
        assertEquals(1, checked.callSignature.explicitParameterCount)
        assertEquals(listOf(EffectEntryObservation(0, projection, value, level(1))), checked.arguments.entryObservations)
        assertEquals(listOf(receiver, value, premise), checked.arguments.workerDomains)
        assertEquals(value, checked.returnType)
        assertFailsWith<CoreKernelException> { admit(path.copy(parameter = 1), value) }
        assertFailsWith<CoreKernelException> { admit(path, receiver) }
        assertFailsWith<CoreKernelException> { admit(path, value, result = LymTerm.App(ready, bound(1))) }
    }

    @Test fun requiresTheActualOrderOfSameTypedCarriedValues() {
        val rank = CoreLevel.Param(0)
        val surrounding = CoreContext.empty.extend("A", LymTerm.Sort(rank))
            .extend("first", bound(0)).extend("second", bound(1))
        val domain = bound(2)
        val carried = listOf(domain, domain)
        val sorts = listOf(rank, rank)
        val state = EffectCallOperands.argumentType(carried, sorts)
        fun accessor(field: LName): LName = field.child("\$accessor")
        fun reject(message: String): Nothing = throw CoreKernelException(message)
        val check = EffectPacketCorrespondence(::accessor, { term, head, arity ->
            val (constructor, operands) = term.constantApplication() ?: reject("missing packet constructor")
            if (constructor != head || operands.size != arity) reject("different packet constructor")
            operands
        }, ::reject)
        val inner = LymTerm.Lam(domain, LymTerm.Lam(domain.weaken(1), bound(2)))
        val adapter = EffectCallOperands.packetLambda(carried, inner, ::accessor, sorts)
        val opened = check.unpackLambda(surrounding, adapter, carried, state, sorts = sorts)
        assertEquals(5, opened.context.size)
        assertEquals(bound(2), opened.body)

        val fields = EffectValuePacket(carried, sorts).unpack(bound(0), ::accessor, addedBinders = 1)
        assertEquals(domain.weaken(1), fields.first().constantApplication()?.second?.first())
        val swapped = LymTerm.Lam(state, fields.asReversed().fold(inner.weaken(1), LymTerm::App))
        val failure = assertFailsWith<CoreKernelException> {
            check.unpackLambda(surrounding, swapped, carried, state, sorts = sorts)
        }
        assertContains(failure.message.orEmpty(), "changes the carried unpacking order")

        val authored = listOf(bound(1), bound(0))
        assertEquals(authored, check.packetValues(EffectCallOperands.pack(carried, authored, sorts), carried, sorts))
        assertFailsWith<CoreKernelException> {
            check.packetValues(EffectCallOperands.pack(carried, authored), carried, sorts)
        }
    }
}
