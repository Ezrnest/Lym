package lymc.installation

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import lymc.core.CoreContext
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.bound
import lymc.core.prop
import lymc.core.universeParam
import lymc.sir.EffectCallSignature
import lymc.sir.EffectCore
import lymc.sir.SirValuePost
import lymc.signature.CallPhase
import lymc.signature.CallableSignature
import lymc.sir.CallableContract
import lymc.sir.CallableGuarantees

class LinkedEffectContractsTest {
    @Test fun instantiatesARegisteredNormalPostAtTheActualArgumentAndUniverses() {
        val function = LName("fixture.forward")
        val predicate = LName("fixture.Observed")
        val declared = universeParam(0)
        val actual = universeParam(1)
        val authoredType = LymTerm.Pi("A", LymTerm.Sort(declared), LymTerm.Pi("value", bound(0), bound(1)))
        val claims = listOf(SirValuePost(applyConstant(predicate, listOf(declared), listOf(bound(2), bound(1), bound(0)))))
        val kernel = LymKernel.create()
        kernel.checkDeclaration(UncheckedDeclaration(predicate,
            LymTerm.Pi(LymTerm.Sort(declared), LymTerm.Pi(bound(0), LymTerm.Pi(bound(1), prop()))),
            trusted = true, universeParameters = listOf(0)))
        val contract = CallableContract.effect(authoredType, CallableSignature(CallPhase.EFFECTFUL, 1, 2, emptyList()),
            CallableGuarantees(pure = false, noThrow = true, terminating = false), access = null, postconditions = claims)
        val signature = PublishedEffectSignature(function, contract, nominalOwner = null, axioms = emptySet(), universeParameters = listOf(0))
        val source = CheckedEffectInterface.imported(signature, kernel, errorBound = null)
        val callee = ImportedEffectCall(function, source, null, null, null, emptyList(), emptySet(), publication = null)
        val owner = LymTerm.Const(LName("fixture.owner"))
        val selected = EffectCallSignature(function, source.arguments, source.returnType, owner, owner,
            universeParameters = source.universeParameters, contract = source.contract).instantiate(listOf(bound(1)), listOf(actual))
        assertSame(contract, selected.contract)
        val accessor: (LName) -> LName = { error("a single argument needs no projection") }
        val family = selected.resultFamily(accessor)
        val call = LinkedCallReference(owner, owner, owner, owner, family.domain, family, owner, owner,
            selected.instance, selected.arguments, authoredReturnType = selected.returnType, universe = actual)
        val normal = assertIs<LymTerm.Pi>(linkedInvocationNormalType(call, accessor))
        assertEquals(listOf(actual), assertNotNull(normal.codomain.constantApplication()).first.levels)
        assertEquals(LymTerm.Const(EffectCore.callRegistered, listOf(actual)),
            assertNotNull(call.invoke(bound(0)).constantApplication()).first)

        val signed = RegisteredValuePostLaws(call, callee, accessor)
        val observation = assertNotNull(signed.at(RegisteredProofCall(callee, bound(0), owner, call, normalLaw = null), addedBinders = 0))
        val actualPredicate = applyConstant(predicate, listOf(actual), listOf(bound(2), bound(1), bound(0)))
        assertEquals(actualPredicate, observation.predicate.body)
        val scope = CoreContext.empty.extend("A", LymTerm.Sort(actual)).extend("value", bound(0))
            .extend("result", bound(1))
        kernel.checkTerm(scope, actualPredicate, prop())
    }
}
