package lymc.installation

import lymc.core.CoreBinding
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.bound
import lymc.core.type
import lymc.core.weaken
import lymc.sir.EffectCore
import lymc.sir.NominalAllocationOperand
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectTerminator
import lymc.sir.SirNormalEdge
import lymc.sir.SirValue

/** Use ordinary checked allocation to construct an address-only nominal reference. */
internal fun nominalConstructorWorker(
    name: LName, allocation: NominalAllocationOperand, typeParameters: List<CoreBinding>,
    universeParameters: List<Int>, parameterSorts: List<CoreLevel>,
): Pair<SirEffectFunction, UncheckedDeclaration> {
    val parameters = allocation.parameters
    val count = parameters.size
    val applied = allocation.weaken(count)
    val result = applied.nominalType
    val start = EffectCore.ambientBinders + typeParameters.size
    val arguments = parameters.indices.map { SirValue.Local(start + it) }
    val allocationStep = SirEffectTerminator.AllocateObject(result, arguments, SirNormalEdge(1))
    val returned = SirEffectTerminator.Return(SirValue.Local(start + count + 1))
    val parameterTypes = allocation.argumentTypes.mapIndexed { index, type -> type.weaken(index) }
    val heapUniverse = allocation.storageUniverse
    val sir = SirEffectFunction(name, parameterTypes, result,
        listOf(SirEffectBlock(null, allocationStep), SirEffectBlock(result, returned)),
        typeParameters = typeParameters, universeParameters = universeParameters, parameterSorts = parameterSorts)

    fun apply(head: LName, vararg arguments: LymTerm): LymTerm =
        arguments.fold(LymTerm.Const(head, listOf(heapUniverse)) as LymTerm, LymTerm::App)
    val system = bound(count + typeParameters.size + 1)
    val error = bound(count + typeParameters.size)
    val instance = applied.instantiate(parameters.indices.reversed().map(::bound))
    val done = apply(EffectCore.done, system.weaken(2), error.weaken(2), result.weaken(2), bound(0))
    val body = instance.bindReply(system, error, result, result, done, applied.replyAddressAt(heapUniverse), heapUniverse)
    val signature = apply(EffectCore.computation, system, error, result)
    val binders = listOf("S" to type(0), "E" to type(0)) + typeParameters.map { it.nameHint to it.type } +
        parameters.zip(parameterTypes) { parameter, type -> parameter.spelling to type }
    val type = binders.foldRight(signature) { (spelling, domain), tail -> LymTerm.Pi(spelling, domain, tail) }
    val definition = binders.foldRight(body) { (spelling, domain), tail -> LymTerm.Lam(spelling, domain, tail) }
    return sir to UncheckedDeclaration(name, type, definition, universeParameters = universeParameters)
}
