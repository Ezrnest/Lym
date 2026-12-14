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
import lymc.sir.EffectRequirement
import lymc.sir.NominalAllocationOperand
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectTerminator
import lymc.sir.SirNormalEdge
import lymc.sir.SirValue

/** Use ordinary checked allocation to construct an address-only nominal reference. */
internal fun nominalConstructorWorker(
    name: LName, allocation: NominalAllocationOperand, typeParameters: List<CoreBinding>,
    universeParameters: List<Int>, parameterSorts: List<CoreLevel>, requirements: List<EffectRequirement>,
): Pair<SirEffectFunction, UncheckedDeclaration> {
    val parameters = allocation.parameters
    val count = parameters.size
    val width = count + requirements.size
    val applied = allocation.weaken(width)
    val result = allocation.nominalType.weaken(count)
    val workerResult = applied.nominalType
    val start = EffectCore.ambientBinders + typeParameters.size
    val arguments = parameters.indices.map { SirValue.Local(start + it) }
    val allocationStep = SirEffectTerminator.AllocateObject(workerResult, arguments, SirNormalEdge(1))
    val returned = SirEffectTerminator.Return(SirValue.Local(start + width + 1))
    val parameterTypes = allocation.argumentTypes.mapIndexed { index, type -> type.weaken(index) }
    val heapUniverse = allocation.storageUniverse
    val sir = SirEffectFunction(name, parameterTypes, result,
        listOf(SirEffectBlock(null, allocationStep), SirEffectBlock(workerResult, returned)), requirements = requirements,
        typeParameters = typeParameters, universeParameters = universeParameters, parameterSorts = parameterSorts)

    fun apply(head: LName, vararg arguments: LymTerm): LymTerm =
        arguments.fold(LymTerm.Const(head, listOf(heapUniverse)) as LymTerm, LymTerm::App)
    val system = bound(width + typeParameters.size + 1)
    val error = bound(width + typeParameters.size)
    val instance = applied.instantiate(parameters.indices.map { bound(width - 1 - it) })
    val done = apply(EffectCore.done, system.weaken(2), error.weaken(2), workerResult.weaken(2), bound(0))
    val body = instance.bindReply(system, error, workerResult, workerResult, done, applied.replyAddressAt(heapUniverse), heapUniverse)
    val signature = apply(EffectCore.computation, system, error, workerResult)
    val binders = listOf("S" to type(0), "E" to type(0)) + typeParameters.map { it.nameHint to it.type } +
        parameters.zip(parameterTypes) { parameter, type -> parameter.spelling to type } +
        requirements.map { it.name to it.proposition }
    val type = binders.foldRight(signature) { (spelling, domain), tail -> LymTerm.Pi(spelling, domain, tail) }
    val definition = binders.foldRight(body) { (spelling, domain), tail -> LymTerm.Lam(spelling, domain, tail) }
    return sir to UncheckedDeclaration(name, type, definition, universeParameters = universeParameters)
}
