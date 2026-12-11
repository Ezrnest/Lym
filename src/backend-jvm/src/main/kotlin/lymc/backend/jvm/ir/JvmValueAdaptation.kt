package lymc.backend.jvm.ir

import lymc.mir.MirCallable
import lymc.mir.MirErasedType
import lymc.mir.MirResultType
import lymc.mir.applicationType

/** A checked conversion between a method's stable JVM carrier and an instantiated value. */
internal sealed interface JvmValueAdaptation {
    val from: JvmResultType
    val to: JvmResultType

    data class ThroughObject(override val from: JvmResultType, override val to: JvmResultType) : JvmValueAdaptation

    data class NominalReference(override val from: JvmEffectType.Nominal, override val to: JvmEffectType.Nominal) : JvmValueAdaptation

    data class VariantReference(override val from: JvmValueType.Variant, override val to: JvmValueType.Variant) : JvmValueAdaptation

    /** Convert between an erased instantiation and the declared slot, evaluating the input once. */
    data class Proof(override val from: JvmResultType, override val to: JvmResultType) : JvmValueAdaptation

    data class Callable(
        override val from: JvmValueType.Callable,
        override val to: JvmValueType.Callable,
        val sourceSteps: Int,
        val destinationSteps: Int,
        val arguments: List<Argument>,
        val result: JvmValueAdaptation?,
    ) : JvmValueAdaptation {
        /** Stage positions in the two callable carriers. An erased operand can be absent on one side. */
        data class Argument(val source: Int?, val destination: Int?, val adapter: JvmValueAdaptation?)
    }

    fun reverse(): JvmValueAdaptation = when (this) {
        is ThroughObject -> ThroughObject(to, from)
        is NominalReference -> NominalReference(to, from)
        is VariantReference -> VariantReference(to, from)
        is Proof -> Proof(to, from)
        is Callable -> Callable(to, from, destinationSteps, sourceSteps,
            arguments.map { Callable.Argument(it.destination, it.source, it.adapter?.reverse()) }, result?.reverse())
    }

    fun adapt(value: JvmValue): JvmValue = when (this) {
        is ThroughObject -> if (to == JvmValueType.Erased) JvmValue.ToErased(from, value) else JvmValue.FromErased(to, value)
        is NominalReference -> JvmValue.FromErased(to, JvmValue.ToErased(from, value))
        is VariantReference -> JvmValue.VariantReference(from, to, value)
        is Callable, is Proof -> JvmValue.Adapt(this, value)
    }

    companion object {
        fun between(
            from: JvmResultType, to: JvmResultType,
            instantiated: MirResultType? = null,
            declared: MirResultType? = null,
            specialize: (MirResultType) -> MirResultType = { it },
            sameNominalCarrier: (JvmEffectType.Nominal, JvmEffectType.Nominal) -> Boolean = { _, _ -> false },
        ): JvmValueAdaptation? {
            if (from == to) return null
            if (instantiated == MirErasedType) return Proof(from, to)
            if (from == JvmValueType.Erased || to == JvmValueType.Erased) return ThroughObject(from, to)
            if (from is JvmEffectType.Nominal && to is JvmEffectType.Nominal && sameNominalCarrier(from, to)) {
                return NominalReference(from, to)
            }
            if (from is JvmValueType.Variant && to is JvmValueType.Variant && from.carrierLayout == to.carrierLayout) {
                return VariantReference(from, to)
            }
            require(from is JvmValueType.Callable && to is JvmValueType.Callable) {
                "JVM call needs a supported carrier adaptation from '$from' to '$to'"
            }
            val instance = instantiated as? MirCallable
            val signature = declared as? MirCallable
            val sourceSteps = instance?.effectApplications?.takeIf { it > 0 } ?: 1
            val destinationSteps = signature?.effectApplications?.takeIf { it > 0 } ?: 1
            val source = from.applicationStages(sourceSteps)
            val destination = to.applicationStages(destinationSteps)
            val arguments = if (signature != null && signature.effectApplications > 0) {
                val (declaredParameters) = signature.applicationType(destinationSteps)
                val sourceSlots = source.indices.filter { source[it].parameter != null }.iterator()
                val destinationSlots = destination.indices.filter { destination[it].parameter != null }
                require(declaredParameters.size == destinationSlots.size)
                declaredParameters.zip(destinationSlots).map { (parameter, slot) ->
                    val actual = specialize(parameter)
                    if (actual == MirErasedType) Callable.Argument(null, slot, null)
                    else {
                        val matched = sourceSlots.next()
                        val adapter = between(checkNotNull(source[matched].parameter), checkNotNull(destination[slot].parameter),
                            actual, parameter, specialize, sameNominalCarrier)?.reverse()
                        Callable.Argument(matched, slot, adapter)
                    }
                }.also { require(!sourceSlots.hasNext()) }
            } else when {
                from.parameter == null && to.parameter == null -> emptyList()
                from.parameter != null && to.parameter != null -> listOf(Callable.Argument(0, 0,
                    between(from.parameter, to.parameter, instance?.parameter, signature?.parameter,
                        specialize, sameNominalCarrier)?.reverse()))
                from.parameter == null && to.parameter != null && instance != null -> listOf(Callable.Argument(null, 0, null))
                else -> throw IllegalArgumentException("JVM call changes a callable argument without an erased instantiation")
            }
            val result = between(source.last().result, destination.last().result,
                instance?.applicationType(sourceSteps)?.second, signature?.applicationType(destinationSteps)?.second,
                specialize, sameNominalCarrier)
            return Callable(from, to, sourceSteps, destinationSteps, arguments, result)
        }
    }
}

internal fun JvmValueType.Callable.applicationStages(steps: Int): List<JvmValueType.Callable> =
    generateSequence(this) { it.result as? JvmValueType.Callable }.take(steps).toList().also { require(it.size == steps) }
