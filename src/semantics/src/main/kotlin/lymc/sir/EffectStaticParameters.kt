package lymc.sir

import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.dataUniverse
import lymc.core.leq
import lymc.core.level
import lymc.core.max
import lymc.core.normalize
import lymc.core.succ
import lymc.core.type

/** A safe computation payload universe for a value type in the supplied sort. */
fun effectPayloadUniverse(sort: CoreLevel): CoreLevel {
    val normalized = sort.normalize()
    if (normalized.leq(level(1))) return level(0)
    val bound = normalized.dataUniverse() ?: normalized
    return if (normalized.leq(bound.succ())) bound else normalized.payloadUpperBound()
}

private fun CoreLevel.payloadUpperBound(): CoreLevel = when (this) {
    is CoreLevel.Fixed, is CoreLevel.Param -> this
    is CoreLevel.Succ -> level.payloadUpperBound().succ()
    is CoreLevel.Max -> left.payloadUpperBound().max(right.payloadUpperBound())
    is CoreLevel.IMax -> left.payloadUpperBound().max(right.payloadUpperBound())
}

/** Sort binders are type arguments regardless of whether an instance carries data. */
fun isEffectTypeParameter(domain: LymTerm): Boolean = domain is LymTerm.Sort

private fun LymKernel.effectStaticDataSort(scope: CoreContext, domain: LymTerm): CoreLevel? {
    if (domain.maxUniverseParameterId >= 0 || domain.maxLooseBVarIndex >= scope.size ||
        whnf(scope, domain) is LymTerm.Sort) return null
    val sort = whnf(scope, infer(scope, domain)) as? LymTerm.Sort ?: return null
    return sort.level.normalize().takeIf { it == level(1) }
}

fun LymKernel.isEffectStaticDataType(scope: CoreContext, domain: LymTerm): Boolean = effectStaticDataSort(scope, domain) != null

/** Erased indices have ordinary Type 0 data domains in the preceding authored prefix. */
fun LymKernel.isEffectStaticParameterDomain(scope: CoreContext, domain: LymTerm): Boolean =
    domain == type(0) || isEffectStaticDataType(scope, domain)

/** Effect callable type binders may have an open sort. Static indices retain their existing domain rule. */
fun LymKernel.isEffectCallableStaticDomain(scope: CoreContext, domain: LymTerm): Boolean =
    effectCallableStaticDomainSort(scope, domain) != null

internal fun LymKernel.effectCallableStaticDomainSort(scope: CoreContext, domain: LymTerm): CoreLevel? =
    if (domain is LymTerm.Sort) domain.level.succ().normalize() else effectStaticDataSort(scope, domain)

internal fun LymKernel.isEffectStaticParameterTelescope(parameters: List<CoreBinding>): Boolean {
    var scope = CoreContext.empty
    for (parameter in parameters) {
        if (!isEffectCallableStaticDomain(scope, parameter.type)) return false
        scope = scope.extend(parameter.nameHint, parameter.type)
    }
    return true
}
