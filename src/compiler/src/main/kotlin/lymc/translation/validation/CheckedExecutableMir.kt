package lymc.translation.validation

import lymc.installation.CheckedExecutable
import lymc.installation.RuntimeNominalClassTemplate
import lymc.installation.RuntimeNominalType
import lymc.mir.MirCallConvention
import lymc.mir.MirNominalType
import lymc.mir.MirProgram

/** A candidate function table and roots tied to their checked source entries. */
sealed interface CheckedExecutableMir {
    val program: MirProgram
    val roots: List<Int>
    val publicClasses: Set<MirNominalType>

    companion object {
        fun verifyLibraryErasure(
            entries: List<CheckedExecutable>, candidate: MirProgram, publicClasses: List<RuntimeNominalType> = emptyList(),
            nominalTemplates: List<RuntimeNominalClassTemplate> = emptyList(),
        ): CheckedExecutableMir {
            val effects = entries.filterIsInstance<CheckedExecutable.Effect>().map { it.entry }
            val pure = entries.filterIsInstance<CheckedExecutable.Pure>().map { it.libraryFunction }
            if (effects.isNotEmpty() || candidate.functions.any { it.convention == MirCallConvention.EFFECTFUL }) {
                return CheckedEffectMir.verifyLibraryErasure(effects, pure, candidate, publicClasses, nominalTemplates)
            }
            require(candidate.roots == pure.indices.toList()) { "pure library MIR changes the declared roots" }
            return CheckedMir.verifyErasure(pure.withIndex().associate { it.index to it.value }, candidate, publicClasses, nominalTemplates)
        }
    }
}
