package lymc.core

/** Reconstruct a single applicable proof constructor without reading its witness. */
internal class CoreSingletonProof private constructor(
    private val name: LName,
    private val universeCount: Int,
    private val slots: List<Int>,
    private val resultIndices: List<LymTerm>,
) {
    fun recover(
        head: LymTerm.Const,
        recursor: CoreRecursor,
        argumentAt: (Int) -> LymTerm,
        sameIndex: (LymTerm, LymTerm) -> Boolean,
    ): LymTerm? {
        val indices = (recursor.indexArgumentOffset until recursor.targetArgumentOffset).map(argumentAt)
        val fields = (0 until recursor.parameterCount).map(argumentAt) + slots.map(indices::get)
        val levels = head.levels.take(universeCount)
        val parameters = recursor.universeParameters.take(universeCount)
        for ((actual, expected) in indices.zip(resultIndices)) {
            val instantiated = if (expected is LymTerm.BVar) fields[fields.lastIndex - expected.index]
            else expected.substituteLevelParams(parameters, levels).substituteTelescope(fields)
            if (!sameIndex(actual, instantiated)) return null
        }
        return LymTerm.Const(name, levels).apps(fields)
    }

    companion object {
        fun from(family: LInductiveClass): CoreSingletonProof? {
            if ((family.type.telescope().result as? LymTerm.Sort)?.level?.normalize() != CoreLevel.Fixed(0)) return null
            val recursor = family.recursor
            val case = recursor.constructorCases.singleOrNull() ?: return null
            if (case.recursiveFields.isNotEmpty() || recursor.blockInductiveNames.size != 1) return null
            val constructor = family.constructors.singleOrNull() ?: return null
            val telescope = constructor.type.telescope()
            val result = telescope.result.applicationSpine()
            if ((result.head as? LymTerm.Const)?.name != family.name ||
                telescope.parameters.size != recursor.parameterCount + case.fieldCount ||
                result.arguments.size != recursor.parameterCount + recursor.indexCount ||
                (0 until recursor.parameterCount).any { result.arguments[it] != LymTerm.BVar(telescope.parameters.lastIndex - it) }) return null
            // The constructor keeps the original parameters, so its instantiated index telescope
            // matches exactly when all result indices equal those of the already checked target.
            val indices = result.arguments.drop(recursor.parameterCount)
            val slots = (0 until case.fieldCount).map { field ->
                indices.indexOf(LymTerm.BVar(case.fieldCount - field - 1)).takeIf { it >= 0 } ?: return null
            }
            return CoreSingletonProof(constructor.name, constructor.declaration.universeParameters.size, slots, indices)
        }
    }
}
