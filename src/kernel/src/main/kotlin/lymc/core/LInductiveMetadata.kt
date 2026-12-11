package lymc.core

internal fun LInductiveClass.sameMetadataAs(other: LInductiveClass): Boolean {
    if (this === other) return true
    if ((this is LRecordClass) != (other is LRecordClass)) return false
    if (declaration != other.declaration ||
        constructors != other.constructors ||
        parameterCount != other.parameterCount ||
        !recursor.sameMetadataAs(other.recursor) ||
        !(nestedRecursor?.let { ours -> other.nestedRecursor?.let(ours::sameMetadataAs) == true }
            ?: (other.nestedRecursor == null))
    ) {
        return false
    }
    if (this is LRecordClass && other is LRecordClass) {
        return constructorName == other.constructorName &&
            fieldNames == other.fieldNames &&
            projectionNames == other.projectionNames
    }
    return true
}

internal fun CoreRecursor.sameMetadataAs(other: CoreRecursor): Boolean =
    this === other ||
        declaration == other.declaration &&
        inductiveName == other.inductiveName &&
        parameterCount == other.parameterCount &&
        indexCount == other.indexCount &&
        blockInductiveNames == other.blockInductiveNames &&
        constructorCases == other.constructorCases &&
        motiveLevelParameter == other.motiveLevelParameter &&
        motivePolicy == other.motivePolicy &&
        nestedSpines == other.nestedSpines
