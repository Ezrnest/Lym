package lymc.core

/** A checked, unindexed uniform container with empty and head/tail constructors. */
internal data class CoreNestedSpine(
    val head: LymTerm.Const,
    val recursorName: LName,
    val empty: LName,
    val cons: LName,
    val emptyFirst: Boolean,
) {
    fun typeOf(element: LymTerm): LymTerm = head.app(element)

    fun emptyAt(element: LymTerm): LymTerm = LymTerm.Const(empty, head.levels).app(element)

    fun consAt(element: LymTerm, first: LymTerm, rest: LymTerm): LymTerm =
        LymTerm.Const(cons, head.levels).apps(listOf(element, first, rest))

    fun instantiateLevels(parameters: List<Int>, levels: List<CoreLevel>): CoreNestedSpine {
        val replacements = parameters.zip(levels).toMap()
        return copy(head = LymTerm.Const(head.name, head.levels.map { it.substituteParams(replacements) }))
    }

    companion object {
        /** The ordinary container recursor is also the traversal implementation. */
        fun checked(head: LymTerm.Const, family: LInductiveClass): CoreNestedSpine? {
            val recursor = family.recursor
            if (family.parameterCount != 1 || family.indexCount != 0 ||
                recursor.blockInductiveNames != listOf(family.name) || recursor.motivePolicy != CoreRecursorMotivePolicy.LARGE ||
                family.constructors.size != 2 || head.levels.size != family.universeParameters.size
            ) return null
            val empty = recursor.constructorCases.singleOrNull { it.fieldCount == 0 && it.recursiveFields.isEmpty() }
                ?: return null
            val cons = recursor.constructorCases.singleOrNull {
                it.fieldCount == 2 && it.recursiveFields == listOf(CoreRecursiveField(1, 2, family.name, emptyList()))
            } ?: return null
            val fields = family.constructors.single { it.name == cons.constructorName }.telescope.parameters
            val expectedTail = LymTerm.Const(family.name, family.levelArguments).app(bound(1))
            if (!fields[1].type.sameStructure(bound(0)) || !fields[2].type.sameStructure(expectedTail)) return null
            return CoreNestedSpine(head, recursor.recursorName, empty.constructorName, cons.constructorName,
                recursor.constructorCases.first() == empty)
        }
    }
}
