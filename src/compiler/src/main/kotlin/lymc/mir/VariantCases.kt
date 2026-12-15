package lymc.mir

/**
 * One view of a finite constructor table. Fields can name other families in
 * the block. Following an edge just changes the selected row of the table.
 */
class VariantCases<C : Any>(selected: List<C>, companions: Map<String, List<C>> = emptyMap()) {
    val selected: List<C> = java.util.List.copyOf(selected)
    val companions: Map<String, List<C>> = if (companions.isEmpty()) emptyMap() else
        java.util.Collections.unmodifiableMap(companions.toSortedMap().mapValues { java.util.List.copyOf(it.value) })
    val allConstructors: Sequence<C> get() = selected.asSequence() + companions.values.asSequence().flatten()

    fun peer(owner: String, target: String): VariantCases<C> {
        require(owner !in companions && target in companions) { "unknown variant peer '$target' of '$owner'" }
        return VariantCases(companions.getValue(target), companions - target + (owner to selected))
    }

    fun <T : Any> map(convert: (C) -> T): VariantCases<T> =
        VariantCases(selected.map(convert), companions.mapValues { (_, cases) -> cases.map(convert) })

    fun validate(classifier: String, name: (C) -> String, peers: (C) -> List<String>) {
        require(classifier !in companions && companions.keys.none(String::isBlank)) { "invalid variant family table" }
        val names = mutableSetOf<String>()
        fun check(cases: List<C>, owner: String) {
            require(cases.isNotEmpty()) { "a variant needs a constructor" }
            for (case in cases) {
                require(names.add(name(case))) { "duplicate variant constructor '${name(case)}'" }
                for (target in peers(case)) {
                    require(target != owner && (target in companions || target == classifier)) { "invalid variant peer '$target'" }
                }
            }
        }
        check(selected, classifier)
        for ((owner, cases) in companions) check(cases, owner)
    }

    override fun equals(other: Any?): Boolean =
        other is VariantCases<*> && selected == other.selected && companions == other.companions

    override fun hashCode(): Int = 31 * selected.hashCode() + companions.hashCode()
}
