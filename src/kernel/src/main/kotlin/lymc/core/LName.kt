package lymc.core

/**
 * Semantic name of a checked global declaration.
 *
 * `LName` is used for checked global names and related semantic references:
 * constants, declarations, inductive families, constructors, projection owner
 * names, and elaboration-side metadata such as instance names. Local binders
 * and source identifiers remain plain strings until elaboration resolves them
 * to a global declaration or a de Bruijn local reference.
 *
 * Examples: `LName("lym.core.Nat")`, `LName("lym.core.Sigma.intro")`, `LName("theorem.addZero")`.
 *
 * @property value canonical textual form used as the current storage key.
 */
@JvmInline
value class LName(val value: String) : Comparable<LName> {
    init {
        require(value.isNotBlank()) { "LName must not be blank" }
    }

    fun child(segment: String): LName {
        require(segment.isNotBlank()) { "LName segment must not be blank" }
        return LName("$value.$segment")
    }

    override fun compareTo(other: LName): Int =
        value.compareTo(other.value)

    override fun toString(): String = value
}
