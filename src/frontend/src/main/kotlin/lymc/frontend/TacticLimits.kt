package lymc.frontend

/** Work allowed for each outermost source tactic invocation in a check. */
data class TacticLimits(
    val generation: Int = 65_536,
    val output: Int = 4_096,
    val execution: Int = 16_384,
) {
    init {
        require(generation > 0 && output > 0 && execution > 0) { "tactic limits must be positive integers" }
    }
}
