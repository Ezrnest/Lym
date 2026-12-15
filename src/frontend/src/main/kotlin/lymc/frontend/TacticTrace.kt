package lymc.frontend

/** One outermost source tactic invocation. Attempts are observations, never proof dependencies. */
data class TacticTrace(
    val span: SourceSpan,
    val tactic: String,
    val result: String,
    val generation: Int,
    val output: Int,
    val execution: Int,
    val peakSavedBranches: Int,
    val events: List<Event>,
) {
    data class Group(val name: String, val members: List<String>)

    data class Event(
        val operation: String,
        val target: String,
        val position: Int,
        val goalCount: Int,
        val branch: String?,
        val groups: List<Group>,
        val rules: List<String>,
        val savedBranch: Int?,
    )
}
