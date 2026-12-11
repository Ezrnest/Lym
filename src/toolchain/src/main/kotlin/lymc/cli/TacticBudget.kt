package lymc.cli

import lymc.frontend.TacticLimits

fun readTacticBudget(arguments: Iterator<String>, previous: TacticLimits?): TacticLimits {
    require(previous == null) { "--tactic-budget may be specified once" }
    val value = if (arguments.hasNext()) arguments.next() else ""
    require(value.isNotEmpty() && !value.startsWith("--")) { "missing value for --tactic-budget" }
    val parts = value.split(',', limit = 4)
    val message = "--tactic-budget requires three positive integers in generation,output,execution order"
    require(parts.size == 3) { message }
    val limits = parts.map { it.toIntOrNull()?.takeIf { limit -> limit > 0 } ?: throw IllegalArgumentException(message) }
    return TacticLimits(limits[0], limits[1], limits[2])
}
