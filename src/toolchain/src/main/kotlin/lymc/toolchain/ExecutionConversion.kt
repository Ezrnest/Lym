package lymc.toolchain

import lymc.installation.CheckedExecutionConversion

/** Resolve the three exported declarations before asking the theorem's publication to check their equality. */
fun CheckedCompilation.checkExecutionConversion(
    entry: String, implementation: String, theorem: String,
): CheckedExecutionConversion {
    val source = selectExport(entry)
    val target = selectExport(implementation)
    val proof = selectExport(theorem)
    return proof.owner.checkExecutionConversion(source.name, target.name, proof.name)
}
