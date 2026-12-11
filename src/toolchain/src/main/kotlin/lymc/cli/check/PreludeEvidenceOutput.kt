package lymc.cli.check

import lymc.core.render
import lymc.toolchain.PreludeEvidenceReport

internal fun PreludeEvidenceReport.renderText(): String = buildString {
    appendLine("Checked ${files.size} selected Prelude sources out of $manifestSourceCount in the toolchain manifest")
    appendLine("Prelude manifest SHA-256 $manifestSha256")
    appendLine("Core evidence for $coreEvidenceCount of $declarationCount indexed declarations")
    appendLine("Trusted axioms ${trustedAxioms.sorted()}")
    if (kernelRules.isNotEmpty()) appendLine("Kernel rules: ${kernelRules.joinToString()}")
    for (file in files) {
        appendLine("${file.source} (${file.packageName}) source-text-sha256=${file.sourceTextSha256}")
        for (declaration in file.declarations) {
            val evidence = declaration.evidence
            if (evidence == null) {
                appendLine("  ${declaration.name} [no Core declaration recorded]")
            } else {
                append("  ${evidence.kind.name.lowercase()} ${declaration.name} : ${evidence.type.render()}")
                if (evidence.localProofAvailable) append(" [local proof available]")
                appendLine(" [axioms=${evidence.trustedAxioms.sorted()}]")
            }
        }
    }
}.trimEnd()

internal fun PreludeEvidenceReport.renderJson(): String = jsonObject(
    "schemaVersion" to "2",
    "sourceRoot" to (sourceRoot?.toString()?.let(::jsonString) ?: "null"),
    "manifestSha256" to jsonString(manifestSha256),
    "manifestSourceCount" to manifestSourceCount.toString(),
    "declarationCount" to declarationCount.toString(),
    "coreEvidenceCount" to coreEvidenceCount.toString(),
    "kernelRules" to kernelRules.joinToString(",", "[", "]", transform = ::jsonString),
    "trustedAxioms" to trustedAxioms.sorted().joinToString(",", "[", "]") { jsonString(it.value) },
    "files" to files.joinToString(",", "[", "]") { file ->
        jsonObject(
            "source" to jsonString(file.source),
            "origin" to jsonString(file.origin),
            "package" to jsonString(file.packageName),
            "sourceTextSha256" to jsonString(file.sourceTextSha256),
            "declarations" to file.declarations.joinToString(",", "[", "]") { declaration ->
                jsonObject(
                    "name" to jsonString(declaration.name.value),
                    "spelling" to jsonString(declaration.spelling),
                    "exported" to declaration.exported.toString(),
                    "core" to (declaration.evidence?.let { evidence ->
                        jsonObject(
                            "name" to jsonString(evidence.name.value),
                            "kind" to jsonString(evidence.kind.name.lowercase()),
                            "type" to jsonString(evidence.type.render()),
                            "localProofAvailable" to evidence.localProofAvailable.toString(),
                            "trustedAxioms" to evidence.trustedAxioms.sorted().joinToString(",", "[", "]") { jsonString(it.value) },
                        )
                    } ?: "null"),
                )
            },
        )
    },
)

internal fun jsonObject(vararg fields: Pair<String, String>): String =
    fields.joinToString(",", "{", "}") { (name, value) -> "${jsonString(name)}:$value" }

internal fun jsonString(value: String): String = buildString {
    append('"')
    for (character in value) when (character) {
        '"' -> append("\\\"")
        '\\' -> append("\\\\")
        '\n' -> append("\\n")
        '\r' -> append("\\r")
        '\t' -> append("\\t")
        else -> if (character.code < 0x20 || character.isSurrogate()) {
            append("\\u${character.code.toString(16).padStart(4, '0')}")
        } else append(character)
    }
    append('"')
}
