package lymc.cli.check

import java.io.PrintStream
import java.nio.file.Path
import lymc.frontend.ContextTrace
import lymc.frontend.Diagnostic
import lymc.frontend.SourceSpan
import lymc.frontend.TacticTrace
import lymc.toolchain.CheckedCompilation
import lymc.toolchain.DeclarationWork
import lymc.toolchain.LogicObservations
import lymc.toolchain.ProofReplaySummary

internal fun renderCheckReport(
    compilation: CheckedCompilation? = null,
    diagnostic: Diagnostic? = null,
    includeWork: Boolean = false,
    observations: LogicObservations? = null,
    replay: ProofReplaySummary? = null,
    declarationWork: List<DeclarationWork>? = null,
): String = jsonObject(
    "schemaVersion" to "2",
    "stage" to jsonString("check"),
    "passed" to (diagnostic == null).toString(),
    "diagnostics" to jsonArray(listOfNotNull(diagnostic?.let {
        jsonObject("code" to jsonString(it.code), "severity" to jsonString(it.severity.name.lowercase()),
            "message" to jsonString(it.message), "span" to spanJson(it.span))
    })),
    "packages" to jsonArray(compilation?.packages.orEmpty().sortedBy { it.name }.map { pkg ->
        jsonObject("name" to jsonString(pkg.name), "module" to jsonString(pkg.module.name),
            "exports" to jsonStrings(pkg.names.keys.sorted()))
    }),
    "kernelRules" to jsonStrings(compilation?.modules.orEmpty().flatMap { it.kernelRules }.distinct().sorted()),
    "trustSummary" to jsonObject(
        "entries" to trustEntries(compilation?.trustedAxioms().orEmpty()),
        "executionTargets" to jsonArray(compilation?.nativeTargets.orEmpty().toSortedMap().values.map { target ->
            jsonObject(
                "target" to jsonString(target.name),
                "identity" to jsonString(target.identity),
                "sourceAxioms" to jsonStrings(target.sourceAxioms.sorted().map { it.value }),
                "nativeBindings" to jsonArray(target.bindings.sortedBy { it.name }.map { binding ->
                    jsonObject(
                        "binding" to jsonString(binding.name),
                        "assumption" to jsonString(binding.assumption.value),
                        "reference" to jsonString(binding.reference.name.value),
                        "entry" to jsonString("${binding.owner}#${binding.method}"),
                        "candidateDescriptors" to jsonStrings(binding.descriptors),
                        "artifact" to jsonString(binding.artifact.toString()),
                        "artifactSha256" to jsonString(binding.sha256),
                        "span" to spanJson(binding.span),
                    )
                }),
            )
        }),
    ),
    "trustedInterfacePublications" to jsonArray(compilation?.trustedInterfacePublications().orEmpty().map { publication ->
        jsonObject("module" to jsonString(publication.module), "sha256" to jsonString(publication.sha256),
            "interfaceSha256" to jsonString(publication.interfaceSha256))
    }),
    "moduleChecks" to jsonArray(compilation?.let { moduleChecks(it, includeWork) }.orEmpty()),
    *listOfNotNull(
        observations?.dependencyReads?.let { "dependencyReads" to jsonStrings(it) },
        observations?.tacticTrace?.let { "tacticTrace" to jsonArray(it.map(::tacticJson)) },
        observations?.contextTrace?.let { "contextTrace" to jsonArray(it.map(::contextJson)) },
        declarationWork?.let { events -> "declarationWork" to jsonArray(events.map { event ->
            jsonObject("module" to jsonString(event.module),
                "action" to jsonString(if (event.replayed) "replay" else "elaborate"),
                "declaration" to (event.name?.value?.let(::jsonString) ?: "null"))
        }) },
        replay?.let { "proofReplay" to jsonObject(
            "target" to jsonString(it.name), "type" to jsonString(it.type), "typeSha256" to jsonString(it.typeSha256),
            "certificates" to it.certificates.toString(), "opaque" to jsonStrings(it.opaque), "axioms" to jsonStrings(it.axioms),
        ) },
    ).toTypedArray(),
)

internal fun PrintStream.printObservations(observations: LogicObservations?) {
    observations?.dependencyReads?.forEach(::println)
    observations?.tacticTrace?.forEach(::printTacticTrace)
    observations?.contextTrace?.forEach(::printContextTrace)
}

private fun contextJson(trace: ContextTrace) = jsonObject(
    "span" to spanJson(trace.span), "kind" to jsonString(trace.kind), "target" to jsonString(trace.target),
    "via" to jsonStrings(trace.via), "result" to jsonString(trace.result), "choices" to jsonStrings(trace.choices),
    "scopes" to jsonArray(trace.scopes.map { visit ->
        jsonObject(
            "depth" to visit.depth.toString(), "bindings" to visit.bindings.toString(),
            "parentEdges" to visit.parentEdges.toString(), "rules" to visit.rules.toString(),
            "attempts" to visit.attempts.toString(), "candidates" to visit.candidates.toString(),
        )
    }),
)

private fun PrintStream.printContextTrace(trace: ContextTrace) {
    val via = if (trace.via.isEmpty()) "" else trace.via.joinToString(" -> ", " via ")
    println("${trace.span} context ${trace.kind} ${trace.target}$via ${trace.result} choices=${trace.choices}")
    for (visit in trace.scopes) {
        println("  depth=${visit.depth} bindings=${visit.bindings} parentEdges=${visit.parentEdges} " +
            "rules=${visit.rules} attempts=${visit.attempts} candidates=${visit.candidates}")
    }
}

private fun tacticJson(trace: TacticTrace) = jsonObject(
    "span" to spanJson(trace.span), "tactic" to jsonString(trace.tactic), "result" to jsonString(trace.result),
    "generation" to trace.generation.toString(), "output" to trace.output.toString(), "execution" to trace.execution.toString(),
    "peakSavedBranches" to trace.peakSavedBranches.toString(),
    "events" to jsonArray(trace.events.map { event ->
        jsonObject(
            "operation" to jsonString(event.operation), "target" to jsonString(event.target),
            "position" to event.position.toString(), "goalCount" to event.goalCount.toString(),
            "branch" to (event.branch?.let(::jsonString) ?: "null"),
            "savedBranch" to (event.savedBranch?.toString() ?: "null"),
            "groups" to jsonArray(event.groups.map { group ->
                jsonObject("name" to jsonString(group.name), "members" to jsonStrings(group.members))
            }),
            "rules" to jsonStrings(event.rules),
        )
    }),
)

private fun PrintStream.printTacticTrace(trace: TacticTrace) {
    println("${trace.span} @${trace.tactic} ${trace.result} generation=${trace.generation} " +
        "output=${trace.output} execution=${trace.execution} peakSavedBranches=${trace.peakSavedBranches}")
    for (event in trace.events) {
        val groups = event.groups.joinToString(" ") { "${it.name}=${it.members}" }
        val branch = event.branch?.let { " in $it" }.orEmpty()
        val saved = event.savedBranch?.let { " #$it" }.orEmpty()
        val rules = if (event.rules.isEmpty() && event.operation != "matchRules") "" else " rules=${event.rules}"
        println("  ${event.operation}$saved${if (groups.isEmpty()) "" else " $groups"}$rules " +
            "goal ${event.position}/${event.goalCount}$branch ${event.target}")
    }
}

fun renderJvmPublication(
    interfaceOutput: Path, interfaceDigest: String, publication: String, output: Path, digest: String, trustedAxioms: List<String>,
): String = jsonObject(
    "schemaVersion" to "2",
    "stage" to jsonString("publish-jvm"),
    "passed" to "true",
    "interface" to jsonString(interfaceOutput.toString()),
    "interfaceSha256" to jsonString(interfaceDigest),
    "publication" to jsonString(publication),
    "jar" to jsonString(output.toString()),
    "sha256" to jsonString(digest),
    "trustSummary" to jsonObject("entries" to trustEntries(trustedAxioms), "executionTargets" to "[]"),
)

private fun trustEntries(axioms: List<String>): String = jsonArray(axioms.map {
    jsonObject("kind" to jsonString("axiom"), "detail" to jsonString(it))
})

internal fun PrintStream.printCheckedPackages(compilation: CheckedCompilation) {
    for (pkg in compilation.packages) {
        println("checked ${pkg.name.ifEmpty { "<root>" }}; exports=${pkg.names.keys.sorted()}; axioms=${pkg.module.trustedAxioms.sorted()}")
    }
}

internal fun PrintStream.printCheckWork(compilation: CheckedCompilation) {
    println("rebuilt=${compilation.rebuiltModules}; reused=${compilation.reusedModules}; " +
        "restored=${compilation.restoredModules}; published=${compilation.publishedModules}")
    if (compilation.importedPackages.isNotEmpty()) println("imported=${compilation.importedPackages}")
    for ((name, work) in compilation.moduleWork.toSortedMap()) {
        println("work $name: elaborationAttempts=${work.elaborationAttempts}; " +
            "generatedContractConditions=${work.generatedContractConditions}; cachePublications=${work.cachePublications}; " +
            "replayedProofGroups=${work.replayedProofGroups}")
    }
    for ((name, failure) in compilation.artifactRejections.toSortedMap()) {
        val detail = failure.detail?.lineSequence()?.joinToString(" ") { it.trim() }
        println("discarded $name: ${failure.reason}" + (detail?.let { " ($it)" } ?: ""))
    }
}

private fun moduleChecks(compilation: CheckedCompilation, includeWork: Boolean): List<String> {
    val rebuilt = compilation.rebuiltModules.toSet()
    val reused = compilation.reusedModules.toSet()
    val restored = compilation.restoredModules.toSet()
    val published = compilation.publishedModules.toSet()
    val rejected = compilation.rejectedArtifacts
    return compilation.moduleWork.toSortedMap().map { (name, work) ->
        val fields = mutableListOf(
            "module" to jsonString(name),
            "rebuilt" to (name in rebuilt).toString(),
            "reused" to (name in reused).toString(),
            "restored" to (name in restored).toString(),
            "published" to (name in published).toString(),
            "artifactFallback" to (rejected[name]?.name?.lowercase()?.let(::jsonString) ?: "null"),
        )
        if (includeWork) fields += listOf(
            "elaborationAttempts" to work.elaborationAttempts.toString(),
            "generatedContractConditions" to work.generatedContractConditions.toString(),
            "cachePublications" to work.cachePublications.toString(),
            "replayedProofGroups" to work.replayedProofGroups.toString(),
        )
        jsonObject(*fields.toTypedArray())
    }
}

private fun spanJson(span: SourceSpan?): String = span?.let {
    jsonObject(
        "sourcePath" to (it.sourcePath?.let(::jsonString) ?: "null"),
        "startOffset" to it.start.offset.toString(), "endOffset" to it.end.offset.toString(),
        "line" to it.start.line.toString(), "column" to it.start.column.toString(),
        "endLine" to it.end.line.toString(), "endColumn" to it.end.column.toString(),
    )
} ?: "null"

private fun jsonArray(values: List<String>): String = values.joinToString(",", "[", "]")

private fun jsonStrings(values: List<String>): String = jsonArray(values.map(::jsonString))
