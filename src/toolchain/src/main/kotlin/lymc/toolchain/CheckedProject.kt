package lymc.toolchain

import java.nio.file.Path
import lymc.core.CoreKernelException
import lymc.frontend.SourceSpan
import lymc.installation.CheckedExecutable
import lymc.frontend.project.ProjectPlan
import lymc.frontend.project.ProjectTarget

typealias ProjectConfigurationException = lymc.frontend.project.ProjectConfigurationException

fun discoverProject(start: Path): ProjectPlan = lymc.frontend.project.discoverProject(start)

/** A checked application entry and the assumptions selected for its JVM target. */
class CheckedJvmProjectTarget internal constructor(
    val name: String, val executable: CheckedExecutable, val nativeTarget: CheckedNativeTarget?,
)

/** A checked source project and its targets bound to their actual source declarations. */
class CheckedProject internal constructor(
    val compilation: CheckedCompilation,
    private val plan: ProjectPlan,
) {
    private val targets = plan.runTargets.mapValues { (_, target) -> bindTarget(target) }

    fun executable(target: String? = null): CheckedExecutable = selectTarget(target).second

    fun selectTarget(target: String?): Pair<String, CheckedExecutable> {
        val selected = selectJvmTarget(target)
        plan.nativeSelections[selected.name]?.firstOrNull()?.let {
            projectError("project.native-target", "target '${selected.name}' needs a JVM backend for its checked native bindings", it.span)
        }
        return selected.name to selected.executable
    }

    fun selectJvmTarget(target: String? = null): CheckedJvmProjectTarget {
        val name = target ?: targets.keys.singleOrNull() ?: projectError("project.target-selection",
            if (targets.isEmpty()) "project has no run target"
            else "select a run target: ${targets.keys.joinToString()}", null)
        val executable = targets[name] ?: projectError("project.target-selection", "unknown run target '$name'", null)
        val nativeTarget = compilation.nativeTargets[name]
        check((nativeTarget == null) == plan.nativeSelections[name].isNullOrEmpty())
        return CheckedJvmProjectTarget(name, executable, nativeTarget)
    }

    private fun bindTarget(target: ProjectTarget): CheckedExecutable {
        val selected = target.checkedEntry(compilation.packages.asSequence())
        val executable = selected.owner.localExecutableOf(selected.name) ?: target.missingEntry()
        try {
            when (executable) {
                is CheckedExecutable.Pure -> {
                    if (executable.entry.function.requiresProofArguments) {
                        projectError("project.target-signature", "target '${target.name}' requires proof arguments", target.span)
                    }
                }
                is CheckedExecutable.Effect -> executable.entry
            }
        } catch (failure: CoreKernelException) {
            projectError("project.target-signature", "invalid target '${target.name}': ${failure.message}", target.span)
        }
        return executable
    }
}

/** Project entries name a declaration in one specific source file, including private entries. */
internal fun ProjectTarget.checkedEntry(packages: Sequence<LogicPackage>): CheckedDeclaration {
    val path = entry.path.toRealPath().toString()
    val pkg = packages.singleOrNull { path in it.symbolsByFile } ?: missingEntry()
    val candidates = pkg.symbolsByFile.getValue(path).filter { it.sourceSpelling == entry.name && it.member == null }
    if (candidates.isEmpty()) missingEntry()
    val selected = candidates.singleOrNull() ?: projectError("project.target-entry",
        "target '$name' has ambiguous source function '${entry.name}' in '${entry.path}'", span)
    return CheckedDeclaration(selected.name, pkg.module)
}

private fun ProjectTarget.missingEntry(): Nothing = projectError("project.target-entry",
    "target '$name' has no checked source function '${entry.name}' in '${entry.path}'", span)

internal fun projectError(code: String, message: String, span: SourceSpan?): Nothing =
    throw ProjectConfigurationException(code, message, span)
