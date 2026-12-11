package lymc.backend.jvm

import java.nio.file.Path
import lymc.backend.jvm.application.JvmLibraryInput
import lymc.backend.jvm.application.publishJvmInterfaceLibrary
import lymc.erasure.lowerLibraryToMir
import lymc.toolchain.CompilationSession
import lymc.toolchain.LibraryTargets
import lymc.toolchain.LogicLibraryInput
import lymc.translation.validation.CheckedExecutableMir

internal fun publishJvmFixtureLibrary(
    source: Path, sourceRoot: Path, jar: Path, entries: List<String>,
    checkTargets: (LibraryTargets) -> Unit = {},
): Pair<LogicLibraryInput, JvmLibraryInput> {
    val surface = jar.resolveSibling(jar.fileName.toString().removeSuffix(".jar") + ".lymlib")
    val (logic, jvm) = CompilationSession().use { session ->
        session.publishExecutables(listOf(source), listOf(sourceRoot), surface, entries) { selected ->
            checkTargets(selected)
            val programs = selected.programs.values.toList()
            val mir = lowerLibraryToMir(programs, selected.publicClasses, nominalTemplates = selected.nominalTemplates)
            val checked = CheckedExecutableMir.verifyLibraryErasure(programs, mir, selected.publicClasses,
                nominalTemplates = selected.nominalTemplates)
            publishJvmInterfaceLibrary(checked, selected.logicSha256, jar, logicOrigins = selected.libraryOrigins)
        }
    }
    return LogicLibraryInput(surface, logic) to JvmLibraryInput(jar, jvm)
}
