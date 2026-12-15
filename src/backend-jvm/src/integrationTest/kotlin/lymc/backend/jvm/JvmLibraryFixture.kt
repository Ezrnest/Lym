package lymc.backend.jvm

import java.nio.file.Path
import kotlin.io.path.readText
import lymc.backend.jvm.application.JvmLibraryInput
import lymc.backend.jvm.application.publishJvmInterfaceLibrary
import lymc.core.LName
import lymc.elab.logicDeclarationName
import lymc.elab.parseLogic
import lymc.elab.sourceDeclarationSpelling
import lymc.erasure.lowerLibraryToMir
import lymc.frontend.SourceFile
import lymc.frontend.ast.FunDecl
import lymc.frontend.ordinaryCallableSpelling
import lymc.toolchain.CompilationSession
import lymc.toolchain.InstalledStandardLibrary
import lymc.toolchain.LibraryTargets
import lymc.toolchain.LogicLibraryInput
import lymc.toolchain.StandardLibrarySources
import lymc.translation.validation.CheckedExecutableMir

/** Capture full checked identities before erasure, including types resolved through wildcard imports. */
internal class FixtureFunctions private constructor(private val names: Map<String, List<String>>) {
    constructor(identities: Set<String>) : this(identities.groupBy { LName(it).sourceDeclarationSpelling() })

    /** For isolated declarations such as private workers that are absent from the exported view. */
    constructor(source: Path) : this(parseLogic(SourceFile(source.toRealPath().toString(), source.readText())).let { program ->
        program.declarations.filterIsInstance<FunDecl>().mapNotNull { function ->
            val spelling = ordinaryCallableSpelling(program, function) ?: return@mapNotNull null
            val qualified = listOfNotNull(program.packageName, function.name).joinToString(".")
            qualified to logicDeclarationName(program.packageName, program.sourcePath, spelling, function.visibility).value
        }.groupBy({ it.first }, { it.second })
    })

    fun overloads(spelling: String): List<String> = names.getValue(spelling)
    operator fun get(spelling: String): String = overloads(spelling).single().also {
        check(it != spelling) { "Expected a canonical function identity for '$spelling'" }
    }
}

internal data class PublishedJvmFixture(
    val logic: LogicLibraryInput, val jvm: JvmLibraryInput, val functions: FixtureFunctions,
)

internal fun publishJvmFixtureLibrary(
    source: Path, sourceRoot: Path, jar: Path, entries: List<String>,
    dependencies: List<LogicLibraryInput> = emptyList(),
    checkTargets: (LibraryTargets) -> Unit = {},
): PublishedJvmFixture = publishJvmFixtureLibrary(
    listOf(source), listOf(sourceRoot), jar, entries, dependencies, checkTargets = checkTargets,
)

internal fun publishJvmFixtureLibrary(
    sources: List<Path>, sourceRoot: Path, jar: Path, entries: List<String>,
    checkTargets: (LibraryTargets) -> Unit = {},
): PublishedJvmFixture = publishJvmFixtureLibrary(sources, listOf(sourceRoot), jar, entries, checkTargets = checkTargets)

internal fun publishJvmFixtureLibrary(
    sources: List<Path>, roots: List<Path>, jar: Path, entries: List<String> = emptyList(),
    dependencies: List<LogicLibraryInput> = emptyList(),
    standardLibrary: StandardLibrarySources? = null,
    installed: InstalledStandardLibrary? = null,
    checkTargets: (LibraryTargets) -> Unit = {},
): PublishedJvmFixture {
    val surface = jar.resolveSibling(jar.fileName.toString().removeSuffix(".jar") + ".lymlib")
    val compilation = if (installed == null) CompilationSession(dependencies)
        else CompilationSession.forProject(dependencies, installed, persist = false)
    val (logic, publication) = compilation.use { session ->
        session.publishExecutables(sources, roots, surface, entries, standardLibrarySources = standardLibrary) { selected ->
            checkTargets(selected)
            val programs = selected.programs.values.toList()
            val mir = lowerLibraryToMir(programs, selected.publicClasses, nominalTemplates = selected.nominalTemplates)
            val checked = CheckedExecutableMir.verifyLibraryErasure(programs, mir, selected.publicClasses,
                nominalTemplates = selected.nominalTemplates)
            val digest = publishJvmInterfaceLibrary(checked, selected.logicSha256, jar, logicOrigins = selected.libraryOrigins,
                availableLibrary = installed?.let { JvmLibraryInput(it.jvmFile, it.jvmDigest) },
                callableGroups = selected.callableGroups, memberSymbols = selected.memberSymbols,
                jvmNames = selected.jvmNames, recordJvmNames = selected::recordJvmNames)
            JvmLibraryInput(jar, digest) to FixtureFunctions(selected.programs.keys)
        }
    }
    val (jvm, functions) = publication
    return PublishedJvmFixture(LogicLibraryInput(surface, logic), jvm, functions)
}
