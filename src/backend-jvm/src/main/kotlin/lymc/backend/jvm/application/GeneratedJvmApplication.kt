package lymc.backend.jvm.application

import java.nio.file.Files
import java.nio.file.Path
import lymc.artifact.ArtifactIdentity
import lymc.backend.jvm.abi.JvmValueAbi
import lymc.backend.jvm.abi.JvmNominalAbi
import lymc.backend.jvm.ir.sharedGenericNominalSlots
import lymc.backend.jvm.abi.JvmNominalClassSignature
import lymc.backend.jvm.ir.JvmDataLayout
import lymc.backend.jvm.ir.JvmPhysicalMethodSignature
import lymc.backend.jvm.ir.JvmMethodSignature
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmTargetConfig
import lymc.backend.jvm.ir.canonicalJvmScalarLayouts
import lymc.backend.jvm.ir.nominalBoundary
import lymc.backend.jvm.kotlin.renderKotlin
import lymc.backend.jvm.kotlin.renderLibraryStubs
import lymc.backend.jvm.kotlin.renderNominalClassSources
import lymc.backend.jvm.lowering.lowerJvmCommandResult
import lymc.backend.jvm.lowering.lowerJvmEffect
import lymc.backend.jvm.lowering.lowerJvmReturn
import lymc.backend.jvm.validation.CheckedJvmCommandLine
import lymc.backend.jvm.validation.CheckedJvmEffect
import lymc.backend.jvm.validation.CheckedJvmExecutable
import lymc.backend.jvm.validation.CheckedJvmReturn
import lymc.compiler.backend.LYM_LICENSE_PATH
import lymc.compiler.backend.compileKotlinJvmSources
import lymc.compiler.backend.jvmEntryMetadata
import lymc.compiler.backend.lymLicense
import lymc.compiler.backend.publishDirectory
import lymc.compiler.backend.writeJvmClassDirectory
import lymc.compiler.backend.writeJvmJar
import lymc.compiler.backend.writeLymLicense
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.launcher.JVM_METADATA_FILE
import lymc.launcher.isPinnedNativeJvmResource
import lymc.launcher.linkedJvmResources
import lymc.launcher.pinnedNativeJvmResources
import lymc.mir.MirBuiltinScalars
import lymc.translation.validation.CheckedEffectMir
import lymc.translation.validation.CheckedExecutableMir
import lymc.translation.validation.CheckedMir

private const val ENTRY_FILE = "LymEntry.kt"
private const val ABI_DIRECTORY = "callable-abi"

class CompiledJvmApplication internal constructor(
    private val clientFiles: Map<String, ByteArray>, private val libraries: LinkedJvmLibraries,
) {
    /** Replace the complete selection of imported implementations without recompiling the client. */
    fun relink(libraries: List<JvmLibraryInput>): CompiledJvmApplication {
        val replaced = this.libraries.plan.link(libraries)
        replaced.classesWith(clientFiles)
        return CompiledJvmApplication(clientFiles, replaced)
    }

    private fun files(): Map<String, ByteArray> = buildMap {
        putAll(clientFiles)
        put(JVM_METADATA_FILE, libraries.executableMetadata(clientFiles.keys.any(::isPinnedNativeJvmResource)).toByteArray(Charsets.UTF_8))
        val (name, bytes) = linkPlanResource(libraries.plan)
        put(name, bytes)
        putAll(linkedJvmResources(libraries.archives()))
    }

    fun writeClassDirectory(output: Path) = writeJvmClassDirectory(output, files())

    fun writeJar(output: Path): String = writeJvmJar(output, files()) {
        ArtifactIdentity.file(it).hex
    }
}

/** Exports a checked application with its command-line entry. */
class GeneratedJvmApplication internal constructor(
    private val code: ApplicationCode,
    private val libraries: LinkedJvmLibraries,
) {
    internal val checked: CheckedJvmExecutable get() = code.checked
    internal val valueAbi: JvmValueAbi get() = code.valueAbi
    val source: String get() = code.source

    companion object {
        fun generate(
            input: CheckedExecutableMir,
            libraries: List<JvmLibraryInput> = emptyList(),
            logicOrigins: Map<String, String> = emptyMap(),
            availableLibrary: JvmLibraryInput? = null,
            nativeBindings: List<JvmNativeBinding> = emptyList(),
            nativeArchives: Map<String, ByteArray> = emptyMap(),
            observer: JvmBuildObserver? = null,
            callableGroups: Map<String, List<Int>> = emptyMap(),
            jvmNames: Map<String, Pair<String, String?>> = emptyMap(),
        ): GeneratedJvmApplication {
            val code = prepare(input, libraries, logicOrigins, nativeBindings = nativeBindings,
                nativeArchives = nativeArchives, observer = observer, callableGroups = callableGroups, availableLibrary = availableLibrary,
                jvmNames = jvmNames)
            val linked = observer.during(JvmBuildPhase.LINKING) { code.calls.link() }
            return GeneratedJvmApplication(code, linked)
        }

        /** Compile a client against the checked interfaces, with no executable library on its classpath. */
        fun compileLinkInput(
            input: CheckedExecutableMir, logicOrigins: Map<String, String> = emptyMap(),
            nativeBindings: List<JvmNativeBinding> = emptyList(), nativeArchives: Map<String, ByteArray> = emptyMap(),
            observer: JvmBuildObserver? = null,
            callableGroups: Map<String, List<Int>> = emptyMap(),
            jvmNames: Map<String, Pair<String, String?>> = emptyMap(),
            memberSymbols: Set<String> = input.memberSymbols(),
        ): JvmLinkInput {
            val code = prepare(input, emptyList(), logicOrigins, nativeBindings = nativeBindings,
                nativeArchives = nativeArchives, observer = observer, callableGroups = callableGroups, jvmNames = jvmNames,
                memberSymbols = memberSymbols)
            val files = observer.during(JvmBuildPhase.HOST_COMPILATION) {
                code.compile(code.abi + code.nominalHeaders, detached = true)
            }
            return JvmLinkInput(files, code.calls.plan)
        }

        internal fun prepare(
            input: CheckedExecutableMir, libraries: List<JvmLibraryInput>, logicOrigins: Map<String, String>,
            commandLine: Boolean = true,
            nativeBindings: List<JvmNativeBinding> = emptyList(), nativeArchives: Map<String, ByteArray> = emptyMap(),
            observer: JvmBuildObserver? = null,
            callableGroups: Map<String, List<Int>> = emptyMap(),
            availableLibrary: JvmLibraryInput? = null,
            jvmNames: Map<String, Pair<String, String?>> = emptyMap(),
            memberSymbols: Set<String> = input.memberSymbols(),
        ): ApplicationCode {
            require(input.roots.size == 1) { "JVM application needs one checked entry" }
            if (input is CheckedMir) {
                require(!input.entry.requiresProofArguments) {
                    "application entry '${input.entry.name}' requires proof arguments supplied by Lym"
                }
            }
            val method = JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry")
            val bridges = checkedNativeBridges(input, nativeBindings)
            val bound = bindJvmLibraries(input, libraries, logicOrigins, defaultJvmTarget(method), bridges.keys,
                callableGroups, availableLibrary, jvmNames, memberSymbols)
            val config = defaultJvmTarget(bound.pureMethods, method).withNativeBridges(bridges)
            val candidate = observer.during(JvmBuildPhase.JVM_LOWERING) {
                when (input) {
                    is CheckedMir -> lowerJvmReturn(input, config)
                    is CheckedEffectMir -> lowerJvmEffect(input, config, bound.effectMethods)
                }
            }
            val (checked, command) = observer.during(JvmBuildPhase.JVM_VERIFICATION) {
                val verified = when (input) {
                    is CheckedMir -> CheckedJvmReturn.verify(input, candidate, config)
                    is CheckedEffectMir -> CheckedJvmEffect.verify(input, candidate, config, bound.effectMethods)
                }
                val command = if (commandLine) CheckedJvmCommandLine.verify(verified, lowerJvmCommandResult(input, config)) else null
                verified to command
            }
            return observer.during(JvmBuildPhase.KOTLIN_EMISSION) {
                val target = checked.target
                val sharedNominal = target.externalSignatures.flatMap { nominalBoundary(it.parameters, it.result, it.exceptionLayout) }.toSet() +
                    target.layouts.importedNominalSlots() + input.program.sharedGenericNominalSlots()
                val nominalAbi = JvmNominalAbi(target.layouts, sharedNominal, physicalSignatures = target.externalSignatures,
                    implementationsFor = { target.staticCalleesOf(input.program, it) })
                val valueAbi = nominalAbi.valueAbi
                val calls = bound.calls(target.externalSignatures, nominalAbi)
                val archiveIds = target.functions.mapNotNull { it.nativeBridge?.sha256 }.toSet()
                val nativeResources = pinnedNativeJvmResources(archiveIds.associateWith { sha256 ->
                    requireNotNull(nativeArchives[sha256]) { "missing pinned native JAR '$sha256'" }
                })
                val usesHostRuntime = calls.plan.hasImports || nativeResources.isNotEmpty() || command == null
                val source = renderKotlin(checked, valueAbi, usesHostRuntime, command, nominalAbi, exportRoots = false,
                    groupedEntries = calls.groupedEntries)
                val carriers = (nominalAbi.classes - nominalAbi.importedGenericClassEntries) + valueAbi.classes
                ApplicationCode(checked, nominalAbi, source, calls, carriers,
                    renderNominalClassSources(nominalAbi, valueAbi, target, sharesCapacityError = usesHostRuntime), nominalAbi.ownedProviderClasses,
                    nominalAbi.importedProviderClasses.values.associate { it.classEntry to it.stub }, nominalAbi.importedReferenceHeaders,
                    usesHostRuntime, nativeResources)
            }
        }
    }

    fun writeSources(output: Path) = publishDirectory(output) { directory ->
        writeLymLicense(directory)
        Files.writeString(directory.resolve(ENTRY_FILE), source)
        for ((name, text) in code.nominalSources) Files.writeString(directory.resolve(name), text)
        Files.writeString(directory.resolve("lym-jvm.properties"),
            libraries.executableMetadata(code.nativeResources.isNotEmpty()) + "source=$ENTRY_FILE\n")
        for ((name, bytes) in code.abi) {
            val target = directory.resolve(ABI_DIRECTORY).resolve(name)
            Files.createDirectories(target.parent)
            Files.write(target, bytes)
        }
        for ((name, bytes) in code.nativeResources + linkedJvmResources(libraries.archives())) {
            val resource = directory.resolve(name)
            Files.createDirectories(resource.parent)
            Files.write(resource, bytes)
        }
    }

    fun compile(): CompiledJvmApplication {
        return CompiledJvmApplication(code.compile(libraries.classesWith(code.abi) + code.referenceHeaders), libraries)
    }
}

internal class ApplicationCode(
    val checked: CheckedJvmExecutable, val nominalAbi: JvmNominalAbi,
    val source: String, val calls: CheckedJvmCalls, val abi: Map<String, ByteArray>,
    val nominalSources: Map<String, String>, private val nominalClasses: Map<String, JvmNominalClassSignature>,
    val nominalHeaders: Map<String, ByteArray>,
    val referenceHeaders: Map<String, ByteArray>,
    private val usesHostRuntime: Boolean,
    val nativeResources: Map<String, ByteArray>,
) {
    val valueAbi: JvmValueAbi get() = nominalAbi.valueAbi

    fun compile(classpath: Map<String, ByteArray>, source: String = this.source, detached: Boolean = false): Map<String, ByteArray> {
        val dependencies = if (classpath.isEmpty()) emptyList() else listOf(classpath)
        val stubs = if (detached) renderLibraryStubs(nominalAbi,
            checked.target.externalSignatures + calls.groupedEntries.map { it.direct }, calls.names) else emptyMap()
        val sources = nominalSources + (ENTRY_FILE to source) +
            stubs.values.mapIndexed { i, text -> "LymImport$i.kt" to text }
        val omitted = stubs.keys.mapTo(hashSetOf()) { it.replace('.', '/') + ".class" }
        val classes = compileKotlinJvmSources(sources, dependencies, usesHostRuntime) - omitted
        require(classes.keys.none { it in classpath }) { "JVM application shadows a dependency class" }
        val entry = JVM_ENTRY_CLASS.replace('.', '/') + ".class"
        check(entry in classes) { "Kotlin compiler produced no JVM class '$entry'" }
        for (nominal in nominalClasses.values) {
            nominal.verifyImplementation(checkNotNull(classes[nominal.classEntry] ?: abi[nominal.classEntry]) {
                "missing emitted class '${nominal.classEntry}'"
            })
        }
        return classes + abi + nativeResources + (LYM_LICENSE_PATH to lymLicense.toByteArray(Charsets.UTF_8))
    }
}

private fun LinkedJvmLibraries.executableMetadata(hasNativeResources: Boolean) =
    jvmEntryMetadata(requiresLymRuntime = size != 0 || hasNativeResources, linkedLibraryCount = size)

internal fun defaultJvmTarget(
    method: JvmStaticMethod?, externals: Map<Int, JvmMethodSignature> = emptyMap(),
    exportMethods: Map<Int, JvmStaticMethod> = emptyMap(),
): JvmTargetConfig = defaultJvmTarget(externals.mapValues { it.value.physicalSignature() }, method, exportMethods)

internal fun defaultJvmTarget(
    ordinaryImports: Map<Int, JvmPhysicalMethodSignature>, method: JvmStaticMethod?,
    exportMethods: Map<Int, JvmStaticMethod> = emptyMap(),
): JvmTargetConfig = JvmTargetConfig(
    ordinaryImports, method, canonicalJvmScalarLayouts + (MirBuiltinScalars.sizeType to JvmDataLayout.NativeSize), exportMethods,
)
