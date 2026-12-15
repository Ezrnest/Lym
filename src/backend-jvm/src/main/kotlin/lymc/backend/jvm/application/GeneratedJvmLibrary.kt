package lymc.backend.jvm.application

import java.io.IOException
import java.nio.file.Files
import java.nio.file.Path
import java.util.zip.ZipInputStream
import lymc.artifact.ArtifactIdentity
import lymc.backend.jvm.abi.JvmNominalAbi
import lymc.backend.jvm.ir.sharedGenericNominalSlots
import lymc.backend.jvm.abi.JvmNominalAbiSurface
import lymc.backend.jvm.abi.JvmNominalClassSignature
import lymc.backend.jvm.abi.isProviderNominalAuxiliaryClass
import lymc.backend.jvm.abi.providerNominalAbiIdentity
import lymc.backend.jvm.abi.providerNominalClassEntry
import lymc.backend.jvm.abi.sharedLibraryClass
import lymc.backend.jvm.abi.jvmMethodStem
import lymc.backend.jvm.ir.JvmGroupedEntry
import lymc.backend.jvm.ir.JvmPhysicalMethodSignature
import lymc.backend.jvm.ir.JvmNominalLayout
import lymc.backend.jvm.ir.JvmNominalPlacement
import lymc.backend.jvm.ir.JvmParentConstructor
import lymc.backend.jvm.ir.JvmResultType
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmTargetConfig
import lymc.backend.jvm.ir.effectMethodSignature
import lymc.backend.jvm.ir.nominalBoundary
import lymc.backend.jvm.ir.ordinaryJvmSignature
import lymc.backend.jvm.kotlin.KotlinIntegerConstants
import lymc.backend.jvm.kotlin.renderKotlinLibrary
import lymc.backend.jvm.kotlin.renderNominalClassSources
import lymc.backend.jvm.lowering.lowerJvmEffect
import lymc.backend.jvm.lowering.lowerJvmReturn
import lymc.backend.jvm.lowering.lowerNominalLayouts
import lymc.backend.jvm.validation.CheckedJvmEffect
import lymc.backend.jvm.validation.CheckedJvmReturn
import lymc.compiler.backend.JVM_TARGET
import lymc.compiler.backend.KOTLIN_EXECUTABLE_MANIFEST
import lymc.compiler.backend.KotlinBackendException
import lymc.compiler.backend.LYM_LICENSE_PATH
import lymc.compiler.backend.compileKotlinJvmSources
import lymc.compiler.backend.jvmManifest
import lymc.compiler.backend.kotlinJvmCompilerVersion
import lymc.compiler.backend.lymLicense
import lymc.compiler.backend.stageOutput
import lymc.compiler.backend.writeJvmArchive
import lymc.launcher.JVM_TARGET_LIBRARY
import lymc.mir.MirCallConvention
import lymc.mir.reachableFrom
import lymc.translation.validation.CheckedEffectMir
import lymc.translation.validation.CheckedExecutableMir
import lymc.translation.validation.CheckedMir
import org.jetbrains.org.objectweb.asm.ClassReader
import org.jetbrains.org.objectweb.asm.ClassVisitor
import org.jetbrains.org.objectweb.asm.MethodVisitor
import org.jetbrains.org.objectweb.asm.Opcodes

data class JvmLibraryInput(val file: Path, val sha256: String)

/** A receiver qualifies a source member, but does not introduce another JVM package. */
internal fun CheckedExecutableMir.memberSymbols(): Set<String> {
    val classes = program.layouts.mapTo(hashSetOf()) { it.nominal.owner }
    return program.functions.mapNotNullTo(hashSetOf()) { function ->
        function.name.takeIf { it.substringBeforeLast('.', "") in classes }
    }
}

/** Publish a verified implementation against a stable public logical interface. */
fun publishJvmInterfaceLibrary(
    input: CheckedExecutableMir, interfaceSha256: String, output: Path,
    libraries: List<JvmLibraryInput> = emptyList(), logicOrigins: Map<String, String> = emptyMap(),
    availableLibrary: JvmLibraryInput? = null,
    observer: JvmBuildObserver? = null,
    callableGroups: Map<String, List<Int>> = emptyMap(),
    memberSymbols: Set<String> = input.memberSymbols(),
    jvmNames: Map<String, Pair<String, String?>> = emptyMap(),
    recordJvmNames: (Map<String, Pair<String, String?>>) -> Unit = {},
): String {
    val identity = ArtifactIdentity.parse(interfaceSha256)
    // A client subclass can call the base implementation without dispatching through its own slot.
    // Bind that implementation to the same checked physical contract as any other direct effect call.
    val parents = (input as? CheckedEffectMir)?.superImplementations.orEmpty().toSortedMap()
    val symbols = input.roots.associateWith { input.program.functions[it].name } + parents
    val aliases = kotlinLibraryMethods(symbols.values, memberSymbols + parents.values)
    val methods = symbols.mapValues { (_, symbol) -> aliases.getValue(symbol) }
    val method = methods.values.firstOrNull() ?: input.program.functions.firstOrNull()?.let {
        val owner = input.publicClasses.firstOrNull()?.owner ?: it.name
        JvmStaticMethod(libraryFunctionOwner(owner), "implementation")
    }
    val bound = bindJvmLibraries(input, libraries, logicOrigins, defaultJvmTarget(method),
        callableGroups = callableGroups, availableLibrary = availableLibrary, jvmNames = jvmNames)
    val config = defaultJvmTarget(bound.pureMethods, method, methods)
    val candidate = observer.during(JvmBuildPhase.JVM_LOWERING) {
        when (input) {
            is CheckedMir -> lowerJvmReturn(input, config)
            is CheckedEffectMir -> lowerJvmEffect(input, config, bound.effectMethods)
        }
    }
    val checked = observer.during(JvmBuildPhase.JVM_VERIFICATION) {
        when (input) {
            is CheckedMir -> CheckedJvmReturn.verifyLibrary(input, candidate, config)
            is CheckedEffectMir -> CheckedJvmEffect.verifyLibrary(input, candidate, config, bound.effectMethods)
        }
    }
    val target = checked.target
    val boundary = ArrayList<JvmPhysicalMethodSignature>(target.roots.size + target.externalSignatures.size)
    val classSlots = input.program.layouts.withIndex().associate { it.value.nominal to it.index }
    val contracts = symbols.map { (index, symbol) ->
        val function = target.localAt(index)
        val signature = function.physicalSignature()
        boundary.add(signature)
        physicalContract(signature, target.layouts, identity, symbol, callableGroups[symbol],
            config.boundaryPayloads(input.program.functions[index], classSlots))
    }
    boundary.addAll(target.externalSignatures)
    val names = exportNames(contracts.map { it.receipt })
    val exports = contracts.map { it.published(names) }
    recordJvmNames(exports.mapNotNull { export ->
        val stem = jvmMethodStem(export.symbol)
        val primary = export.receipt.getValue("method")
        val direct = export.receipt["directMethod"]
        if (primary == stem && (direct == null || direct == stem)) null else export.symbol to (primary to direct)
    }.toMap())
    val exportedNames = buildMap {
        for (export in exports) {
            put(export.method, export.receipt.getValue("method"))
            export.grouped?.let { put(it.direct.method, export.receipt.getValue("directMethod")) }
        }
    }
    val publicClassSlots = input.program.layouts.withIndex().filter { it.value.nominal in input.publicClasses }.map { it.index }
    val shared = boundary.flatMap { nominalBoundary(it.parameters, it.result, it.exceptionLayout) }.toSet() +
        publicClassSlots + target.layouts.importedNominalSlots() + input.program.sharedGenericNominalSlots()
    val nominal = JvmNominalAbi(target.layouts, shared, physicalSignatures = boundary,
        boundaryPayloads = bound.payloads(target.externalSignatures) + contracts.flatMap { it.payloads },
        templates = target.nominalTemplates, implementationsFor = { target.staticCalleesOf(input.program, it) })
    val canonicalClasses = publicClassSlots.mapNotNull { slot ->
        val layout = target.layouts[slot]
        val entry = providerNominalClassEntry(layout.owner)
        if (layout.placement == JvmNominalPlacement.STRUCTURAL && layout.parent == null && entry in nominal.classes)
            layout.owner to entry else null
    }.toMap()
    val valueAbi = nominal.valueAbi
    val calls = bound.calls(target.externalSignatures, nominal)
    val deployment = observer.during(JvmBuildPhase.LINKING) { calls.link() }
    val (source, derivedSources) = observer.during(JvmBuildPhase.KOTLIN_EMISSION) {
        val integers = KotlinIntegerConstants()
        val source = renderKotlinLibrary(checked, valueAbi, nominal, calls.groupedEntries + exports.mapNotNull { it.grouped },
            exportedNames, integers)
        source to renderNominalClassSources(nominal, valueAbi, target, sharesCapacityError = true, integers = integers)
    }
    val carriers = (nominal.classes - nominal.importedGenericClassEntries) + valueAbi.storageClasses
    return publishJvmArchive(
        source, exports, deployment, output, identity, derivedSources, nominal.ownedProviderClasses, carriers,
        canonicalClasses = canonicalClasses, templateClasses = nominal.templateClasses,
        nominalHeaders = nominal.importedReferenceHeaders, observer = observer,
    )
}

internal fun publishJvmArchive(
    functionSources: Map<String, String>, exports: List<LibraryContract>, libraries: LinkedJvmLibraries, output: Path, interfaceIdentity: ArtifactIdentity,
    nominalSources: Map<String, String> = emptyMap(), nominalClasses: Map<String, JvmNominalClassSignature> = emptyMap(),
    carriers: Map<String, ByteArray> = emptyMap(),
    canonicalClasses: Map<String, String> = emptyMap(),
    templateClasses: Map<String, ByteArray> = emptyMap(),
    nominalHeaders: Map<String, ByteArray> = emptyMap(),
    observer: JvmBuildObserver? = null,
): String {
    require((functionSources.isNotEmpty() || exports.isEmpty()) &&
        (exports.isNotEmpty() || nominalClasses.isNotEmpty() || canonicalClasses.isNotEmpty() || templateClasses.isNotEmpty())) {
        "JVM publication needs a checked executable or a public class"
    }
    val methodCarriers = sharedClasses(exports)
    val templates = templateClasses.mapKeys { (owner, _) -> providerNominalClassEntry(owner) }
    val additionalCarriers = carriers.filterKeys { it !in methodCarriers && it !in templates }
    val abi = methodCarriers + additionalCarriers + templates
    val requirements = libraries.plan.libraryRequirements()
    val classpath = libraries.classesWith(abi) + nominalHeaders
    require(nominalSources.keys.none(functionSources::containsKey)) { "duplicate JVM library source" }
    val sources = nominalSources + functionSources
    val emitted = if (sources.isEmpty()) emptyMap() else observer.during(JvmBuildPhase.HOST_COMPILATION) {
        compileKotlinJvmSources(sources, listOfNotNull(classpath.takeIf { it.isNotEmpty() }), usesHostRuntime = true)
    }
    require(emitted.keys.none { it in abi || it in classpath }) { "JVM implementation shadows another class" }
    val classes = emitted.filterKeys { it.endsWith(".class") } + abi
    val nominalEntries = buildMap {
        for ((owner, signature) in nominalClasses) {
            val implementation = requireNotNull(classes[signature.classEntry]) { "missing emitted nominal class '${signature.classEntry}'" }
            put(owner, PublishedJvmNominalClass(signature.classEntry, signature.verifyImplementation(implementation), signature.surface))
        }
        for ((owner, bytes) in templateClasses) {
            val entry = providerNominalClassEntry(owner)
            require(putIfAbsent(owner, PublishedJvmNominalClass(entry, providerNominalAbiIdentity(bytes))) == null) {
                "duplicate published nominal class '$owner'"
            }
        }
    }
    val nominalFiles = nominalEntries.values.mapTo(hashSetOf()) { it.classEntry }
    verifyClasses(exports, abi, classes, nominalFiles, canonicalClasses.values.toSet())
    val listedCarriers = additionalCarriers.keys - nominalFiles
    val receipt = archiveReceipt(exports, classIdentity(classes).hex, interfaceIdentity) + requirements + nominalEntries.map { (owner, entry) ->
        val surface = if (entry.surface == JvmNominalAbiSurface.REFERENCE) ":reference" else ""
        "$nominalPrefix$owner" to "${entry.classEntry}:${entry.abi}$surface"
    } + canonicalClasses.mapKeys { (owner, _) -> "$canonicalPrefix$owner" } +
        if (listedCarriers.isEmpty()) emptyMap() else mapOf("carriers" to listedCarriers.sorted().joinToString(","))
    return observer.during(JvmBuildPhase.OUTPUT) {
        writeJvmLibraryArchive(output, mapOf(
            KOTLIN_EXECUTABLE_MANIFEST to jvmManifest(commandLine = false),
            JVM_TARGET_LIBRARY to receipt.toSortedMap().entries.joinToString("\n", postfix = "\n") { "${it.key}=${it.value}" }.toByteArray(),
            LYM_LICENSE_PATH to lymLicense.toByteArray(),
        ) + classes)
    }
}

internal fun writeJvmLibraryArchive(output: Path, entries: Map<String, ByteArray>): String =
    stageOutput(output) { temporary, destination ->
        require(entries.values.sumOf { it.size.toLong() } <= maxLibraryBytes) { "expanded JVM library exceeds the byte limit" }
        val digest = writeJvmArchive(temporary, entries)
        require(Files.size(temporary) <= maxLibraryBytes) { "JVM library '$output' exceeds the byte limit" }
        Files.move(temporary, destination)
        digest
    }

internal class BoundJvmLibraries(
    val pureMethods: Map<Int, JvmPhysicalMethodSignature> = emptyMap(),
    val effectMethods: Map<String, JvmPhysicalMethodSignature> = emptyMap(),
    private val byMethod: Map<JvmStaticMethod, LibraryContract> = emptyMap(),
    private val installed: Lazy<LibrarySnapshot?> = lazyOf(null),
    private val available: Map<String, LibrarySnapshot> = emptyMap(),
    private val logicOrigins: Map<String, String> = emptyMap(),
) {
    fun payloads(signatures: List<JvmPhysicalMethodSignature>): Set<JvmResultType> =
        signatures.flatMapTo(linkedSetOf()) { byMethod.getValue(it.method).payloads }

    fun calls(
        signatures: List<JvmPhysicalMethodSignature>,
        nominalAbi: JvmNominalAbi,
    ): CheckedJvmCalls {
        val roots = signatures.map { signature ->
            val contract = byMethod.getValue(signature.method)
            require(contract.descriptor == nominalAbi.methodDescriptor(signature.parameters, signature.result) &&
                contract.genericSignature == nominalAbi.methodSignature(signature.parameters, signature.result)) {
                "checked caller descriptor differs for '${contract.symbol}'"
            }
            contract.grouped?.direct?.let { direct ->
                require(contract.receipt["directDescriptor"] == nominalAbi.methodDescriptor(direct.parameters, direct.result) &&
                    contract.receipt["directGeneric"] == nominalAbi.methodSignature(direct.parameters, direct.result).orEmpty()) {
                    "checked direct caller descriptor differs for '${contract.symbol}'"
                }
            }
            contract
        }.distinctBy { it.symbol }
        val required = roots.associateTo(linkedMapOf()) { it.symbol to it.requirement() }
        for ((owner, layout) in nominalAbi.importedProviderClasses) {
            val origin = logicOrigins[owner] ?: throw KotlinBackendException("no installed logic library provides class '$owner'")
            val requirement = LibraryRequirement(origin, layout.abi)
            require(required.putIfAbsent(owner, requirement) == null) { "JVM class '$owner' conflicts with a method import" }
        }
        return CheckedJvmCalls(CheckedJvmLinkPlan(required, logicOrigins), roots, available, installed)
    }
}

/** Checked JVM signatures are also sufficient to build the host compiler's private classpath. */
internal class CheckedJvmCalls(
    val plan: CheckedJvmLinkPlan, roots: List<LibraryContract>, private val available: Map<String, LibrarySnapshot>,
    private val installed: Lazy<LibrarySnapshot?>,
) {
    fun link(): LinkedJvmLibraries = plan.link(available, installed)

    val groupedEntries = roots.mapNotNull { it.grouped }

    val names = roots.flatMap { contract ->
        buildList {
            add(contract.method to contract.receipt.getValue("method"))
            contract.grouped?.let { add(it.direct.method to contract.receipt.getValue("directMethod")) }
        }
    }.toMap()
}

/** The client's check fixes direct calls and the available logical identities before deployment. */
internal class CheckedJvmLinkPlan(
    requirements: Map<String, LibraryRequirement>, logicOrigins: Map<String, String>,
) {
    val requirements: Map<String, LibraryRequirement> = java.util.Map.copyOf(requirements)
    val logicOrigins: Map<String, String> = java.util.Map.copyOf(logicOrigins)
    val hasImports: Boolean get() = requirements.isNotEmpty()

    init {
        require(requirements.all { (symbol, required) -> logicOrigins[symbol] == required.interfaceIdentity }) {
            "direct JVM imports disagree with the checked logical interfaces"
        }
    }

    fun link(inputs: List<JvmLibraryInput>): LinkedJvmLibraries = link(readJvmLibraries(inputs))

    fun link(available: Map<String, LibrarySnapshot>, installed: Lazy<LibrarySnapshot?> = lazyOf(null)): LinkedJvmLibraries {
        fun providerOf(symbol: String): LibrarySnapshot? = available[symbol] ?:
            installed.value?.takeIf { symbol in it.exports || symbol in it.nominalClasses }

        val roots = requirements.toSortedMap().map { (symbol, required) ->
            val provider = providerOf(symbol) ?: missingJvmLibrary(symbol)
            if (!provider.provides(symbol, required)) provider.reject("public interface or ABI differs for '$symbol'")
            provider
        }
        val reached = linkedSetOf<LibrarySnapshot>()
        val pending = ArrayDeque(roots)
        while (pending.isNotEmpty()) {
            val library = pending.removeFirst()
            if (!reached.add(library)) continue
            for ((symbol, requirement) in library.requirements) {
                if (logicOrigins[symbol] != requirement.interfaceIdentity) {
                    library.reject("JVM dependency '$symbol' differs from the selected logical interface")
                }
                val provider = providerOf(symbol) ?: library.reject("missing JVM dependency '$symbol'")
                if (!provider.provides(symbol, requirement)) {
                    library.reject("JVM dependency '$symbol' differs from its required public interface or ABI")
                }
                pending.addLast(provider)
            }
        }
        for (provider in available.values) {
            if (provider !in reached) provider.reject("the linked program needs no export from this library")
        }
        val owners = mutableSetOf<String>()
        for (provider in reached) for (owner in provider.functionOwners) {
            require(owners.add(owner)) { "duplicate JVM class '$owner'" }
        }
        return LinkedJvmLibraries(this, reached.toList())
    }

    fun libraryRequirements(): Map<String, String> {
        return requirements.toSortedMap().map { (symbol, requirement) ->
            "$requirementPrefix$symbol" to "${requirement.interfaceIdentity}:${requirement.abi}"
        }.toMap()
    }
}

/** One selected deployment. Its immutable plan remains independent of the chosen archives. */
internal class LinkedJvmLibraries(
    val plan: CheckedJvmLinkPlan, private val entries: List<LibrarySnapshot>,
) {
    val size: Int get() = entries.size

    fun archives(): List<ByteArray> = entries.map { it.archive }

    fun classesWith(base: Map<String, ByteArray>): Map<String, ByteArray> {
        val classes = base.toMutableMap()
        for (binding in entries) for ((name, bytes) in binding.classes) {
            val previous = classes.putIfAbsent(name, bytes)
            require(previous == null || previous.contentEquals(bytes)) { "linked JVM class '$name' has conflicting definitions" }
        }
        return classes
    }
}

private fun readJvmLibraries(inputs: List<JvmLibraryInput>): Map<String, LibrarySnapshot> = buildMap {
    val selectedInterfaces = mutableSetOf<String>()
    for (input in inputs) {
        val snapshot = LibrarySnapshot.read(input)
        for (symbol in snapshot.exports.keys + snapshot.nominalClasses.keys) {
            if (putIfAbsent(symbol, snapshot) != null) snapshot.reject("multiple JVM libraries provide '$symbol'")
        }
        if (!selectedInterfaces.add(snapshot.moduleInterface)) {
            snapshot.reject("select one JVM implementation archive for this module interface")
        }
    }
}

private fun missingJvmLibrary(symbol: String): Nothing =
    throw KotlinBackendException("missing JVM implementation for '$symbol'")

internal fun bindJvmLibraries(
    input: CheckedExecutableMir, libraries: List<JvmLibraryInput>, logicOrigins: Map<String, String>, config: JvmTargetConfig,
    nativeFunctions: Set<Int> = emptySet(), callableGroups: Map<String, List<Int>> = emptyMap(),
    availableLibrary: JvmLibraryInput? = null,
    jvmNames: Map<String, Pair<String, String?>> = emptyMap(),
    memberSymbols: Set<String> = input.memberSymbols(),
): BoundJvmLibraries {
    val available = readJvmLibraries(libraries)
    val installed = lazy {
        availableLibrary?.let { LibrarySnapshot.read(it) }?.also { provider ->
            val duplicate = (provider.exports.keys + provider.nominalClasses.keys).firstOrNull(available::containsKey)
            if (duplicate != null) provider.reject("multiple JVM libraries provide '$duplicate'")
            if (available.values.any { it.moduleInterface == provider.moduleInterface }) {
                provider.reject("select one JVM implementation archive for this module interface")
            }
        }
    }
    val pure = linkedMapOf<Int, JvmPhysicalMethodSignature>()
    val effects = linkedMapOf<String, JvmPhysicalMethodSignature>()
    val contracts = linkedMapOf<JvmStaticMethod, LibraryContract>()
    val roots = input.roots.toSet() + input.program.virtualWorkers
    val layouts = input.program.layouts.withIndex().associate { it.value.nominal to it.index }
    val physicalLayouts by lazy { config.lowerNominalLayouts(input.program.layouts, layouts) }
    val functions = if (nativeFunctions.isEmpty()) input.program.functions.indices
        else input.program.reachableFrom(input.roots, nativeFunctions)
    val pending by lazy {
        kotlinLibraryMethods(functions.filter { input.program.functions[it].importedInterface }
            .map { input.program.functions[it].name }.distinct(), memberSymbols)
    }
    for (index in functions) {
        if (index in nativeFunctions) continue
        val caller = input.program.functions[index]
        val symbol = caller.name
        if (index in roots || !caller.importedInterface) continue
        val origin = logicOrigins[symbol]?.let(ArtifactIdentity::parse)
            ?: throw KotlinBackendException("no installed logic library provides '$symbol'")
        val provider = available[symbol] ?: installed.value
        val method = provider?.aliases?.get(symbol) ?: pending.getValue(symbol)
        val signature = when (caller.convention) {
            MirCallConvention.ORDINARY ->
                caller.ordinaryJvmSignature(method, layouts) { config.layoutOf(it, layouts) }.also { pure[index] = it }
            MirCallConvention.EFFECTFUL ->
                config.effectMethodSignature(caller, layouts, method).also { effects[symbol] = it }
        }
        val shape = physicalContract(signature, physicalLayouts, origin, symbol, callableGroups[symbol],
            config.boundaryPayloads(caller, layouts))
        val published = provider?.exports?.get(symbol)
        val stem = jvmMethodStem(symbol)
        val primary = jvmNames[symbol]?.first ?: published?.get("method") ?: stem
        val direct = jvmNames[symbol]?.second ?: published?.get("directMethod") ?: stem
        val contract = shape.named(primary, direct)
        val previous = contracts.putIfAbsent(contract.method, contract)
        require(previous == null || previous.receipt == contract.receipt) { "multiple JVM signatures for '$symbol'" }
    }
    return BoundJvmLibraries(pure, effects, contracts, installed, available, logicOrigins)
}

internal class LibrarySnapshot private constructor(
    private val file: Path, val archive: ByteArray,
    val classes: Map<String, ByteArray>, val exports: Map<String, Map<String, String>>,
    val requirements: Map<String, LibraryRequirement>,
    val nominalClasses: Map<String, PublishedJvmNominalClass>,
    val moduleInterface: String,
) {
    val aliases = kotlinLibraryMethods(exports.keys, exports.filter { (symbol, export) ->
        export.getValue("owner") == libraryFunctionOwner(symbol, member = true)
    }.keys)
    val functionOwners = classes.keys.filter { it.substringAfterLast('/') == "\$Fns.class" }

    fun provides(symbol: String, required: LibraryRequirement): Boolean {
        nominalClasses[symbol]?.let { return moduleInterface == required.interfaceIdentity && it.abi == required.abi }
        val receipt = exports[symbol] ?: return false
        return receipt["interface"] == required.interfaceIdentity && receipt["abi"] == required.abi
    }

    fun reject(message: String): Nothing = throw KotlinBackendException("JVM library '$file': $message")

    companion object {
        fun read(input: JvmLibraryInput): LibrarySnapshot {
            val expected = ArtifactIdentity.parse(input.sha256)
            val path = input.file.toRealPath()
            require(Files.isRegularFile(path)) { "expected a regular JVM library file: '$path'" }
            val archive = Files.newInputStream(path).use { it.readNBytes(maxLibraryBytes + 1) }
            require(archive.size <= maxLibraryBytes) { "JVM library '$path' exceeds the byte limit" }
            require(ArtifactIdentity.content(archive) == expected) { "JVM library '$path' SHA-256 does not match" }
            val files = try {
                archiveFiles(archive)
            } catch (failure: IOException) {
                throw KotlinBackendException("invalid JVM library '$path': ${failure.message}", failure)
            }
            val metadata = requireNotNull(files[JVM_TARGET_LIBRARY]) { "JAR '$path' has no checked JVM library receipt" }
            val receipt = readReceipt(metadata)
            require(receipt["format"] == receiptFormat) { "unsupported JVM library receipt; republish with this Lym version" }
            val moduleInterface = ArtifactIdentity.parse(requireNotNull(receipt["interface"]) { "missing JVM library interface identity" })
            val classes = files.filterKeys { it.endsWith(".class") }
            val requirements = receipt.entries.filter { it.key.startsWith(requirementPrefix) }.associate { (key, value) ->
                val parts = value.split(':', limit = 2)
                require(parts.size == 2) { "invalid JVM dependency receipt" }
                key.removePrefix(requirementPrefix) to LibraryRequirement(
                    ArtifactIdentity.parse(parts[0]).hex, ArtifactIdentity.parse(parts[1]).hex)
            }
            val exports = readExports(receipt, moduleInterface)
            val nominalClasses = receipt.entries.filter { it.key.startsWith(nominalPrefix) }.associate { (key, value) ->
                val owner = key.removePrefix(nominalPrefix)
                val parts = value.split(':', limit = 3)
                require(owner.isNotBlank() && owner !in exports && parts.size in 2..3 && parts[0] == providerNominalClassEntry(owner) &&
                    parts[0] in classes) { "invalid published JVM nominal class '$owner'" }
                val surface = when (parts.getOrNull(2)) {
                    null -> JvmNominalAbiSurface.STORAGE
                    "reference" -> JvmNominalAbiSurface.REFERENCE
                    else -> throw KotlinBackendException("invalid JVM nominal ABI surface for '$owner'")
                }
                val abi = ArtifactIdentity.parse(parts[1]).hex
                val actual = try {
                    providerNominalAbiIdentity(classes.getValue(parts[0]), surface)
                } catch (_: IndexOutOfBoundsException) {
                    throw KotlinBackendException("JVM library '$path': malformed class file for '$owner'")
                }
                require(actual == abi) { "public JVM ABI differs for '$owner'" }
                owner to PublishedJvmNominalClass(parts[0], abi, surface)
            }
            val nominalFiles = nominalClasses.values.mapTo(hashSetOf()) { it.classEntry }
            require(nominalFiles.size == nominalClasses.size) {
                "duplicate published JVM nominal class entry"
            }
            val canonicalClasses = receipt.entries.filter { it.key.startsWith(canonicalPrefix) }.associate { (key, entry) ->
                val owner = key.removePrefix(canonicalPrefix)
                require(owner.isNotBlank() && owner !in exports && owner !in nominalClasses &&
                    entry == providerNominalClassEntry(owner) && entry in classes) {
                    "invalid canonical JVM nominal class '$owner'"
                }
                owner to entry
            }
            require(exports.isNotEmpty() || nominalClasses.isNotEmpty() || canonicalClasses.isNotEmpty()) {
                "JVM library has no public executable or class"
            }
            val additionalCarriers = receipt["carriers"]?.split(',').orEmpty()
            require(additionalCarriers == additionalCarriers.distinct().sorted() && additionalCarriers.all { name ->
                sharedLibraryClass.matches(name) && name in classes && name !in nominalFiles
            }) { "invalid additional JVM carrier class list" }
            val snapshot = LibrarySnapshot(path, archive, classes, exports, requirements, nominalClasses, moduleInterface.hex)
            if (receipt["classes"] != classIdentity(classes).hex) snapshot.reject("class file digest differs from the publication")
            val names = exportNames(exports.values)
            val contracts = exports.map { (symbol, export) ->
                val target = export.getValue("target")
                val compiler = export.getValue("kotlin")
                if (target != JVM_TARGET || compiler != kotlinJvmCompilerVersion) {
                    snapshot.reject("unsupported JVM ABI for '$symbol' (target $target, Kotlin $compiler); republish with this Lym version")
                }
                val method = snapshot.aliases.getValue(symbol)
                if (export["owner"] != method.className || export["method"] != names[ExportMethod(symbol, false)] ||
                    export["directMethod"] != names[ExportMethod(symbol, true)]) {
                    snapshot.reject("published JVM method differs from its public symbol '$symbol'")
                }
                val names = export.getValue("shared").takeIf { it.isNotEmpty() }?.split(',').orEmpty()
                if (names != names.distinct().sorted() || names.any { !sharedLibraryClass.matches(it) }) {
                    snapshot.reject("invalid exported JVM class list")
                }
                val shared = names.associateWith { name -> classes[name] ?: snapshot.reject("missing exported JVM class '$name'") }
                if (export["abi"] != libraryAbiIdentity(export, shared)) {
                    snapshot.reject("public JVM ABI digest differs")
                }
                val generic = export.getValue("generic").takeIf { it.isNotEmpty() }
                LibraryContract(method, export.getValue("descriptor"), shared, export, generic)
            }
            try {
                val shared = sharedClasses(contracts) + additionalCarriers.associateWith(classes::getValue)
                verifyClasses(contracts, shared, classes, nominalFiles, canonicalClasses.values.toSet())
            } catch (failure: IllegalArgumentException) {
                snapshot.reject(failure.message.orEmpty())
            } catch (_: IndexOutOfBoundsException) {
                snapshot.reject("malformed class file in the checked library")
            }
            return snapshot
        }
    }
}

internal class LibraryMethod(val method: JvmStaticMethod, val descriptor: String, val genericSignature: String?)

internal data class LibraryContract(
    val method: JvmStaticMethod, val descriptor: String,
    val sharedClasses: Map<String, ByteArray>, val receipt: Map<String, String>,
    val genericSignature: String?,
    val grouped: JvmGroupedEntry? = null,
    val payloads: Set<JvmResultType> = emptySet(),
) {
    val methods: List<LibraryMethod> get() = buildList {
        add(LibraryMethod(method.copy(methodName = receipt.getValue("method")), descriptor, genericSignature))
        receipt["directDescriptor"]?.let {
            add(LibraryMethod(method.copy(methodName = receipt.getValue("directMethod")), it, receipt.getValue("directGeneric").ifEmpty { null }))
        }
    }
    val symbol: String get() = receipt.getValue("symbol")

    fun requirement(): LibraryRequirement = LibraryRequirement(receipt.getValue("interface"), receipt.getValue("abi"))

    fun published(names: Map<ExportMethod, String>): LibraryContract =
        named(names.getValue(ExportMethod(symbol, false)), names[ExportMethod(symbol, true)])

    fun named(primary: String, direct: String?): LibraryContract = copy(receipt = buildMap {
        putAll(receipt)
        put("method", primary)
        if (grouped != null) put("directMethod", checkNotNull(direct))
        put("abi", libraryAbiIdentity(this, sharedClasses))
    })
}

internal data class LibraryRequirement(val interfaceIdentity: String, val abi: String)

internal data class PublishedJvmNominalClass(
    val classEntry: String, val abi: String, val surface: JvmNominalAbiSurface = JvmNominalAbiSurface.STORAGE,
)

private fun physicalContract(
    signature: JvmPhysicalMethodSignature, layouts: List<JvmNominalLayout>, identity: ArtifactIdentity, symbol: String,
    widths: List<Int>?, payloads: Set<JvmResultType>,
): LibraryContract {
    val grouped = JvmGroupedEntry.from(signature, widths)
    val nominal = JvmNominalAbi(layouts, nominalBoundary(signature.parameters, signature.result, signature.exceptionLayout),
        boundaryPayloads = payloads,
        physicalSignatures = listOfNotNull(signature, grouped?.direct), includeOtherInstances = false, includeProviderStorage = false)
    val descriptor = nominal.methodDescriptor(signature.parameters, signature.result)
    val generic = nominal.methodSignature(signature.parameters, signature.result)
    return libraryContract(signature, descriptor, nominal.classes + nominal.valueAbi.classes, identity, symbol, generic,
        grouped, nominal)
}

internal fun List<JvmNominalLayout>.importedNominalSlots(): List<Int> =
    indices.filter { slot ->
        val layout = this[slot]
        layout.placement == JvmNominalPlacement.IMPORTED_REFERENCE || layout.importedGenericClass ||
            layout.parentConstructor == JvmParentConstructor.Imported || layout.virtualSlots.any { it.worker == null }
    }

private fun libraryContract(
    signature: JvmPhysicalMethodSignature, descriptor: String, shared: Map<String, ByteArray>, identity: ArtifactIdentity, symbol: String,
    genericSignature: String?, grouped: JvmGroupedEntry?, nominal: JvmNominalAbi,
): LibraryContract = LibraryContract(signature.method, descriptor, shared, buildMap {
    val method = signature.method
    put("hint", parameterHint(signature.parameters))
    putAll(mapOf(
        "interface" to identity.hex,
        "symbol" to symbol,
        "owner" to method.className,
        "method" to method.methodName,
        "descriptor" to descriptor,
        "target" to JVM_TARGET,
        "kotlin" to kotlinJvmCompilerVersion,
    ))
    put("generic", genericSignature.orEmpty())
    grouped?.direct?.let {
        put("directMethod", it.method.methodName)
        put("directHint", parameterHint(it.parameters))
        put("directDescriptor", nominal.methodDescriptor(it.parameters, it.result))
        put("directGeneric", nominal.methodSignature(it.parameters, it.result).orEmpty())
    }
    put("shared", shared.keys.sorted().joinToString(","))
}, genericSignature, grouped, nominal.boundaryPayloads)

private fun sharedClasses(exports: List<LibraryContract>): Map<String, ByteArray> = buildMap {
    for (export in exports) for ((name, bytes) in export.sharedClasses) {
        val previous = putIfAbsent(name, bytes)
        require(previous == null || previous.contentEquals(bytes)) { "conflicting exported JVM shared class '$name'" }
    }
}

private fun verifyClasses(
    exports: List<LibraryContract>, shared: Map<String, ByteArray>, classes: Map<String, ByteArray>,
    nominalEntries: Set<String>,
    canonicalEntries: Set<String>,
) {
    val owners = exports.groupBy { it.method.className.replace('.', '/') }
    val permitted = owners.keys + (nominalEntries + canonicalEntries).map {
        it.substringBeforeLast('/', "").let { pkg -> if (pkg.isEmpty()) "\$Fns" else "$pkg/\$Fns" }
    }
    for ((name, bytes) in shared) {
        require(classes[name]?.contentEquals(bytes) == true) { "shared ABI class '$name' differs from its checked interface" }
    }
    require(canonicalEntries.all(shared::containsKey)) { "a public canonical JVM class needs its shared carrier" }
    for ((name, bytes) in classes) {
        val reader = ClassReader(bytes)
        val owner = reader.className
        require("$owner.class" == name) { "class name differs from its JAR entry '$name'" }
        val group = owners[owner]
        if (group != null) {
            verifyMethods(reader, group.flatMap { it.methods })
            continue
        }
        if (name in shared || name in nominalEntries || nominalEntries.any { isProviderNominalAuxiliaryClass(it, name) }) continue
        require(owner in permitted || permitted.any { name.startsWith("$it\$") && '/' !in name.removePrefix(it) }) {
            "unexpected JVM library class '$name'"
        }
    }
    if (exports.isEmpty()) {
        require(nominalEntries.isNotEmpty() || canonicalEntries.isNotEmpty()) { "JVM library has no public executable or class" }
        return
    }
    for (owner in owners.keys) require("$owner.class" in classes) { "missing published JVM owner '$owner'" }
}

private fun verifyMethods(reader: ClassReader, entries: List<LibraryMethod>) {
    val methods = entries.associateByTo(mutableMapOf()) { it.method.methodName to it.descriptor }
    require(methods.size == entries.size) { "duplicate published JVM method" }
    reader.accept(object : ClassVisitor(Opcodes.ASM9) {
        override fun visitMethod(
            access: Int, name: String, desc: String, genericSignature: String?, exceptions: Array<out String>?,
        ): MethodVisitor? {
            val required = Opcodes.ACC_PUBLIC or Opcodes.ACC_STATIC
            if (access and required == required) {
                val library = methods.remove(name to desc) ?: return null
                require(genericSignature == library.genericSignature) {
                    "published method '${library.method}' differs from its checked JVM generic signature"
                }
            }
            return null
        }
    }, ClassReader.SKIP_CODE or ClassReader.SKIP_DEBUG or ClassReader.SKIP_FRAMES)
    require(methods.isEmpty()) {
        val missing = methods.values.first()
        "published method '${missing.method}' lacks the checked JVM descriptor '${missing.descriptor}'"
    }
}

private fun classIdentity(classes: Map<String, ByteArray>): ArtifactIdentity = ArtifactIdentity.build("v0.43 JVM library classes") {
    count(classes.size)
    for ((name, bytes) in classes.toSortedMap()) {
        text(name)
        hash(ArtifactIdentity.content(bytes))
    }
}

private fun libraryAbiIdentity(receipt: Map<String, String>, shared: Map<String, ByteArray>): String =
    ArtifactIdentity.build("JVM library exported ABI") {
        for (field in listOf("interface", "symbol", "owner", "method", "hint", "descriptor", "generic", "target", "kotlin")) text(receipt.getValue(field))
        if ("directDescriptor" in receipt) {
            text("grouped direct entry")
            text(receipt.getValue("directMethod"))
            text(receipt.getValue("directHint"))
            text(receipt.getValue("directDescriptor"))
            text(receipt.getValue("directGeneric"))
        }
        hash(classIdentity(shared))
    }.hex

private fun archiveReceipt(
    exports: List<LibraryContract>, classDigest: String, interfaceIdentity: ArtifactIdentity,
): Map<String, String> = buildMap {
    put("format", receiptFormat)
    put("classes", classDigest)
    put("interface", interfaceIdentity.hex)
    for ((index, export) in exports.sortedBy { it.symbol }.withIndex()) {
        require(export.receipt["interface"] == interfaceIdentity.hex) {
            "JVM export '${export.symbol}' belongs to a different publication"
        }
        for ((field, value) in export.receipt) {
            if (field != "interface") put("$exportPrefix$index.$field", value)
        }
    }
}

private fun readReceipt(bytes: ByteArray): Map<String, String> = buildMap {
    for (line in bytes.toString(Charsets.UTF_8).lineSequence()) {
        if (line.isEmpty()) continue
        val fields = line.split('=', limit = 2)
        require(fields.size == 2 && putIfAbsent(fields[0], fields[1]) == null) { "invalid JVM library receipt" }
    }
}

private fun readExports(receipt: Map<String, String>, moduleInterface: ArtifactIdentity): Map<String, Map<String, String>> {
    val methodFields = setOf("symbol", "owner", "method", "descriptor", "target", "kotlin")
    val header = setOf("format", "classes")
    val exports = sortedMapOf<Int, MutableMap<String, String>>()
    for ((key, value) in receipt) {
        if (key in header || key == "interface" || key == "carriers" || key.startsWith(requirementPrefix) && key.length > requirementPrefix.length ||
            key.startsWith(nominalPrefix) && key.length > nominalPrefix.length ||
            key.startsWith(canonicalPrefix) && key.length > canonicalPrefix.length) continue
        val fields = key.removePrefix(exportPrefix).split('.', limit = 2)
        val index = fields.first().toIntOrNull()
        require(key.startsWith(exportPrefix) && fields.size == 2 && index != null && index.toString() == fields.first()) {
            "invalid JVM export receipt"
        }
        exports.getOrPut(index) { linkedMapOf() }[fields[1]] = value
    }
    require(exports.keys.withIndex().all { it.index == it.value }) { "invalid JVM export table" }
    val expected = methodFields + setOf("generic", "shared", "abi", "hint")
    val bySymbol = exports.values.associate { export ->
        require(export.keys == expected || export.keys == expected + setOf("directDescriptor", "directGeneric", "directHint", "directMethod")) {
            "invalid JVM export receipt"
        }
        val symbol = export.getValue("symbol")
        require(symbol.isNotEmpty()) { "empty JVM export symbol" }
        symbol to (export + ("interface" to moduleInterface.hex))
    }
    require(bySymbol.size == exports.size) { "duplicate JVM export symbol" }
    return bySymbol
}

private fun archiveFiles(bytes: ByteArray): Map<String, ByteArray> = buildMap {
    var remaining = maxLibraryBytes
    ZipInputStream(bytes.inputStream()).use { archive ->
        while (true) {
            val entry = archive.nextEntry ?: break
            require(!entry.isDirectory) { "unexpected directory in JVM library '${entry.name}'" }
            require(entry.name.endsWith(".class") || entry.name in setOf(JVM_TARGET_LIBRARY, KOTLIN_EXECUTABLE_MANIFEST, LYM_LICENSE_PATH)) {
                "unsupported JVM library resource '${entry.name}'"
            }
            val data = archive.readNBytes(remaining + 1)
            require(data.size <= remaining) { "expanded JVM library exceeds the byte limit" }
            require(putIfAbsent(entry.name, data) == null) { "duplicate JVM library entry '${entry.name}'" }
            remaining -= data.size
        }
    }
}

private const val maxLibraryBytes = 64 * 1024 * 1024
private const val receiptFormat = "9"
private const val exportPrefix = "export."
private const val requirementPrefix = "requires."
private const val nominalPrefix = "nominal."
private const val canonicalPrefix = "canonical."
