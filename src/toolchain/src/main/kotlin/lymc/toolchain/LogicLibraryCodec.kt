package lymc.toolchain

import java.io.ByteArrayInputStream
import java.io.DataInputStream
import lymc.artifact.ArtifactIdentity
import lymc.artifact.BoundedBytes
import lymc.artifact.format
import lymc.artifact.readCount
import lymc.artifact.readRequiredString
import lymc.artifact.readString
import lymc.artifact.readTag
import lymc.artifact.writeString
import lymc.elab.BindingQuery
import lymc.elab.DeclarationShape
import lymc.core.LName
import lymc.elab.LogicSymbol
import lymc.elab.ReceiverMember
import lymc.elab.ReceiverMemberKind
import lymc.frontend.SourceOperatorFixity
import lymc.frontend.SourceOperators
import lymc.frontend.SourceShape
import lymc.frontend.groupWidths
import lymc.frontend.ast.Visibility
import lymc.sir.NominalMemberKind

/** Public logical interfaces and explicitly requested source-free local snapshots. */
internal object LogicLibraryCodec {
    const val maxBytes = 64 * 1024 * 1024
    // 30 and 32 each described incompatible public interfaces on different branches.
    private const val interfaceVersion = 0x4C594D35
    private const val snapshotVersion = 0x4C594D33
    private const val jvmNamesVersion = 0x4A564D01
    private val methodName = Regex("""[\p{L}_$][\p{L}\p{Nd}_$]*""")

    private fun checkJvmMethod(symbol: String, method: String, direct: String?) {
        format(method.matches(methodName) && (direct == null || direct.matches(methodName)),
            "invalid published JVM method for '$symbol'")
    }

    fun interfaceIdentity(claim: PublishedLogicModule): ArtifactIdentity {
        check(claim.surface != null)
        return ArtifactIdentity.content(encode(LogicLibraryContents(emptyMap(), mapOf(claim.name to claim))))
    }

    fun encode(contents: LogicLibraryContents, includeTactics: Boolean = true): ByteArray {
        val bytes = BoundedBytes(maxBytes)
        val isInterface = contents.modules.values.all { it.surface != null }
        require(isInterface || contents.modules.values.none { it.surface != null }) { "cannot mix replay and public interface sections" }
        ReplayWriter(bytes).apply {
            writeInt(if (isInterface) interfaceVersion else snapshotVersion)
            values(contents.bootstrap.entries) { (name, identity) ->
                writeString(name)
                writeString(identity.hex)
            }
            values(contents.modules.values) { claim ->
                writeString(claim.name)
                values(claim.imports, ::writeString)
                values(claim.externalInterfaces.toSortedMap().entries) { (pkg, identity) ->
                    writeString(pkg)
                    writeString(identity.hex)
                }
                if (isInterface) {
                    values(claim.interfaceImports.sorted(), ::writeString)
                }
                writePackages(this, claim.packages.values)
                val payload = if (isInterface) LibraryInterfaceCodec.encode(checkNotNull(claim.surface), includeTactics)
                    else ModuleReplayCodec.encodeLocal(claim.steps)
                writeInt(payload.size)
                write(payload)
            }
        }
        return bytes.toByteArray()
    }

    internal fun writePackages(
        writer: ReplayWriter, packages: Collection<PublishedLogicPackage>, importIds: Map<LName, Int>? = null,
    ) = with(writer) {
        values(packages) { pkg ->
            writeString(pkg.name)
            values(pkg.files) { file ->
                writeString(file.origin)
                values(file.declarations) { values(it, ::symbol) }
                values(file.importedNames) { if (importIds == null) name(it) else writeInt(importIds.getValue(it)) }
                values(file.explicitAxioms, ::name)
            }
            values(pkg.aliases) { alias ->
                writeString(alias.spelling)
                name(alias.name)
                writeString(alias.owner)
            }
        }
    }

    internal fun readPackages(
        reader: ReplayReader, imports: List<LName>? = null,
    ): Map<String, PublishedLogicPackage> = with(reader) {
        unique(values {
            val packageName = readRequiredString()
            format(validLibraryPackage(packageName), "invalid published package '$packageName'")
            val files = values {
                ReplayFileScope(readRequiredString(), values { values(::symbol) }, names(imports), names())
            }
            val aliases = values { LibraryAlias(readRequiredString(), name(), readRequiredString()) }
            packageName to PublishedLogicPackage(packageName, files, aliases)
        })
    }

    /** A JVM publication adds names for the selected module after the exact logical publication. */
    fun withJvmNames(publication: ByteArray, module: String, names: Map<String, Pair<String, String?>>): ByteArray {
        if (names.isEmpty()) return publication
        val bytes = BoundedBytes(maxBytes)
        ReplayWriter(bytes).apply {
            write(publication)
            writeInt(jvmNamesVersion)
            writeString(module)
            values(names.toSortedMap().entries) { (symbol, methods) ->
                checkJvmMethod(symbol, methods.first, methods.second)
                writeString(symbol)
                writeString(methods.first)
                writeString(methods.second)
            }
        }
        return bytes.toByteArray()
    }

    fun readJvmNames(input: DataInputStream, contents: LogicLibraryContents): JvmExports {
        with(ReplayReader(input, emptyList())) {
            format(readInt() == jvmNamesVersion, "unsupported JVM name table")
            val module = readRequiredString()
            val surface = contents.modules[module]?.surface ?: throw java.io.IOException("no public interface for '$module'")
            val names = unique(values {
                val symbol = readRequiredString()
                val method = readRequiredString()
                val direct = readString()
                checkJvmMethod(symbol, method, direct)
                symbol to (method to direct)
            })
            val owned = surface.signatures.keys.mapTo(hashSetOf()) { it.value }
            surface.effects.mapTo(owned) { it.name.value }
            format(names.isNotEmpty() && owned.containsAll(names.keys), "invalid JVM exports for '$module'")
            return JvmExports(module, names)
        }
    }

    /** Consume just the logical section so the file reader can hash it independently of target names. */
    fun readContents(input: DataInputStream, allowLocalSnapshot: Boolean = false): LogicLibraryContents {
        format(input.available() <= maxBytes, "logic library exceeds the byte limit")
        val reader = ReplayReader(input, emptyList())
        with(reader) {
            val formatVersion = readInt()
            val isInterface = formatVersion == interfaceVersion
            format(formatVersion == snapshotVersion || isInterface,
                "unsupported logic library format; republish with this toolchain")
            format(isInterface || allowLocalSnapshot, "expected a public interface; republish with this toolchain")
            val bootstrap = unique(values { readRequiredString() to ArtifactIdentity.parse(readRequiredString()) })
            format(bootstrap.keys.all { it.startsWith("lym.") && validPackageName(it) }, "invalid bootstrap dependency")
            val modules = unique(values {
                val moduleName = readRequiredString()
                format(validLibraryName(moduleName), "invalid published module '$moduleName'")
                val imports = values(::readRequiredString)
                format(imports.firstOrNull() == "lym.core" && imports.distinct().size == imports.size,
                    "invalid dependencies for '$moduleName'")
                val externalInterfaces = unique(values {
                    readRequiredString() to ArtifactIdentity.parse(readRequiredString())
                })
                val interfaceImports = if (isInterface) {
                    val packages = values(::readRequiredString)
                    format(packages.distinct().size == packages.size && "lym.core" in packages && imports.containsAll(packages),
                        "invalid public import scope for '$moduleName'")
                    packages.toSet()
                } else emptySet()
                val packages = readPackages(reader)
                format(packages.isNotEmpty(), "no packages in '$moduleName'")
                val length = readCount(available())
                val payload = DataInputStream(ByteArrayInputStream(readNBytes(length)))
                val steps = if (isInterface) emptyList() else ModuleReplayCodec.decode(payload)
                val surface = if (isInterface) {
                    val sourceParameters = buildMap {
                        for (pkg in packages.values) for (file in pkg.files) for (declaration in file.declarations) {
                            for (symbol in declaration) if (symbol.implicitParameters > 0) put(symbol.name, symbol.implicitParameters)
                        }
                    }
                    LibraryInterfaceCodec.decode(payload, sourceParameters)
                } else null
                if (isInterface) format(packages.values.all { pkg -> pkg.files.all { file ->
                    file.declarations.flatten().all { it.visibility == Visibility.PUBLIC } &&
                        file.importedNames.isEmpty() && file.explicitAxioms.isEmpty()
                } }, "private source metadata in a public interface")
                moduleName to PublishedLogicModule(moduleName, imports, packages, steps, surface, externalInterfaces, interfaceImports)
            })
            format(modules.isNotEmpty(), "empty logic library")
            val packages = modules.values.flatMap { it.packages.keys }
            format(packages.distinct().size == packages.size, "package belongs to multiple published modules")
            val available = bootstrap.keys + packages
            for (claim in modules.values) {
                val external = claim.externalInterfaces.keys
                format(external.all { validLibraryPackage(it) && it in claim.imports && it !in available } &&
                    claim.imports.all { (it in available || it in external) && it !in claim.packages },
                    "invalid dependency closure for '${claim.name}'")
            }
            return LogicLibraryContents(bootstrap, modules)
        }
    }
}

private enum class DeclarationTag { NONE, FUNCTION, ALIAS, VALUE, PARENT, OUTPUTS, INSTANCE, DECISION, DERIVED_DECISION }
private enum class ShapeTag { NONE, PARAMETER, APPLIED, FUNCTION, PROGRAM, CONTRACTED_TOTAL }
private const val maxShapeDepth = 256
private const val maxShapeChildren = 1_000_000

private fun SourceShape.TotalContract.validate() {
    format(requirements.size <= maxShapeChildren && (requirements.isNotEmpty() || hasPostcondition),
        "invalid total callback contract")
    val labels = hashSetOf<String>()
    for (name in requirements) if (name != null) {
        format(name.isNotBlank() && labels.add(name), "invalid total callback precondition label")
    }
}

/** Library publication and proof replay must agree on every source-level type distinction. */
internal fun DeclarationShape?.writeShape(
    tag: (Int) -> Unit, number: (Int) -> Unit, label: (String?) -> Unit, identity: (LName) -> Unit,
) {
    fun write(type: SourceShape?, depth: Int) {
        format(depth <= maxShapeDepth, "source type exceeds the module replay depth limit")
        fun children(types: List<SourceShape?>) {
            format(types.size <= maxShapeChildren, "invalid function groups: too many arguments")
            number(types.size)
            for (child in types) write(child, depth + 1)
        }
        when (type) {
            null -> tag(ShapeTag.NONE.ordinal)
            is SourceShape.Parameter -> {
                tag(ShapeTag.PARAMETER.ordinal)
                number(type.index)
            }
            is SourceShape.Applied -> {
                tag(ShapeTag.APPLIED.ordinal)
                children(type.arguments)
            }
            is SourceShape.Function -> {
                val contract = type.totalContract
                if (contract == null) {
                    tag(if (type.isProgram) ShapeTag.PROGRAM.ordinal else ShapeTag.FUNCTION.ordinal)
                } else {
                    format(!type.isProgram && type.parameters.isNotEmpty(), "invalid total callback group")
                    contract.validate()
                    tag(ShapeTag.CONTRACTED_TOTAL.ordinal)
                    number(contract.requirements.size)
                    contract.requirements.forEach(label)
                    tag(if (contract.hasPostcondition) 1 else 0)
                }
                children(type.parameters)
                write(type.result, depth + 1)
            }
        }
    }
    when (this) {
        null -> tag(DeclarationTag.NONE.ordinal)
        DeclarationShape.Parent -> tag(DeclarationTag.PARENT.ordinal)
        is DeclarationShape.Decision -> {
            tag(DeclarationTag.DECISION.ordinal)
            identity(relation)
        }
        is DeclarationShape.Outputs -> {
            tag(DeclarationTag.OUTPUTS.ordinal)
            number(positions.size)
            positions.sorted().forEach(number)
        }
        is DeclarationShape.Function -> {
            tag(when {
                decision != null -> DeclarationTag.DERIVED_DECISION
                instance != null -> DeclarationTag.INSTANCE
                else -> DeclarationTag.FUNCTION
            }.ordinal)
            decision?.let(identity)
            instance?.let {
                identity(it.source)
                identity(it.target)
            }
            number(groupCount)
            write(type, 0)
        }
        is DeclarationShape.Alias -> {
            tag(DeclarationTag.ALIAS.ordinal)
            write(type, 0)
        }
        is DeclarationShape.Value -> {
            tag(DeclarationTag.VALUE.ordinal)
            write(type, 0)
        }
    }
}

private fun ReplayReader.readShape(name: LName, implicit: Int): DeclarationShape? {
    fun read(depth: Int, declarationGroups: Int = 0): SourceShape? {
        format(depth <= maxShapeDepth, "source type exceeds the module replay depth limit")
        fun children() = List(readCount(minOf(maxShapeChildren, available()))) { read(depth + 1) }
        return when (val tag = readTag(ShapeTag.entries)) {
            ShapeTag.NONE -> null
            ShapeTag.PARAMETER -> SourceShape.Parameter(readCount(implicit - 1))
            ShapeTag.APPLIED -> SourceShape.Applied(children()).also {
                format(it.arguments.any { argument -> argument != null }, "empty type application shape for '$name'")
            }
            ShapeTag.FUNCTION, ShapeTag.PROGRAM, ShapeTag.CONTRACTED_TOTAL -> {
                val contract = if (tag == ShapeTag.CONTRACTED_TOTAL) {
                    format(declarationGroups == 0, "unexpected callback contract on declaration '$name'")
                    val labels = List(readCount(minOf(maxShapeChildren, available() / Int.SIZE_BYTES))) { readString() }
                    SourceShape.TotalContract(labels, flag()).also { it.validate() }
                } else null
                val parameters = children()
                val program = tag == ShapeTag.PROGRAM
                format(depth == 0 && declarationGroups > 0 || program || parameters.isNotEmpty(), "invalid function groups for '$name'")
                SourceShape.Function(parameters, read(depth + 1, (declarationGroups - 1).coerceAtLeast(0)), program, contract)
            }
        }
    }
    fun type() = read(0) ?: throw java.io.IOException("missing source type for '$name'")
    return when (val tag = readTag(DeclarationTag.entries)) {
        DeclarationTag.NONE -> null
        DeclarationTag.PARENT -> DeclarationShape.Parent
        DeclarationTag.DECISION -> DeclarationShape.Decision(this.name())
        DeclarationTag.OUTPUTS -> {
            val positions = List(readCount(minOf(maxShapeChildren, available() / Int.SIZE_BYTES))) { index() }
            format(positions.isNotEmpty() && positions.zipWithNext().all { (a, b) -> a < b },
                "invalid dictionary output positions for '$name'")
            DeclarationShape.Outputs(java.util.Set.copyOf(positions))
        }
        DeclarationTag.ALIAS -> DeclarationShape.Alias(type())
        DeclarationTag.VALUE -> DeclarationShape.Value(type())
        DeclarationTag.FUNCTION, DeclarationTag.INSTANCE, DeclarationTag.DERIVED_DECISION -> {
            val decision = if (tag == DeclarationTag.DERIVED_DECISION) this.name() else null
            val instance = if (tag == DeclarationTag.INSTANCE) BindingQuery.Instances(this.name(), this.name()) else null
            val groups = index()
            val function = read(0, groups) as? SourceShape.Function
                ?: throw java.io.IOException("missing function shape for '$name'")
            format(groups in 1..function.groupWidths().size, "invalid parameter groups for '$name'")
            DeclarationShape.Function(function, groups, instance, decision)
        }
    }
}

// This slot was a Boolean before custom notation was exported. Fail closed on missing syntax.
private const val customSyntaxTag = 2

private fun ReplayWriter.symbol(symbol: LogicSymbol) {
    writeString(symbol.spelling)
    name(symbol.name)
    writeByte(symbol.visibility.ordinal)
    writeInt(symbol.implicitParameters)
    writeBoolean(symbol.primaryConstructor)
    optional(symbol.member) { member ->
        writeInt(member.arity)
        writeByte(member.kind.ordinal)
        writeByte(member.nominalKind.ordinal)
    }
    writeString(symbol.operatorName)
    symbol.customOperator?.let {
        check(it.canonicalName == symbol.operatorName && !it.isBuiltin)
        writeByte(customSyntaxTag)
        writeByte(it.fixity.ordinal)
        writeInt(it.precedence)
    }
    optional(symbol.parameterNames) { values(it, ::writeString) }
    symbol.sourceShape.writeShape(::writeByte, ::writeInt, ::writeString, ::name)
    values(symbol.finalRequirementNames, ::writeString)
    writeBoolean(symbol.effectGroupWorker)
}

private fun ReplayReader.symbol(): LogicSymbol {
    val spelling = readRequiredString()
    val name = name()
    val visibility = readTag(Visibility.entries)
    val implicit = index()
    val primary = flag()
    val member = optional { ReceiverMember(index(), readTag(ReceiverMemberKind.entries), readTag(NominalMemberKind.entries)) }
    val operator = readString()
    // Built-in operator names have fixed syntax. Only custom names carry a syntax payload.
    val custom = operator?.takeUnless { key -> SourceOperators.all.any { it.canonicalName == key } }?.let { key ->
        format(readUnsignedByte() == customSyntaxTag, "missing operator syntax for '$name', republish the library")
        val fixity = readTag(SourceOperatorFixity.entries)
        val precedence = readInt()
        val token = SourceOperators.tokenForCanonicalName(key, fixity.arity)
        val syntax = token?.let { SourceOperators.customOperator(it, fixity, precedence) }
        // Prefix and postfix notations can have the same spelling and arity but distinct bindings.
        format(syntax?.canonicalName == key, "invalid custom operator syntax for '$name'")
        syntax
    }
    val parameters = optional { values(::readRequiredString) }
    val shape = readShape(name, implicit)
    val requirements = values(::readString)
    val worker = flag()
    val callable = shape as? DeclarationShape.Function
    if (callable != null) {
        val named = if (worker) callable.parameterGroups.sum() else callable.type.parameters.size
        format(parameters != null && named == parameters.size - implicit, "invalid parameter groups for '$name'")
    }
    if (worker) {
        format(callable != null && callable.groupCount > 1 && callable.type.isProgram && requirements.isEmpty(),
            "invalid grouped worker for '$name'")
    }
    if (requirements.isNotEmpty()) {
        val named = requirements.filterNotNull()
        format(callable != null && callable.groupCount > 1 && !callable.type.isProgram &&
            named.distinct().size == named.size && callable.parameterGroups.drop(1).all { it > 0 },
            "invalid final group requirements for '$name'")
    }
    return LogicSymbol(spelling, name, visibility, implicit, primary, member, operator, parameters,
        sourceShape = shape, finalRequirementNames = requirements, effectGroupWorker = worker, customOperator = custom)
}

private fun ReplayReader.names(imports: List<LName>? = null) = values {
    if (imports == null) name() else imports[readCount(imports.lastIndex)]
}.let { names ->
    names.toSet().also { format(it.size == names.size, "duplicate name in a library file scope") }
}

private fun <K, V> unique(entries: List<Pair<K, V>>): Map<K, V> = entries.toMap().also {
    format(it.size == entries.size, "duplicate name in the logic library")
}

internal fun validLibraryName(name: String): Boolean =
    !reservedLibraryPackage(name) && validLibraryPackage(name)

internal fun reservedLibraryPackage(name: String): Boolean = name == "lym" || name.startsWith("lym.")

internal fun validLibraryPackage(name: String): Boolean =
    name != "<root>" && name != "<prelude>" && name != "lym" && validPackageName(name)

private fun validPackageName(name: String): Boolean =
    name.split('.').all { part -> part.isNotBlank() && part.none { it in "/\\:" || it.isISOControl() } }
