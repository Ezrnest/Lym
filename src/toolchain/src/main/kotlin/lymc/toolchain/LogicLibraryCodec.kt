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
import lymc.elab.LogicSymbol
import lymc.elab.ReceiverMember
import lymc.elab.ReceiverMemberKind
import lymc.frontend.ast.Visibility
import lymc.sir.NominalMemberKind

/** Public logical interfaces and explicitly requested source-free local snapshots. */
internal object LogicLibraryCodec {
    const val maxBytes = 64 * 1024 * 1024
    // Ordinary function identities include the normalized parameter signature even for a single declaration.
    private const val interfaceVersion = 0x4C594D2E
    private const val snapshotVersion = 0x4C594D2F

    fun interfaceIdentity(claim: PublishedLogicModule): ArtifactIdentity {
        check(claim.surface != null)
        return ArtifactIdentity.content(encode(LogicLibraryContents(emptyMap(), mapOf(claim.name to claim))))
    }

    fun encode(contents: LogicLibraryContents): ByteArray {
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
                values(claim.packages.values) { pkg ->
                    writeString(pkg.name)
                    values(pkg.files) { file ->
                        writeString(file.origin)
                        values(file.declarations) { values(it, ::symbol) }
                        values(file.importedNames, ::name)
                        values(file.explicitAxioms, ::name)
                    }
                    values(pkg.aliases) { alias ->
                        writeString(alias.spelling)
                        name(alias.name)
                        writeString(alias.owner)
                    }
                }
                val payload = if (isInterface) LibraryInterfaceCodec.encode(checkNotNull(claim.surface))
                    else ModuleReplayCodec.encode(claim.steps)
                writeInt(payload.size)
                write(payload)
            }
        }
        return bytes.toByteArray()
    }

    fun decode(input: DataInputStream, allowLocalSnapshot: Boolean = false): LogicLibraryContents {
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
                val packages = unique(values {
                    val packageName = readRequiredString()
                    format(validLibraryPackage(packageName), "invalid published package '$packageName'")
                    val files = values {
                        ReplayFileScope(readRequiredString(), values { values(::symbol) }, names(), names())
                    }
                    val aliases = values { LibraryAlias(readRequiredString(), name(), readRequiredString()) }
                    packageName to PublishedLogicPackage(packageName, files, aliases)
                })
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
            format(available() == 0, "trailing logic library data")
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

// The first two tags retain the original optional-name encoding. A curried Core type
// alone cannot distinguish (x)(y, z) from (x)(y)(z).
private enum class ParameterTag(
    val grouped: Boolean = false, val requires: Boolean = false, val returnsFunction: Boolean = false,
) {
    ABSENT, SINGLE, GROUPED(true), GROUPED_REQUIRES(true, true), FUNCTION_ALIAS,
    RETURNED(returnsFunction = true), GROUPED_RETURNED(true, returnsFunction = true), GROUPED_REQUIRES_RETURNED(true, true, true),
    GROUPED_WORKER(grouped = true),
}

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
    val tag = when {
        symbol.effectGroupWorker -> ParameterTag.GROUPED_WORKER
        symbol.resultParameterGroups.isNotEmpty() -> when {
            symbol.finalRequirementNames.isNotEmpty() -> ParameterTag.GROUPED_REQUIRES_RETURNED
            symbol.parameterGroupSizes.isNotEmpty() -> ParameterTag.GROUPED_RETURNED
            else -> ParameterTag.RETURNED
        }
        symbol.finalRequirementNames.isNotEmpty() -> ParameterTag.GROUPED_REQUIRES
        symbol.parameterGroupSizes.isNotEmpty() -> ParameterTag.GROUPED
        symbol.aliasParameterGroups.isNotEmpty() -> ParameterTag.FUNCTION_ALIAS
        symbol.parameterNames != null -> ParameterTag.SINGLE
        else -> ParameterTag.ABSENT
    }
    writeByte(tag.ordinal)
    if (tag != ParameterTag.ABSENT) values(requireNotNull(symbol.parameterNames), ::writeString)
    if (symbol.parameterGroupSizes.isNotEmpty()) values(symbol.parameterGroupSizes, ::writeInt)
    if (tag.requires) values(symbol.finalRequirementNames, ::writeString)
    if (tag.returnsFunction) values(symbol.resultParameterGroups, ::writeInt)
    if (tag == ParameterTag.FUNCTION_ALIAS) values(symbol.aliasParameterGroups, ::writeInt)
}

private fun ReplayReader.symbol(): LogicSymbol {
    val spelling = readRequiredString()
    val name = name()
    val visibility = readTag(Visibility.entries)
    val implicit = index()
    val primary = flag()
    val member = optional { ReceiverMember(index(), readTag(ReceiverMemberKind.entries), readTag(NominalMemberKind.entries)) }
    val operator = readString()
    val tag = readTag(ParameterTag.entries)
    val parameters = if (tag == ParameterTag.ABSENT) null else values(::readRequiredString)
    val groups = if (tag.grouped) {
        values(::index).also { sizes ->
            val total = sizes.sumOf { it.toLong() }
            val named = if (tag == ParameterTag.GROUPED_WORKER) total else sizes.firstOrNull()?.toLong()
            format(sizes.size >= 2 && named == parameters.orEmpty().size.toLong() - implicit &&
                total <= Int.MAX_VALUE, "invalid parameter groups for '$name'")
        }
    } else emptyList()
    val requirements = if (tag.requires) {
        values(::readString).also { names ->
            val named = names.filterNotNull()
            format(names.isNotEmpty() && named.distinct().size == named.size && groups.drop(1).all { it > 0 },
                "invalid final group requirements for '$name'")
        }
    } else emptyList()
    fun arrows() = values(::index).also { sizes ->
        format(sizes.isNotEmpty() && sizes.all { it > 0 } && sizes.sumOf { it.toLong() } <= Int.MAX_VALUE,
            "invalid function groups for '$name'")
    }
    val aliasGroups = if (tag == ParameterTag.FUNCTION_ALIAS) arrows() else emptyList()
    val resultGroups = if (tag.returnsFunction) arrows() else emptyList()
    return LogicSymbol(spelling, name, visibility, implicit, primary, member, operator, parameters,
        parameterGroupSizes = groups, finalRequirementNames = requirements, aliasParameterGroups = aliasGroups,
        resultParameterGroups = resultGroups, effectGroupWorker = tag == ParameterTag.GROUPED_WORKER)
}

private fun ReplayReader.names() = values(::name).let { names ->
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
