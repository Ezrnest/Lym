package lymc.core

import java.io.DataOutputStream
import java.io.OutputStream
import java.security.DigestOutputStream
import java.security.MessageDigest
import java.util.HexFormat
import java.util.IdentityHashMap

/** Content identity for checked computation evidence and external host-reference reporting. */
internal class CoreDefinitionFingerprint private constructor(
    private val environment: LymEnvironment,
    maxNodes: Int,
    private val maxDepth: Int,
    private val maxPayload: Int,
    private val purpose: Purpose,
) {
    constructor(environment: LymEnvironment, maxNodes: Int = 12_288, maxDepth: Int = 160, maxPayload: Int = 8_192) :
        this(environment, maxNodes, maxDepth, maxPayload, Purpose.REFERENCE_IDENTITY)

    private enum class Purpose { REFERENCE_IDENTITY, CODE_SCOPE }
    private val pending = ArrayDeque<LName>()
    private val names = HashSet<LName>()
    private val privateNames = mutableMapOf<LName, Int>()
    private val terms = IdentityHashMap<LymTerm, ByteArray>()
    private val levels = IdentityHashMap<CoreLevel, ByteArray>()
    private var budget = maxNodes

    fun read(root: LName): Result? {
        reference(root)
        val entries = linkedMapOf<LName, Pair<LDeclaration, ByteArray>>()
        try {
            while (pending.isNotEmpty()) {
                val name = pending.removeLast()
                val declaration = environment.lookup(name) ?: return null
                entries[name] = declaration to declarationHash(declaration)
            }
        } catch (_: Limit) {
            return null
        }
        val hash = digest {
            text("lym.checked-definition.v2")
            name(root)
            writeInt(entries.size)
            for ((_, entry) in entries) write(entry.second)
        }
        return Result(HexFormat.of().formatHex(hash), java.util.Map.copyOf(entries.mapValues { it.value.first }))
    }

    companion object {
        fun computationScope(environment: LymEnvironment, terms: List<LymTerm>): Result? {
            val scope = CoreDefinitionFingerprint(environment, 1_000_000, 512, 1_048_576, Purpose.CODE_SCOPE)
            return try {
                val hash = scope.computationHash(terms) ?: return null
                Result(hash, scope.names.associateWith { checkNotNull(environment.lookup(it)) })
            } catch (_: Limit) {
                null
            }
        }

        /** Exact scope of a portable proof. Unlike host-reference reporting, this
         * includes private names, sealed implementations and active operations. */
        fun computation(environment: LymEnvironment, terms: List<LymTerm>): String? {
            val fingerprint = CoreDefinitionFingerprint(environment, 1_000_000, 512, 1_048_576, Purpose.CODE_SCOPE)
            return try {
                fingerprint.computationHash(terms)
            } catch (_: Limit) {
                null
            }
        }
    }

    private fun computationHash(roots: List<LymTerm>): String? {
        val inputs = roots.map { termHash(it, 0) }
        val declarations = mutableListOf<ByteArray>()
        while (pending.isNotEmpty()) {
            val declaration = environment.lookup(pending.removeLast()) ?: return null
            declarations.add(declarationHash(declaration))
        }
        return HexFormat.of().formatHex(digest {
            text("lym.computation-scope.v1")
            writeInt(inputs.size)
            inputs.forEach { write(it) }
            writeInt(declarations.size)
            declarations.forEach { write(it) }
        })
    }

    class Result(val hash: String, val declarations: Map<LName, LDeclaration>)

    private fun reference(name: LName) {
        if (!names.add(name)) return
        charge()
        pending += name
    }

    private fun declarationHash(declaration: LDeclaration): ByteArray = digest {
        name(declaration.name)
        writeByte(declaration.kind.ordinal)
        writeByte(declaration.transparency.ordinal)
        writeByte(declaration.origin.ordinal)
        writeInt(declaration.universeParameters.size)
        declaration.universeParameters.forEach(::writeInt)
        write(termHash(declaration.type, 0))
        if (purpose == Purpose.CODE_SCOPE) {
            writeBoolean(declaration.trusted)
            writeNames(declaration.proofDependencies.sorted())
            val native = environment.nativeOperations[declaration.name]
            writeBoolean(native != null)
            if (native != null) {
                text(native.operation.ruleId)
                writeNames(native.dependencies.keys.sorted())
            }
        }
        val exposed = declaration.value?.takeIf { purpose == Purpose.CODE_SCOPE || declaration.transparency == CoreTransparency.TRANSPARENT }
        writeBoolean(exposed != null)
        exposed?.let { write(termHash(it, 0)) }
        val family = environment.lookupInductive(declaration.name)
        writeBoolean(family != null)
        if (family != null) familyMetadata(family)
    }

    private fun DataOutputStream.familyMetadata(family: LInductiveClass) {
        writeInt(family.parameterCount)
        writeInt(family.indexCount)
        recursorMetadata(family.recursor)
        writeBoolean(family is LRecordClass)
        if (family is LRecordClass) {
            writeInt(family.fieldCount)
            for ((field, projection) in family.fieldNames.zip(family.projectionNames)) {
                text(field)
                name(projection)
                reference(projection)
            }
        }
        val nested = family.nestedRecursor ?: return
        text("nested-spines.v1")
        recursorMetadata(nested)
        writeInt(nested.nestedSpines.size)
        for (spine in nested.nestedSpines) {
            write(termHash(spine.head, 0))
            reference(spine.head.name.child("rec"))
            reference(spine.empty)
            reference(spine.cons)
            name(spine.empty)
            name(spine.cons)
            writeBoolean(spine.emptyFirst)
        }
    }

    private fun DataOutputStream.recursorMetadata(recursor: CoreRecursor) {
        reference(recursor.recursorName)
        writeByte(recursor.motivePolicy.ordinal)
        writeInt(recursor.motiveLevelParameter ?: -1)
        writeInt(recursor.blockInductiveNames.size)
        for (name in recursor.blockInductiveNames) {
            reference(name)
            name(name)
        }
        writeInt(recursor.constructorCases.size)
        for (case in recursor.constructorCases) {
            reference(case.constructorName)
            reference(case.inductiveName)
            name(case.inductiveName)
            name(case.constructorName)
            writeInt(case.fieldCount)
            writeInt(case.recursiveFields.size)
            for (field in case.recursiveFields) {
                name(field.inductiveName)
                reference(field.inductiveName)
                writeInt(field.fieldOffset)
                writeInt(field.constructorPrefixSize)
                writeInt(field.indexTerms.size)
                field.indexTerms.forEach { write(termHash(it, 0)) }
                writeInt(field.higherOrderBinders.size)
                field.higherOrderBinders.forEach { write(termHash(it.type, 0)) }
                if (recursor.nestedSpines.isNotEmpty()) writeInt(field.nestedSpineIndex ?: -1)
            }
        }
    }

    private fun termHash(term: LymTerm, depth: Int): ByteArray = terms[term] ?: digest {
        charge(depth)
        when (term) {
            is LymTerm.BVar -> { writeByte(0); writeInt(term.index) }
            is LymTerm.Sort -> { writeByte(1); write(levelHash(term.level, depth + 1)) }
            is LymTerm.Const -> {
                writeByte(2)
                reference(term.name)
                name(term.name)
                writeInt(term.levels.size)
                term.levels.forEach { write(levelHash(it, depth + 1)) }
            }
            is LymTerm.App -> writeByte(3)
            is LymTerm.Pi -> writeByte(if (CheckedGhostBinder.isMarked(term.nameHint)) 15 else 4)
            is LymTerm.Lam -> writeByte(if (CheckedGhostBinder.isMarked(term.nameHint)) 16 else 5)
            is LymTerm.Let -> writeByte(6)
            is LymTerm.Literal -> when (val value = term.value) {
                is CoreLiteral.NatValue -> { writeByte(7); integer(value.value) }
                is CoreLiteral.IntValue -> { writeByte(8); integer(value.value) }
                is CoreLiteral.TextValue -> { writeByte(9); text(value.value) }
                is CoreLiteral.UInt16Value -> { writeByte(11); writeChar(value.value.code) }
                is CoreLiteral.Int32Value -> { writeByte(12); writeInt(value.value) }
                is CoreLiteral.Int64Value -> { writeByte(13); writeLong(value.value) }
                is CoreLiteral.Float64Value -> { writeByte(14); writeLong(value.bits) }
            }
            is LymTerm.Proj -> {
                writeByte(10)
                reference(term.structureName)
                reference(term.structureName.child(term.fieldName))
                name(term.structureName)
                text(term.fieldName)
            }
        }
        if (purpose == Purpose.CODE_SCOPE && term is LymTerm.Literal) {
            val dependencies = when (val literal = term.value) {
                is CoreLiteral.NatValue -> environment.natPrimitives?.let { listOf(it.familyName, it.zeroName, it.successorName) }
                is CoreLiteral.IntValue -> environment.intPrimitives?.let { listOf(it.type.name) + checkNotNull(environment.natPrimitives).familyName }
                is CoreLiteral.TextValue -> environment.textPrimitives?.let { listOf(it.roles.text, it.roles.character, it.roles.list) }
                is CoreLiteral.ScalarValue -> environment.scalars.byType[literal.scalarType]?.requiredNames?.sorted()
            }
            writeNames(dependencies ?: throw Limit)
        }
        term.forEachChild { write(termHash(it, depth + 1)) }
    }.also { terms[term] = it }

    private fun levelHash(level: CoreLevel, depth: Int): ByteArray = levels[level] ?: digest {
        charge(depth)
        when (level) {
            is CoreLevel.Fixed -> { writeByte(0); writeInt(level.value) }
            is CoreLevel.Param -> { writeByte(1); writeInt(level.id) }
            is CoreLevel.Succ -> { writeByte(2); write(levelHash(level.level, depth + 1)) }
            is CoreLevel.Max -> { writeByte(3); write(levelHash(level.left, depth + 1)); write(levelHash(level.right, depth + 1)) }
            is CoreLevel.IMax -> { writeByte(4); write(levelHash(level.left, depth + 1)); write(levelHash(level.right, depth + 1)) }
        }
    }.also { levels[level] = it }

    private fun charge(depth: Int = 0) {
        if (depth > maxDepth || --budget < 0) throw Limit
    }

    private fun DataOutputStream.writeNames(dependencies: List<LName>) {
        writeInt(dependencies.size)
        for (dependency in dependencies) {
            name(dependency)
            reference(dependency)
        }
    }

    private fun DataOutputStream.name(name: LName) {
        // Private core names are distinct within this graph. Give each one an
        // ordinal at its first occurrence in the ordered term traversal.
        val privateNamespace = name.value.substringAfter(".\$private", "").substringBefore('.')
        if (purpose == Purpose.REFERENCE_IDENTITY && privateNamespace.isNotEmpty() && privateNamespace.length % 2 == 0 &&
            privateNamespace.all { it in '0'..'9' || it in 'a'..'f' }) {
            writeByte(1)
            writeInt(privateNames.getOrPut(name) { privateNames.size })
        } else {
            writeByte(0)
            text(name.value)
        }
    }

    private fun DataOutputStream.text(text: String) {
        if (text.length > maxPayload) throw Limit
        writeInt(text.length)
        for (unit in text) writeChar(unit.code)
    }

    private fun DataOutputStream.integer(value: java.math.BigInteger) {
        if (value.bitLength() / Byte.SIZE_BITS > maxPayload) throw Limit
        val bytes = value.toByteArray()
        writeInt(bytes.size)
        write(bytes)
    }

    private inline fun digest(write: DataOutputStream.() -> Unit): ByteArray {
        val algorithm = MessageDigest.getInstance("SHA-256")
        DataOutputStream(DigestOutputStream(OutputStream.nullOutputStream(), algorithm)).write()
        return algorithm.digest()
    }

    private data object Limit : RuntimeException(null, null, false, false)
}
