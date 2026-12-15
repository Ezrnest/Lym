package lymc.artifact

import java.io.ByteArrayInputStream
import java.io.ByteArrayOutputStream
import java.io.DataInputStream
import java.io.DataOutputStream
import java.io.IOException
import java.math.BigInteger
import java.util.IdentityHashMap
import lymc.core.CoreBindingOrigin
import lymc.core.CoreSourcePosition
import lymc.core.CoreLevel
import lymc.core.CoreLiteral
import lymc.core.IndexedCoreTerms
import lymc.core.LName
import lymc.core.LymTerm

data class CoreTermLimits(
    val nodes: Int = 1_000_000,
    val references: Int = 4_000_000,
    val bytes: Int = 64 * 1024 * 1024,
) {
    init { require(nodes >= 0 && references >= 0 && bytes >= 0) }
}

class CoreTermNodeLimitExceeded : IOException("core-term node limit exceeded")

data class DecodedCoreTerms(
    val table: IndexedCoreTerms,
    val termNodes: Int,
    val levelNodes: Int,
    val references: Int,
) {
    val roots: List<LymTerm> get() = table.roots
}

/** The core-term section of a module artifact. Installation is a separate operation. */
class CoreTermCodec(private val limits: CoreTermLimits = CoreTermLimits()) {
    fun encode(roots: List<LymTerm>): ByteArray {
        val refs = ReferenceBudget(limits.references)
        val terms = NodeOrder(roots.asSequence(), limits.nodes, refs, LymTerm::forEachChild)
        val levels = NodeOrder(terms.nodes.asSequence().flatMap { term -> when (term) {
            is LymTerm.Sort -> sequenceOf(term.level)
            is LymTerm.Const -> term.levels.asSequence()
            else -> emptySequence()
        } }, limits.nodes - terms.nodes.size, refs, CoreLevel::forEachChild)
        levels.intern(CoreLevel::levelKey)
        val levelId = levels::id
        terms.intern { term, id -> term.termKey(id, levelId) }
        val bytes = BoundedBytes(limits.bytes)
        val output = DataOutputStream(bytes)
        fun termRef(term: LymTerm) = output.writeInt(terms.id(term))
        fun levelRef(level: CoreLevel) = output.writeInt(levels.id(level))
        output.writeInt(FORMAT)
        output.writeInt(levels.nodes.size)
        for (level in levels.nodes) when (level) {
            is CoreLevel.Fixed -> { output.writeByte(LevelTag.FIXED.ordinal); output.writeInt(level.value) }
            is CoreLevel.Param -> { output.writeByte(LevelTag.PARAM.ordinal); output.writeInt(level.id) }
            is CoreLevel.Succ -> { output.writeByte(LevelTag.SUCC.ordinal); levelRef(level.level) }
            is CoreLevel.Max -> { output.writeByte(LevelTag.MAX.ordinal); levelRef(level.left); levelRef(level.right) }
            is CoreLevel.IMax -> { output.writeByte(LevelTag.IMAX.ordinal); levelRef(level.left); levelRef(level.right) }
        }
        output.writeInt(terms.nodes.size)
        for (term in terms.nodes) when (term) {
            is LymTerm.BVar -> {
                output.writeByte(TermTag.VAR.ordinal); output.writeInt(term.index); output.writeNameOrHint(term.nameHint)
            }
            is LymTerm.Sort -> { output.writeByte(TermTag.SORT.ordinal); levelRef(term.level) }
            is LymTerm.Const -> {
                output.writeByte(TermTag.CONST.ordinal); output.writeNameOrHint(term.name.value)
                output.writeInt(term.levels.size)
                term.levels.forEach(::levelRef)
            }
            is LymTerm.App -> { output.writeByte(TermTag.APP.ordinal); termRef(term.function); termRef(term.argument) }
            is LymTerm.Pi -> {
                output.writeByte(TermTag.PI.ordinal); output.writeNameOrHint(term.nameHint)
                termRef(term.domain); termRef(term.codomain)
            }
            is LymTerm.Lam -> {
                output.writeByte(TermTag.LAMBDA.ordinal); output.writeNameOrHint(term.nameHint)
                termRef(term.domain); termRef(term.body)
            }
            is LymTerm.Let -> {
                val origin = term.bindingOrigin
                output.writeByte((if (origin == null) TermTag.LET else TermTag.LOCATED_LET).ordinal)
                output.writeNameOrHint(term.nameHint)
                termRef(term.type); termRef(term.value); termRef(term.body)
                if (origin != null) output.writeBindingOrigin(origin)
            }
            is LymTerm.Literal -> {
                when (val literal = term.value) {
                    is CoreLiteral.IntValue -> output.writeInteger(TermTag.INTEGER, literal.value)
                    is CoreLiteral.NatValue -> output.writeInteger(TermTag.NATURAL, literal.value)
                    is CoreLiteral.UInt16Value -> {
                        output.writeByte(TermTag.UINT16.ordinal); output.writeChar(literal.value.code)
                    }
                    is CoreLiteral.Int32Value -> {
                        output.writeByte(TermTag.INT32.ordinal); output.writeInt(literal.value)
                    }
                    is CoreLiteral.Int64Value -> {
                        output.writeByte(TermTag.INT64.ordinal); output.writeLong(literal.value)
                    }
                    is CoreLiteral.Float64Value -> {
                        output.writeByte(TermTag.FLOAT64.ordinal); output.writeLong(literal.bits)
                    }
                    is CoreLiteral.TextValue -> {
                        output.writeByte(TermTag.TEXT.ordinal)
                        output.writeString(literal.value)
                    }
                }
            }
            is LymTerm.Proj -> {
                output.writeByte(TermTag.PROJECTION.ordinal)
                output.writeNameOrHint(term.structureName.value); output.writeNameOrHint(term.fieldName); termRef(term.target)
            }
        }
        output.writeInt(roots.size)
        roots.forEach(::termRef)
        return bytes.toByteArray()
    }

    fun decode(bytes: ByteArray): DecodedCoreTerms = decode(DataInputStream(ByteArrayInputStream(bytes)))

    /** The input is a bounded section of an in-memory artifact. */
    fun decode(input: DataInputStream, indexDependencies: Boolean = false): DecodedCoreTerms {
        format(input.available() <= limits.bytes, "core-term section exceeds the byte limit")
        val refs = ReferenceBudget(limits.references)
        fun <T> reference(nodes: List<T>): T {
            refs.use()
            return nodes.getOrNull(input.readInt()) ?: throw IOException("invalid core-term reference")
        }
        format(input.readInt() == FORMAT, "unsupported core-term format")
        val levelCount = input.readCount(minOf(limits.nodes, input.available()))
        val levels = ArrayList<CoreLevel>(levelCount)
        repeat(levelCount) {
            val level = when (input.readTag(LevelTag.entries)) {
                LevelTag.FIXED -> CoreLevel.Fixed(input.readCount(Int.MAX_VALUE))
                LevelTag.PARAM -> CoreLevel.Param(input.readCount(Int.MAX_VALUE))
                LevelTag.SUCC -> CoreLevel.Succ(reference(levels))
                LevelTag.MAX -> CoreLevel.Max(reference(levels), reference(levels))
                LevelTag.IMAX -> CoreLevel.IMax(reference(levels), reference(levels))
            }
            levels.add(level)
        }
        val termCount = input.readCount(minOf(limits.nodes - levelCount, input.available()))
        val terms = IndexedCoreTerms.Builder(termCount, indexDependencies)
        fun termRef(): Int {
            refs.use()
            return input.readCount(terms.size - 1)
        }
        fun levelRef() = reference(levels)
        fun requiredName() = input.readNameOrHint()?.takeIf { it.isNotBlank() } ?: throw IOException("missing core-term name")
        repeat(termCount) {
            val tag = input.readTag(TermTag.entries)
            when (tag) {
                TermTag.VAR -> terms.variable(input.readCount(Int.MAX_VALUE), input.readNameOrHint())
                TermTag.SORT -> terms.sort(levelRef())
                TermTag.CONST -> {
                    val name = LName(requiredName())
                    val count = input.readCount(minOf(refs.remaining, input.available() / Int.SIZE_BYTES))
                    terms.constant(name, List(count) { levelRef() })
                }
                TermTag.APP -> terms.application(termRef(), termRef())
                TermTag.PI -> terms.pi(input.readNameOrHint(), termRef(), termRef())
                TermTag.LAMBDA -> terms.lambda(input.readNameOrHint(), termRef(), termRef())
                TermTag.LET -> terms.let(input.readNameOrHint(), termRef(), termRef(), termRef())
                TermTag.LOCATED_LET -> terms.let(input.readNameOrHint(), termRef(), termRef(), termRef(), input.readBindingOrigin())
                TermTag.INTEGER, TermTag.NATURAL -> {
                    val count = input.readCount(input.available())
                    format(count > 0, "empty core integer")
                    val value = BigInteger(ByteArray(count).also(input::readFully))
                    val literal = if (tag == TermTag.NATURAL) {
                        format(value.signum() >= 0, "negative core natural")
                        CoreLiteral.NatValue(value)
                    } else CoreLiteral.IntValue(value)
                    terms.literal(literal)
                }
                TermTag.UINT16 -> terms.literal(CoreLiteral.UInt16Value(input.readChar()))
                TermTag.INT32 -> terms.literal(CoreLiteral.Int32Value(input.readInt()))
                TermTag.INT64 -> terms.literal(CoreLiteral.Int64Value(input.readLong()))
                TermTag.FLOAT64 -> {
                    val bits = input.readLong()
                    format(Double.fromBits(bits).toBits() == bits, "noncanonical binary64 literal")
                    terms.literal(CoreLiteral.Float64Value(bits))
                }
                TermTag.TEXT -> terms.literal(CoreLiteral.TextValue(input.readString() ?: throw IOException("missing core text")))
                TermTag.PROJECTION -> terms.projection(LName(requiredName()), requiredName(), termRef())
            }
        }
        val rootCount = input.readCount(minOf(refs.remaining, input.available() / Int.SIZE_BYTES))
        repeat(rootCount) { terms.root(termRef()) }
        format(input.available() == 0, "trailing core-term bytes")
        return DecodedCoreTerms(terms.finish(), termCount, levelCount, limits.references - refs.remaining)
    }

    private companion object {
        const val FORMAT = 0x4C594D06
    }
}

private enum class LevelTag { FIXED, PARAM, SUCC, MAX, IMAX }
private enum class TermTag { VAR, SORT, CONST, APP, PI, LAMBDA, LET, INTEGER, PROJECTION, NATURAL, TEXT, UINT16, INT32, INT64, FLOAT64, LOCATED_LET }

// Keep -1 for a missing hint and nonnegative lengths for raw UTF-16 code units.
private fun DataOutputStream.writeNameOrHint(value: String?) {
    if (value == null || value.any { it.code > 0x7f }) {
        writeString(value)
    } else {
        format(value.length < Int.MAX_VALUE, "core-term name is too long")
        writeInt(-2 - value.length)
        writeBytes(value)
    }
}

private fun DataInputStream.readNameOrHint(): String? {
    val length = readInt()
    if (length >= -1) return readUtf16String(length)
    val size = -2 - length
    format(size <= available(), "invalid core-term name length")
    val bytes = ByteArray(size).also(::readFully)
    format(bytes.all { it >= 0 }, "invalid ASCII core-term name")
    return bytes.toString(Charsets.US_ASCII)
}

private fun DataOutputStream.writeBindingOrigin(origin: CoreBindingOrigin) {
    writeString(origin.path)
    for (position in listOf(origin.start, origin.end)) {
        writeInt(position.offset)
        writeInt(position.line)
        writeInt(position.column)
    }
    writeBoolean(origin.fallback)
}

private fun DataInputStream.readBindingOrigin(): CoreBindingOrigin {
    fun position() = CoreSourcePosition(readCount(Int.MAX_VALUE), readInt(), readInt()).also {
        format(it.line >= 1 && it.column >= 1, "invalid core source position")
    }
    val path = readString()
    val start = position()
    val end = position()
    format(end.offset >= start.offset && (end.line > start.line || end.line == start.line && end.column >= start.column),
        "invalid core source range")
    val fallback = readUnsignedByte()
    format(fallback in 0..1, "invalid core source origin flag")
    return CoreBindingOrigin(path, start, end, fallback != 0)
}

private fun DataOutputStream.writeInteger(tag: TermTag, value: BigInteger) {
    val bytes = value.toByteArray()
    writeByte(tag.ordinal)
    writeInt(bytes.size)
    write(bytes)
}

fun CoreLevel.forEachChild(consume: (CoreLevel) -> Unit) {
    when (this) {
        is CoreLevel.Fixed, is CoreLevel.Param -> Unit
        is CoreLevel.Succ -> consume(level)
        is CoreLevel.Max -> { consume(left); consume(right) }
        is CoreLevel.IMax -> { consume(left); consume(right) }
    }
}

// Source checking and replay may share different instances of the same universe syntax.
// Use already numbered children so deep levels and shared maxima never need recursive hashing.
private data class LevelKey(val tag: LevelTag, val first: Int, val second: Int = -1)

private fun CoreLevel.levelKey(id: (CoreLevel) -> Int): LevelKey = when (this) {
    is CoreLevel.Fixed -> LevelKey(LevelTag.FIXED, value)
    is CoreLevel.Param -> LevelKey(LevelTag.PARAM, this.id)
    is CoreLevel.Succ -> LevelKey(LevelTag.SUCC, id(level))
    is CoreLevel.Max -> LevelKey(LevelTag.MAX, id(left), id(right))
    is CoreLevel.IMax -> LevelKey(LevelTag.IMAX, id(left), id(right))
}

// Equality of kernel terms deliberately ignores diagnostics. Preserve every field
// of the wire syntax, including binder hints and the origin of evaluated bindings.
private data class TermKey(
    val tag: TermTag, val first: Int, val second: Int = -1, val third: Int = -1,
    val name: String? = null, val origin: CoreBindingOrigin? = null,
)
private data class ConstKey(val name: LName, val levels: List<Int>)
private data class ProjectionKey(val structure: LName, val field: String, val target: Int)

private fun LymTerm.termKey(id: (LymTerm) -> Int, levelId: (CoreLevel) -> Int): Any = when (this) {
    is LymTerm.BVar -> TermKey(TermTag.VAR, index, name = nameHint)
    is LymTerm.Sort -> TermKey(TermTag.SORT, levelId(level))
    is LymTerm.Const -> ConstKey(name, levels.map(levelId))
    is LymTerm.App -> TermKey(TermTag.APP, id(function), id(argument))
    is LymTerm.Pi -> TermKey(TermTag.PI, id(domain), id(codomain), name = nameHint)
    is LymTerm.Lam -> TermKey(TermTag.LAMBDA, id(domain), id(body), name = nameHint)
    is LymTerm.Let -> TermKey(TermTag.LET, id(type), id(value), id(body), nameHint, bindingOrigin)
    is LymTerm.Literal -> value
    is LymTerm.Proj -> ProjectionKey(structureName, fieldName, id(target))
}

private class NodeOrder<N : Any>(
    roots: Sequence<N>, limit: Int, refs: ReferenceBudget, children: (N, (N) -> Unit) -> Unit,
) {
    private val ids = IdentityHashMap<N, Int>()
    val nodes = ArrayList<N>()

    init {
        data class Visit<N>(val node: N, val close: Boolean)
        val work = ArrayDeque<Visit<N>>()
        for (root in roots) {
            refs.use()
            work.addLast(Visit(root, false))
            while (work.isNotEmpty()) {
                val (node, close) = work.removeLast()
                val known = ids[node]
                if (close) {
                    ids[node] = nodes.size
                    nodes.add(node)
                } else if (known == null) {
                    if (ids.size >= limit) throw CoreTermNodeLimitExceeded()
                    ids[node] = -1
                    work.addLast(Visit(node, true))
                    children(node) { refs.use(); work.addLast(Visit(it, false)) }
                } else {
                    format(known >= 0, "cycle in core-term section")
                }
            }
        }
    }

    // Both input graphs have already been bounded by identity. Postorder lets us
    // renumber in place: every child already has its final ID when its parent is read.
    fun intern(key: (N, (N) -> Int) -> Any) {
        val interned = HashMap<Any, Int>()
        val childId = ::id
        var size = 0
        for (node in nodes) {
            val index = interned.getOrPut(key(node, childId)) { size }
            ids[node] = index
            if (index == size) nodes[size++] = node
        }
        nodes.subList(size, nodes.size).clear()
    }

    fun id(node: N): Int = ids.getValue(node)
}

private class ReferenceBudget(limit: Int) {
    var remaining: Int = limit
        private set

    fun use() {
        format(remaining > 0, "core-term reference limit exceeded")
        remaining--
    }
}

class BoundedBytes(private val limit: Int, initialCapacity: Int = 32) : ByteArrayOutputStream(initialCapacity) {
    override fun write(value: Int) {
        format(count < limit, "core-term byte limit exceeded")
        super.write(value)
    }

    override fun write(bytes: ByteArray, offset: Int, length: Int) {
        format(length <= limit - count, "core-term byte limit exceeded")
        super.write(bytes, offset, length)
    }
}

fun DataOutputStream.writeString(value: String?) {
    writeInt(value?.length ?: -1)
    value?.forEach { writeChar(it.code) }
}

fun DataInputStream.readString(): String? = readUtf16String(readInt())

fun DataInputStream.readUtf16String(size: Int): String? {
    if (size == -1) return null
    format(size in 0..(available() / Char.SIZE_BYTES), "invalid core-term string length")
    return String(CharArray(size) { readChar() })
}

fun DataInputStream.readRequiredString(): String = readString()?.takeIf { it.isNotBlank() }
    ?: throw IOException("missing core-term name")

fun DataInputStream.readCount(maximum: Int): Int = readInt().also {
    format(it in 0..maximum, "invalid core-term count")
}

fun <Tag> DataInputStream.readTag(tags: List<Tag>): Tag =
    tags.getOrNull(readUnsignedByte()) ?: throw IOException("unknown core-term tag")

fun format(valid: Boolean, reason: String) {
    if (!valid) throw IOException(reason)
}
