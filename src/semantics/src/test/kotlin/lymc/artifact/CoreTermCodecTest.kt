package lymc.artifact

import java.io.ByteArrayInputStream
import java.io.ByteArrayOutputStream
import java.io.DataInputStream
import java.io.DataOutputStream
import java.io.IOException
import java.math.BigInteger
import java.nio.ByteBuffer
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertSame
import lymc.core.CoreBindingOrigin
import lymc.core.CoreLevel
import lymc.core.CoreLiteral
import lymc.core.CorePrelude
import lymc.core.CoreSourcePosition
import lymc.core.LName
import lymc.core.LymTerm

class CoreTermCodecTest {
    @Test
    fun dependencyIndexCoversOnlyTheActualDecodedRoots() {
        val name = LymTerm.Const(LName("required"))
        val alias = LymTerm.App(name, name)
        val codec = CoreTermCodec()
        val section = DataInputStream(ByteArrayInputStream(codec.encode(listOf(alias, name))))
        val terms = codec.decode(section, indexDependencies = true)
        val (actualAlias, actualName) = terms.roots
        assertEquals(2, terms.table.size)
        assertEquals(listOf(actualName), terms.table.dependenciesFor(sequenceOf(actualName, actualAlias)))
        assertNull(terms.table.dependenciesFor(sequenceOf(actualAlias)))
        assertNull(terms.table.dependenciesFor(sequenceOf(actualAlias, name)))

        val empty = codec.decode(DataInputStream(ByteArrayInputStream(codec.encode(emptyList()))), indexDependencies = true)
        assertEquals(0, empty.table.size)
        assertEquals(emptyList(), empty.table.dependenciesFor(emptySequence()))
    }

    @Test
    fun compactTextPayloadsKeepRawUtf16IncludingEmptyAndLoneSurrogates() {
        val codec = CoreTermCodec()
        val empty = CorePrelude.textLiteral("")
        val value = CorePrelude.textLiteral("\u0000\uD83D\uDE00\uD800a\uDC00")
        val roots = listOf(empty, value, empty)
        val bytes = codec.encode(roots)
        val restored = codec.decode(bytes)
        assertEquals(roots, restored.roots)
        assertSame(restored.roots.first(), restored.roots.last())
        assertEquals(2, restored.termNodes)
        val invalid = bytes.copyOf()
        ByteBuffer.wrap(invalid).putInt(3 * Int.SIZE_BYTES + Byte.SIZE_BYTES, -1)
        assertFailsWith<IOException> { codec.decode(invalid) }
    }

    @Test
    fun compactNaturalPayloadsKeepTheirKindAndRejectNegativeMagnitudes() {
        val codec = CoreTermCodec()
        val magnitude = BigInteger.ONE.shiftLeft(1024).add(BigInteger.TEN)
        val natural = CorePrelude.natLiteral(magnitude)
        val integer = LymTerm.Literal(CoreLiteral.IntValue(magnitude))
        val restored = codec.decode(codec.encode(listOf(natural, integer, natural)))
        assertEquals(listOf(natural, integer, natural), restored.roots)
        assertSame(restored.roots.first(), restored.roots.last())
        assertEquals(2, restored.termNodes)

        val negative = codec.encode(listOf(CorePrelude.natLiteral(BigInteger.ONE)))
        val lengthAndKind = 4 * Int.SIZE_BYTES + Byte.SIZE_BYTES
        negative[lengthAndKind] = 0xff.toByte()
        assertFailsWith<IOException> { codec.decode(negative) }

        val obsolete = ByteBuffer.wrap(codec.encode(listOf(natural))).putInt(0, 0x4C594D01).array()
        assertFailsWith<IOException> { codec.decode(obsolete) }
    }
    @Test
    fun preservesSyntaxHintsAndIdentityOfRepeatedNodes() {
        val codec = CoreTermCodec()
        val parameter = CoreLevel.Param(3)
        val level = CoreLevel.IMax(CoreLevel.Fixed(0), CoreLevel.Succ(parameter))
        val sort = LymTerm.Sort(level)
        val variable = LymTerm.BVar(0, "raw\uD800")
        val domain = LymTerm.Const(LName("lym.core.List"), listOf(level))
        val integer = LymTerm.Literal(CoreLiteral.IntValue(BigInteger("-91827364554637281920")))
        val projection = LymTerm.Proj(LName("Pair"), "first", integer)
        val application = LymTerm.App(projection, projection)
        val lambda = LymTerm.Lam("x", domain, application)
        val let = LymTerm.Let("bind", domain, lambda, variable)
        val pi = LymTerm.Pi("T", sort, let)

        val roots = listOf(pi, sort, application, domain, application, variable)
        val bytes = codec.encode(roots)
        val decoded = codec.decode(bytes)
        assertEquals(roots, decoded.roots)
        assertContentEquals(bytes, codec.encode(decoded.roots))
        assertEquals("raw\uD800", assertIs<LymTerm.BVar>(decoded.roots.last()).nameHint)
        assertEquals("T", assertIs<LymTerm.Pi>(decoded.roots.first()).nameHint)
        val loadedApp = assertIs<LymTerm.App>(decoded.roots[2])
        assertSame(loadedApp, decoded.roots[4])
        assertSame(loadedApp.function, loadedApp.argument)
        assertSame(assertIs<LymTerm.Sort>(decoded.roots[1]).level, assertIs<LymTerm.Const>(decoded.roots[3]).levels.single())
        assertEquals(9, decoded.termNodes)
        assertEquals(4, decoded.levelNodes)
    }

    @Test
    fun coreNamesAndHintsUseAsciiWithoutLosingUtf16CodeUnits() {
        val codec = CoreTermCodec()
        val hint = "x\u0000\u007f"
        val nonAscii = "文\uD83D\uDE00\uD800"
        val variable = LymTerm.BVar(0, hint)
        val constant = LymTerm.Const(LName(nonAscii))
        val projection = LymTerm.Proj(LName("Pair"), nonAscii, variable)
        val roots = listOf(variable, constant, projection, LymTerm.BVar(1, nonAscii))
        val restored = codec.decode(codec.encode(roots)).roots
        assertEquals(roots, restored)
        assertEquals(hint, assertIs<LymTerm.BVar>(restored.first()).nameHint)
        assertEquals(nonAscii, assertIs<LymTerm.BVar>(restored.last()).nameHint)

        val hintLength = 4 * Int.SIZE_BYTES + Byte.SIZE_BYTES
        val bytes = codec.encode(listOf(variable))
        assertEquals(-2 - hint.length, ByteBuffer.wrap(bytes).getInt(hintLength))
        val invalid = bytes.copyOf().also { it[hintLength + Int.SIZE_BYTES] = 0x80.toByte() }
        assertFailsWith<IOException> { codec.decode(invalid) }
        val oversized = ByteBuffer.wrap(bytes.copyOf()).putInt(hintLength, Int.MIN_VALUE).array()
        assertFailsWith<IOException> { codec.decode(oversized) }
    }

    @Test
    fun rejectsThePreviousUtf16CoreNameFormat() {
        val name = "lym.example.旧\uD800"
        val hint = "x\u0000"
        val bytes = ByteArrayOutputStream()
        DataOutputStream(bytes).apply {
            writeInt(0x4C594D05)
            writeInt(0) // Universe levels
            writeInt(2) // Terms
            writeByte(0) // Bound variable
            writeInt(0)
            writeString(hint)
            writeByte(2) // Constant
            writeString(name)
            writeInt(0)
            writeInt(2) // Roots
            writeInt(0)
            writeInt(1)
        }
        val failure = assertFailsWith<IOException> { CoreTermCodec().decode(bytes.toByteArray()) }
        assertEquals("unsupported core-term format", failure.message)
    }

    @Test
    fun universeEncodingDoesNotDependOnSharingBetweenSourceAndReplayedTerms() {
        fun level() = CoreLevel.Succ(CoreLevel.Max(CoreLevel.Param(0), CoreLevel.Fixed(1)))
        val shared = level()
        fun roots(other: CoreLevel) = listOf(
            LymTerm.Sort(shared),
            LymTerm.Const(LName("poly"), listOf(other, CoreLevel.IMax(shared, other), CoreLevel.Max(other, shared))),
        )
        val codec = CoreTermCodec()
        val bytes = codec.encode(roots(shared))
        assertContentEquals(bytes, codec.encode(roots(level())))
        val restored = codec.decode(bytes)
        assertEquals(roots(shared), restored.roots)
        assertEquals(6, restored.levelNodes)
        // The input budget must still apply to distinct objects before interning.
        assertFailsWith<CoreTermNodeLimitExceeded> {
            CoreTermCodec(CoreTermLimits(nodes = 8)).encode(roots(level()))
        }
    }

    @Test
    fun sourceAndReplayEncodeTheSameSyntaxRegardlessOfObjectSharing() {
        fun accessor() = LymTerm.Const(LName("Box.value"), listOf(CoreLevel.Succ(CoreLevel.Param(0))))
        fun term(head: LymTerm = accessor()) = LymTerm.App(head, LymTerm.BVar(0, "box"))
        val codec = CoreTermCodec()
        val original = term()
        val bytes = codec.encode(listOf(original, original, original.function))
        assertContentEquals(bytes, codec.encode(listOf(term(), term(), accessor())))
        val restored = codec.decode(bytes)
        assertEquals(3, restored.termNodes)
        assertSame(restored.roots[0], restored.roots[1])
        assertSame((restored.roots[0] as LymTerm.App).function, restored.roots[2])
        assertContentEquals(bytes, codec.encode(restored.roots))
        assertFailsWith<CoreTermNodeLimitExceeded> {
            CoreTermCodec(CoreTermLimits(nodes = 6)).encode(listOf(term(), term()))
        }
        assertFailsWith<IOException> {
            CoreTermCodec(CoreTermLimits(references = 7)).encode(listOf(term(), term()))
        }
    }

    @Test
    fun interningKeepsSourceLocationsNamesAndOrderedArguments() {
        val start = CoreSourcePosition(0, 1, 1)
        val origin = CoreBindingOrigin("Body.lymx", start, CoreSourcePosition(4, 1, 5), false)
        fun binding(location: CoreBindingOrigin?, hint: String = "value") =
            LymTerm.Let("bind", LymTerm.Const(CorePrelude.NAT), LymTerm.Literal(CoreLiteral.NatValue(5)),
                LymTerm.BVar(0, hint), location)
        val locations = listOf(null, origin, origin.copy(fallback = true), origin.copy(path = "Other.lymx"),
            origin.copy(end = CoreSourcePosition(5, 1, 6)))
        val a = CoreLevel.Param(0)
        val b = CoreLevel.Param(1)
        val operators = listOf(listOf(a, b), listOf(b, a)).map { LymTerm.Const(LName("poly"), it) }
        val roots = locations.map { binding(it) } + binding(origin, "other") + operators +
            LymTerm.App(operators.first(), operators.last()) + LymTerm.App(operators.last(), operators.first())
        val codec = CoreTermCodec()
        val decoded = codec.decode(codec.encode(roots)).roots
        assertEquals(roots, decoded)
        assertEquals(locations, decoded.take(locations.size).map { (it as LymTerm.Let).bindingOrigin })
        val body = (decoded[locations.size] as LymTerm.Let).body
        assertEquals("other", assertIs<LymTerm.BVar>(body).nameHint)
    }

    @Test
    fun deepTermsAndRepeatedLevelNodesHaveBoundedWork() {
        val codec = CoreTermCodec()
        var level: CoreLevel = CoreLevel.Param(7)
        repeat(64) { level = CoreLevel.Max(level, level) }
        repeat(12_000) { level = CoreLevel.Succ(level) }
        var term: LymTerm = LymTerm.Sort(level)
        val record = LName("Record")
        repeat(12_000) { term = LymTerm.Proj(record, "value", term) }
        repeat(20_000) { term = LymTerm.App(term, term) }

        val bytes = codec.encode(listOf(term, term))
        val decoded = codec.decode(bytes)
        assertEquals(32_001, decoded.termNodes)
        assertEquals(12_065, decoded.levelNodes)
        assertEquals(64_131, decoded.references)
        assertSame(decoded.roots[0], decoded.roots[1])
        var node = decoded.roots.first()
        repeat(20_000) {
            val app = assertIs<LymTerm.App>(node)
            assertSame(app.function, app.argument)
            node = app.function
        }
        repeat(12_000) { node = assertIs<LymTerm.Proj>(node).target }
        assertEquals(7, assertIs<LymTerm.Sort>(node).maxUniverseParameterId)
    }

    @Test
    fun rejectsTruncationInvalidReferencesAndBudgetViolations() {
        val codec = CoreTermCodec()
        val node = LymTerm.BVar(0)
        val bytes = codec.encode(listOf(node, node))
        assertFailsWith<IOException> { codec.decode(bytes.copyOf(bytes.size - 1)) }
        assertFailsWith<IOException> { codec.decode(bytes + byteArrayOf(0)) }
        val invalidRoot = bytes.copyOf()
        ByteBuffer.wrap(invalidRoot).putInt(bytes.size - Int.SIZE_BYTES, 1)
        assertFailsWith<IOException> { codec.decode(invalidRoot) }

        val forward = ByteBuffer.allocate(29).putInt(ByteBuffer.wrap(bytes).int)
            .putInt(0).putInt(1).put(3).putInt(0).putInt(0).putInt(1).putInt(0).array()
        assertFailsWith<IOException> { codec.decode(forward) }

        for (limits in listOf(CoreTermLimits(nodes = 0), CoreTermLimits(references = 1), CoreTermLimits(bytes = 12))) {
            val bounded = CoreTermCodec(limits)
            assertFailsWith<IOException> { bounded.encode(listOf(node, node)) }
            assertFailsWith<IOException> { bounded.decode(bytes) }
            assertFailsWith<IOException> { bounded.decode(DataInputStream(ByteArrayInputStream(bytes)), indexDependencies = true) }
        }
    }
}
