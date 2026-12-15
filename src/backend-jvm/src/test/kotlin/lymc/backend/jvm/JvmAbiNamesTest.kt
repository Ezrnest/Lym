package lymc.backend.jvm

import java.util.HexFormat
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue
import lymc.backend.jvm.abi.JvmValueAbi
import lymc.backend.jvm.abi.callableClassName
import lymc.backend.jvm.abi.productClassName
import lymc.backend.jvm.abi.providerNominalClassEntry
import lymc.backend.jvm.abi.sharedLibraryClass
import lymc.backend.jvm.abi.virtualSlotMethodName
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.JvmVariantConstructor
import lymc.backend.jvm.ir.JvmVariantField

class JvmAbiNamesTest {
    @Test fun nominalNamesUseTheSourcePackageAndOnlyEscapeHostConflicts() {
        assertEquals("model/Cell.class", providerNominalClassEntry("model.Cell"))
        assertEquals("other/Cell.class", providerNominalClassEntry("other.Cell"))
        assertEquals("when/容器.class", providerNominalClassEntry("when.容器"))
        val source = HexFormat.of().formatHex("/project/model/File.lym".toByteArray())
        assertEquals("model/Cell\$pFile.class", providerNominalClassEntry("model.\$private$source.Cell"))
        fun privateCell(file: String): String {
            val id = HexFormat.of().formatHex("model/$file".toByteArray())
            return providerNominalClassEntry("model.\$private$id.Cell")
        }
        val files = listOf("File.lym", "File.lymx", "File.lymx.lym", "File.LYM", "File.LYMX")
        assertEquals(files.size, files.map(::privateCell).distinct().size)
        assertTrue(files.all { sharedLibraryClass.matches(privateCell(it)) })
        assertTrue(sharedLibraryClass.matches(providerNominalClassEntry("model.容器'")))
        for (invalid in listOf("api/\$Fns.class", "api/../Cell.class", "/Cell.class", "java/lang/Object.class")) {
            assertFalse(sharedLibraryClass.matches(invalid))
        }
    }

    @Test fun structuralNamesEncodeRetainedTypesAndGenericSignatures() {
        assertEquals("lym/abi/Fn\$IZ", callableClassName("I", "Z"))
        assertEquals("lym/abi/Pair\$NN", productClassName(List(2) { "Ljava/math/BigInteger;" }))
        assertNotEquals(callableClassName("Lapi/Cell<Ljava/lang/String;>;", "Z"),
            callableClassName("Lapi/Cell<Ljava/lang/Integer;>;", "Z"))
        assertNotEquals(productClassName(listOf("Lapi/A;", "LBC;")), productClassName(listOf("Lapi/AB;", "LC;")))
        assertNotEquals(callableClassName(null, "[Z"), callableClassName("Z", "Z"))
    }

    @Test fun distinctSpecializationsKeepSeparateClassesWithoutChangingTemplateNames() {
        fun variant(type: JvmValueType, specialized: Boolean) = JvmValueType.Variant("model.Tag", listOf(
            JvmVariantConstructor("model.Tag.some", listOf(JvmVariantField.Stored(type))),
            JvmVariantConstructor("model.Tag.none", emptyList()),
        ), specialized)
        val flags = variant(JvmValueType.Scalar.BOOLEAN, true)
        val ints = variant(JvmValueType.Scalar.INT, true)
        val template = variant(JvmValueType.Erased, false)
        val abi = JvmValueAbi.forSignatures(emptyList(), storedTypes = listOf(flags, ints, template))
        assertEquals("model.Tag", abi.className(template))
        assertEquals("model.Tag\$some", abi.variantCaseName(template, 0))
        assertEquals("model.Tag\$sZX", abi.className(flags))
        assertEquals("model.Tag\$sIX", abi.className(ints))
        assertEquals(9, abi.classes.size)
        assertFailsWith<IllegalArgumentException> {
            JvmValueAbi.forSignatures(emptyList(), storedTypes = listOf(template, variant(JvmValueType.Scalar.INT, false))).classes
        }
    }

    @Test fun nestedGenericFieldsShareCarriersButReadTheirInstantiatedTypes() {
        fun wrap(name: String, type: JvmValueType, erased: Boolean) = JvmValueType.Variant(name, listOf(
            JvmVariantConstructor("$name.wrap", listOf(JvmVariantField.Stored(type, erased))),
        ))
        fun frame(type: JvmValueType, erased: Boolean = true) = wrap("model.Frame", wrap("model.Piece", type, erased), false)
        val flags = frame(JvmValueType.Scalar.BOOLEAN)
        val ints = frame(JvmValueType.Scalar.INT)
        assertNotEquals(flags.fieldTypes(0), ints.fieldTypes(0))
        assertEquals(flags.carrierLayout, ints.carrierLayout)
        assertNotEquals(flags.carrierLayout, frame(JvmValueType.Scalar.BOOLEAN, erased = false).carrierLayout)
        val abi = JvmValueAbi.forSignatures(emptyList(), storedTypes = listOf(flags, ints))
        assertEquals("model.Frame", abi.className(flags))
        assertEquals(abi.className(flags), abi.className(ints))
        assertEquals(4, abi.classes.size)

        // The enclosing variant stores a Piece directly. Only the Piece's payload is boxed.
        val points = JvmValueType.Product(listOf(JvmValueType.Scalar.INT, JvmValueType.Scalar.INT))
        val nested = JvmValueAbi.forSignatures(emptyList(), storedTypes = listOf(flags, frame(points)))
        assertEquals(nested.className(flags), nested.className(frame(points)))
        assertEquals(5, nested.classes.size)
        assertEquals(null, abi.className(points))
        assertTrue(nested.className(points) != null)
    }

    @Test fun virtualMethodsEscapeHostConflictsWithoutStealingOtherSpellings() {
        assertEquals("inspect", virtualSlotMethodName("model.Counter.inspect"))
        assertNotEquals("hashCode", virtualSlotMethodName("model.Counter.hashCode"))
        assertNotEquals(virtualSlotMethodName("model.Counter.hashCode"), virtualSlotMethodName("model.Counter.hashCode\$"))
        assertNotEquals(virtualSlotMethodName("model.Counter.step'"), virtualSlotMethodName("model.Counter.step_"))
    }
}
