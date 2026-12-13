package lymc.backend.jvm

import kotlin.test.Test
import kotlin.test.assertEquals
import lymc.backend.jvm.application.ExportMethod
import lymc.backend.jvm.application.exportNames
import lymc.backend.jvm.application.kotlinLibraryMethods
import lymc.backend.jvm.application.libraryFunctionOwner
import lymc.backend.jvm.ir.groupedMethod

class JvmExportNamesTest {
    private fun entry(symbol: String, parameters: String, hint: String = "", direct: String? = null) = buildMap {
        put("symbol", symbol)
        put("owner", libraryFunctionOwner(symbol))
        put("descriptor", "($parameters)Ljava/lang/Object;")
        put("hint", hint)
        if (direct != null) {
            put("directDescriptor", "($direct)I")
            put("directHint", hint)
        }
    }

    @Test fun reservedSuffixesAndErasedGroupsAreOrderIndependent() {
        val exports = listOf(
            entry("a.run", "I", direct = "I"),
            entry("a.run_p", "Z"),
            entry("a.get", "Z", direct = "ZI"),
            entry("a.get\$overload2", "Z"),
            entry("a.pick", "I", "Size"),
            entry("a.pick\$overload2", "I", "Int32"),
            entry("a.pick_Size", "I"),
        )
        val names = exportNames(exports)
        assertEquals(names, exportNames(exports.reversed()))
        fun name(symbol: String, direct: Boolean = false) = names.getValue(ExportMethod(symbol, direct))
        assertEquals("run\$p", name("a.run"))
        assertEquals("run", name("a.run", true))
        assertEquals("run_p", name("a.run_p"))
        assertEquals("get\$p", name("a.get"))
        assertEquals("get", name("a.get", true))
        assertEquals("get", name("a.get\$overload2"))
        assertEquals("pick_Size", name("a.pick_Size"))
        assertEquals("pick\$Int32", name("a.pick\$overload2"))
        assertEquals("pick\$Size", name("a.pick"))
        val symbols = exports.map { it.getValue("symbol") } + "a.get_d"
        val aliases = kotlinLibraryMethods(symbols)
        assertEquals(symbols.size * 2, aliases.values.flatMap { listOf(it, it.groupedMethod()) }.distinct().size)
    }

    @Test fun aliasesFollowThePublicationAndKeepTheirSourceStems() {
        val symbols = listOf("api.hello", "api.nested.长度")
        assertEquals("api.\$Fns", libraryFunctionOwner("api.Nat.next", member = true))
        assertEquals("api.\$Fns", libraryFunctionOwner("api.hello"))
        assertEquals("api.nested.\$Fns", libraryFunctionOwner("api.nested.长度"))
        assertEquals("长度", kotlinLibraryMethods(symbols).getValue("api.nested.长度").methodName)
    }

    @Test fun complexConflictsAreNumberedOnlyWithinTheirPackage() {
        val symbols = listOf("a.f\$overload2", "b.f", "a.f\$overload1")
        val names = exportNames(symbols.map { entry(it, "Ljava/lang/Object;") })
        assertEquals(listOf("f\$2", "f", "f\$1"), symbols.map { names.getValue(ExportMethod(it, false)) })
    }
}
