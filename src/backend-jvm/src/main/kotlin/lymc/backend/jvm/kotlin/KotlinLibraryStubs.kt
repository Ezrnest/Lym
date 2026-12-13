package lymc.backend.jvm.kotlin

import lymc.backend.jvm.abi.JvmNominalAbi
import lymc.backend.jvm.ir.JvmPhysicalMethodSignature
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.resultType

/** Kotlin sees unambiguous aliases for just the signatures needed by this client. The stubs
 * never enter the link input. Calls already use their definitive JVM names. */
internal fun renderLibraryStubs(
    nominal: JvmNominalAbi, signatures: List<JvmPhysicalMethodSignature>, names: Map<JvmStaticMethod, String>,
): Map<String, String> = signatures.distinctBy { it.method }.groupBy { it.method.className }.mapValues { (owner, methods) ->
    val values = KotlinValues(owner, nominal.valueAbi, nominal.layouts, nominalAbi = nominal)
    buildString {
        val pkg = owner.substringBeforeLast('.', "")
        if (pkg.isNotEmpty()) appendLine("package " + qualifiedName(pkg))
        val imports = length
        appendLine("object `${owner.substringAfterLast('.')}` {")
        for (signature in methods) {
            val method = signature.method
            val parameters = signature.parameters.mapIndexed { i, t -> "p$i: ${values.typeName(t.resultType())}" }
            val result = signature.result?.let(values::typeName) ?: "kotlin.Unit"
            appendLine("    @kotlin.jvm.JvmStatic @kotlin.jvm.JvmName(${names.getValue(method).kotlinLiteral()})")
            appendLine("    external fun `${method.methodName}`(${parameters.joinToString()}): $result")
        }
        appendLine("}")
        insert(imports, values.rootImports())
    }
}
