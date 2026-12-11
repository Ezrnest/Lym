package lymc.backend.jvm.validation

import lymc.backend.jvm.ir.JvmFunctionSlot
import lymc.backend.jvm.ir.JvmLinkage
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.mir.MirCallConvention
import lymc.translation.validation.CheckedExecutableMir
import lymc.translation.validation.CheckedPureBodies

sealed interface CheckedJvmExecutable {
    val input: CheckedExecutableMir
    val target: JvmProgram
}

internal fun CheckedJvmExecutable.isOrdinaryWorker(index: Int): Boolean =
    input.program.functions[index].convention == MirCallConvention.ORDINARY

/** Compare the candidate table with the linkage rederived from the checked MIR and approved imports. */
internal fun checkJvmLinkage(target: JvmProgram, expected: JvmLinkage, pureBodies: CheckedPureBodies?) {
    require(target.roots == expected.roots) { "JVM lowering changes the checked function roots" }
    require(target.slots.keys == expected.reachable.toSet()) { "JVM lowering changes the executable function slots" }
    require(target.slots.filterValues { it !is JvmFunctionSlot.Local } == expected.imports) {
        "JVM lowering changes the external calls"
    }
    val methodOwners = mutableMapOf<JvmStaticMethod, Int>()
    for (index in expected.reachable) {
        val previous = methodOwners.putIfAbsent(expected.method(index), index) ?: continue
        val imported = expected.imports[index]
        require(imported is JvmFunctionSlot.PureImport && imported == expected.imports[previous] &&
            pureBodies?.sameClosedDeclaration(previous, index) == true) {
            "JVM method binding is shared by distinct workers"
        }
    }
}
