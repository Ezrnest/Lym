package lymc.backend.jvm

import java.nio.file.Path
import java.util.jar.JarFile
import lymc.artifact.ArtifactIdentity
import lymc.backend.jvm.ir.JvmEffectBlock
import lymc.backend.jvm.ir.JvmEffectTerminator
import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmFunctionSlot
import lymc.backend.jvm.ir.JvmNominalLayout
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmValue
import lymc.compiler.backend.writeJvmArchive
import lymc.launcher.JVM_TARGET_LIBRARY

internal fun JvmFunction.withReturnExpression(value: JvmValue): JvmFunction {
    val block = blocks.single()
    val changed = JvmEffectBlock(block.id, block.parameters, block.instructions, JvmEffectTerminator.Return(value))
    return JvmFunction(sourceName, method, parameters, result, listOf(changed), exceptionLayout)
}

internal fun JvmProgram.withBodies(
    bodies: List<JvmFunction>, layouts: List<JvmNominalLayout> = this.layouts,
): JvmProgram {
    val replacement = bodies.iterator()
    val changed = slots.mapValues { (_, slot) ->
        if (slot is JvmFunctionSlot.Local) JvmFunctionSlot.Local(replacement.next()) else slot
    }
    require(!replacement.hasNext())
    return JvmProgram(roots, changed, layouts)
}

internal fun overwriteSharedClass(input: Path, name: String, output: Path): String = rewriteJar(input, output) { files ->
    files[name] = files.getValue(name) + byteArrayOf(0)
    val classes = files.filterKeys { it.endsWith(".class") }.toSortedMap()
    val digest = ArtifactIdentity.build("v0.43 JVM library classes") {
        count(classes.size)
        for ((path, bytes) in classes) {
            text(path)
            hash(ArtifactIdentity.content(bytes))
        }
    }
    val receipt = files.getValue(JVM_TARGET_LIBRARY).decodeToString()
    files[JVM_TARGET_LIBRARY] = receipt.replace(Regex("(?m)^classes=.*$"), "classes=${digest.hex}").encodeToByteArray()
}

internal fun rewriteJar(input: Path, output: Path, change: (MutableMap<String, ByteArray>) -> Unit): String {
    val files = JarFile(input.toFile()).use { jar ->
        jar.entries().asSequence().associateTo(linkedMapOf()) { entry ->
            entry.name to jar.getInputStream(entry).use { it.readBytes() }
        }
    }
    change(files)
    writeJvmArchive(output, files)
    return ArtifactIdentity.file(output).hex
}
