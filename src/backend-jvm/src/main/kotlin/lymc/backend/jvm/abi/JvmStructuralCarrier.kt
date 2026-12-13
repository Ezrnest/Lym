package lymc.backend.jvm.abi

import lymc.artifact.ArtifactIdentity
import org.jetbrains.org.objectweb.asm.Attribute
import org.jetbrains.org.objectweb.asm.ByteVector
import org.jetbrains.org.objectweb.asm.ClassWriter
import org.jetbrains.org.objectweb.asm.Opcodes
import org.jetbrains.org.objectweb.asm.Type

internal fun productCarrier(internalName: String, fieldDescriptors: List<String>): Map<String, ByteArray> =
    mapOf("$internalName.class" to recordCarrier(internalName, fieldDescriptors))

// Keep the full logical identity with the layout to check matching definitions at link time.
private class VariantIdentity(identity: ArtifactIdentity) : Attribute("LymVariantIdentity") {
    private val digest = identity.bytes()
    override fun write(writer: ClassWriter, code: ByteArray?, length: Int, maxStack: Int, maxLocals: Int): ByteVector =
        ByteVector(digest.size).putByteArray(digest, 0, digest.size)
}

internal fun variantCarrier(
    internalName: String, identity: ArtifactIdentity, cases: List<String>, caseFieldDescriptors: List<List<String>>,
): Map<String, ByteArray> = buildMap {
    require(cases.size == caseFieldDescriptors.size && cases.toSet().size == cases.size && internalName !in cases) {
        "conflicting JVM constructor names for '$internalName'"
    }
    val carrier = ClassWriter(0).apply {
        visit(Opcodes.V17, Opcodes.ACC_PUBLIC or Opcodes.ACC_INTERFACE or Opcodes.ACC_ABSTRACT,
            internalName, null, "java/lang/Object", null)
        visitAttribute(VariantIdentity(identity))
        cases.forEach(::visitPermittedSubclass)
        visitEnd()
    }
    put("$internalName.class", carrier.toByteArray())
    for ((tag, fields) in caseFieldDescriptors.withIndex()) {
        val name = cases[tag]
        put("$name.class", recordCarrier(name, fields, internalName, singleton = fields.isEmpty()))
    }
}

private fun recordCarrier(
    internalName: String, fields: List<String>, variant: String? = null, singleton: Boolean = false,
): ByteArray = ClassWriter(0).apply {
    visit(Opcodes.V17, Opcodes.ACC_PUBLIC or Opcodes.ACC_FINAL or Opcodes.ACC_SUPER,
        internalName, null, "java/lang/Object", variant?.let { arrayOf(it) })
    val arguments = fields.map(Type::getType)
    val locals = 1 + arguments.sumOf(Type::getSize)
    require(locals <= 255) { "JVM structural carrier '$internalName' exceeds the constructor parameter limit" }
    for ((index, field) in fields.withIndex()) {
        visitField(Opcodes.ACC_PUBLIC or Opcodes.ACC_FINAL, "f$index", field, null, null).visitEnd()
    }
    val constructor = Type.getMethodDescriptor(Type.VOID_TYPE, *arguments.toTypedArray())
    visitMethod(if (singleton) Opcodes.ACC_PRIVATE else Opcodes.ACC_PUBLIC, "<init>", constructor, null, null).apply {
        visitCode()
        visitVarInsn(Opcodes.ALOAD, 0)
        visitMethodInsn(Opcodes.INVOKESPECIAL, "java/lang/Object", "<init>", "()V", false)
        var local = 1
        for ((index, argument) in arguments.withIndex()) {
            visitVarInsn(Opcodes.ALOAD, 0)
            visitVarInsn(argument.getOpcode(Opcodes.ILOAD), local)
            visitFieldInsn(Opcodes.PUTFIELD, internalName, "f$index", fields[index])
            local += argument.size
        }
        visitInsn(Opcodes.RETURN)
        visitMaxs(1 + (arguments.maxOfOrNull(Type::getSize) ?: 0), locals)
        visitEnd()
    }
    if (singleton) {
        val descriptor = "L$internalName;"
        visitField(Opcodes.ACC_PUBLIC or Opcodes.ACC_STATIC or Opcodes.ACC_FINAL, "INSTANCE", descriptor, null, null).visitEnd()
        visitMethod(Opcodes.ACC_STATIC, "<clinit>", "()V", null, null).apply {
            visitCode()
            visitTypeInsn(Opcodes.NEW, internalName)
            visitInsn(Opcodes.DUP)
            visitMethodInsn(Opcodes.INVOKESPECIAL, internalName, "<init>", "()V", false)
            visitFieldInsn(Opcodes.PUTSTATIC, internalName, "INSTANCE", descriptor)
            visitInsn(Opcodes.RETURN)
            visitMaxs(2, 0)
            visitEnd()
        }
    }
    visitEnd()
}.toByteArray()
