package lymc.backend.jvm.abi

import lymc.artifact.ArtifactIdentity
import lymc.backend.jvm.ir.guardPropertyPrefix
import org.jetbrains.org.objectweb.asm.ClassReader
import org.jetbrains.org.objectweb.asm.ClassVisitor
import org.jetbrains.org.objectweb.asm.FieldVisitor
import org.jetbrains.org.objectweb.asm.MethodVisitor
import org.jetbrains.org.objectweb.asm.Opcodes

internal enum class JvmNominalAbiSurface { STORAGE, REFERENCE }

/** A reproducible host-compiler stub and the structural ABI of a provider-owned class. */
internal class JvmNominalClassSignature(
    val layout: Int,
    val classEntry: String,
    val stub: ByteArray,
    private val parentConstructorDescriptor: String?,
    val imported: Boolean,
    val surface: JvmNominalAbiSurface = JvmNominalAbiSurface.STORAGE,
) {
    private val expected by lazy { readNominalHeader(stub, surface) }
    val abi: String by lazy { expected.identity(surface) }

    fun verifyImplementation(bytes: ByteArray): String {
        val actual = readNominalHeader(bytes, surface, parentConstructorDescriptor)
        require(actual == expected) { "provider JVM class '$classEntry' changes its checked ABI" }
        return actual.identity(surface)
    }
}

/** Compute the ABI directly from an implementation or stub without reading its method bodies. */
internal fun providerNominalAbiIdentity(
    bytes: ByteArray, surface: JvmNominalAbiSurface = JvmNominalAbiSurface.STORAGE,
): String = readNominalHeader(bytes, surface).identity(surface)

private data class ClassMember(val name: String, val descriptor: String, val signature: String?, val flags: Int)

private data class NominalHeader(
    val name: String,
    val parent: String?,
    val flags: Int,
    val generic: String?,
    val interfaces: List<String>,
    val fields: List<ClassMember>,
    val constructors: List<ClassMember>,
    val methods: List<ClassMember>,
) {
    fun identity(surface: JvmNominalAbiSurface): String = ArtifactIdentity.build(when (surface) {
        JvmNominalAbiSurface.STORAGE -> "v0.43 JVM provider nominal class ABI"
        JvmNominalAbiSurface.REFERENCE -> "v0.43 JVM provider nominal reference ABI"
    }) {
        text(name)
        optionalText(parent)
        count(flags)
        optionalText(generic)
        count(interfaces.size)
        for (implemented in interfaces) text(implemented)
        val membersByKind = when {
            surface == JvmNominalAbiSurface.REFERENCE -> if (fields.isEmpty()) emptyList() else listOf(fields)
            methods.isEmpty() -> listOf(fields, constructors)
            else -> listOf(fields, constructors, methods)
        }
        for (members in membersByKind) {
            count(members.size)
            for (member in members) {
                text(member.name)
                text(member.descriptor)
                optionalText(member.signature)
                count(member.flags)
            }
        }
    }.hex
}

private fun readNominalHeader(
    bytes: ByteArray, surface: JvmNominalAbiSurface, checkedParentConstructor: String? = null,
): NominalHeader {
    val reader = ClassReader(bytes)
    val fields = mutableListOf<ClassMember>()
    val constructors = mutableListOf<ClassMember>()
    val methods = mutableListOf<ClassMember>()
    var parentCalls = 0
    var implemented = emptyList<String>()
    var generic: String? = null
    reader.accept(object : ClassVisitor(Opcodes.ASM9) {
        override fun visit(
            version: Int, access: Int, name: String, signature: String?, superName: String?, interfaces: Array<out String>?,
        ) {
            implemented = interfaces?.toList().orEmpty()
            generic = signature
        }

        override fun visitField(
            access: Int, name: String, descriptor: String, signature: String?, value: Any?,
        ): FieldVisitor? {
            if (surface == JvmNominalAbiSurface.REFERENCE && !name.startsWith(guardPropertyPrefix)) return null
            if (access and Opcodes.ACC_PUBLIC != 0) fields.add(ClassMember(name, descriptor, signature, access and fieldFlags))
            return null
        }

        override fun visitMethod(
            access: Int, name: String, descriptor: String, signature: String?, exceptions: Array<out String>?,
        ): MethodVisitor? {
            if (surface == JvmNominalAbiSurface.REFERENCE) return null
            if (name != "<init>") {
                if (access and (Opcodes.ACC_PUBLIC or Opcodes.ACC_PROTECTED) != 0) {
                    methods.add(ClassMember(name, descriptor, signature, access and methodFlags))
                }
                return null
            }
            constructors.add(ClassMember(name, descriptor, signature, access and constructorFlags))
            if (checkedParentConstructor == null) return null
            return object : MethodVisitor(Opcodes.ASM9) {
                override fun visitMethodInsn(opcode: Int, owner: String, name: String, descriptor: String, isInterface: Boolean) {
                    if (opcode == Opcodes.INVOKESPECIAL && owner == reader.superName &&
                        name == "<init>" && descriptor == checkedParentConstructor) parentCalls++
                }
            }
        }
    }, ClassReader.SKIP_DEBUG or ClassReader.SKIP_FRAMES or if (checkedParentConstructor == null) ClassReader.SKIP_CODE else 0)
    require(checkedParentConstructor == null || parentCalls == 1) {
        "provider JVM class '${reader.className}' lacks its checked parent constructor call"
    }
    return NominalHeader(reader.className, reader.superName, reader.access and classFlags, generic, implemented,
        fields.sortedWith(memberOrder), constructors.sortedWith(memberOrder), methods.sortedWith(memberOrder))
}

private val memberOrder = compareBy(ClassMember::name, ClassMember::descriptor)
private const val visibility = Opcodes.ACC_PUBLIC or Opcodes.ACC_PRIVATE or Opcodes.ACC_PROTECTED
private const val classFlags = visibility or Opcodes.ACC_FINAL or Opcodes.ACC_ABSTRACT or Opcodes.ACC_INTERFACE
private const val fieldFlags = visibility or Opcodes.ACC_FINAL or Opcodes.ACC_STATIC or Opcodes.ACC_VOLATILE
private const val constructorFlags = visibility or Opcodes.ACC_STATIC or Opcodes.ACC_ABSTRACT or Opcodes.ACC_NATIVE
private const val methodFlags = constructorFlags or Opcodes.ACC_FINAL or Opcodes.ACC_BRIDGE or Opcodes.ACC_SYNTHETIC
