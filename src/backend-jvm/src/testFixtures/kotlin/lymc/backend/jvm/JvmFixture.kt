package lymc.backend.jvm

import java.lang.reflect.InvocationTargetException
import java.lang.reflect.Method
import java.io.ByteArrayOutputStream
import java.io.PrintStream
import java.math.BigInteger
import java.nio.file.Path
import java.util.jar.JarFile
import java.util.zip.ZipInputStream
import lymc.backend.jvm.application.ApplicationCode
import lymc.backend.jvm.application.CompiledJvmApplication
import lymc.backend.jvm.application.GeneratedJvmApplication
import lymc.backend.jvm.application.JvmLibraryInput
import lymc.backend.jvm.application.JvmLinkInput
import lymc.backend.jvm.application.LinkedJvmLibraries
import lymc.backend.jvm.kotlin.renderKotlin
import lymc.backend.jvm.lowering.lowerJvmCommandResult
import lymc.backend.jvm.validation.applicationSignature
import lymc.backend.jvm.validation.checkJvmResultEncoding
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.launcher.isJvmLinkedResource
import lymc.translation.validation.CheckedExecutableMir

/** Execute backend test programs through their checked, typed JVM workers. */
internal class JvmFixture(private val code: ApplicationCode, private val libraries: LinkedJvmLibraries) {
    val checked get() = code.checked
    val valueAbi get() = code.valueAbi
    val source get() = code.source

    fun writeSources(output: Path) = GeneratedJvmApplication(code, libraries).writeSources(output)

    fun compile(): CompiledJvmApplication = CompiledJvmApplication(
        code.compileFixture(libraries.classesWith(code.abi) + code.referenceHeaders), libraries,
    )
}

internal fun generateJvmFixture(
    input: CheckedExecutableMir,
    libraries: List<JvmLibraryInput> = emptyList(),
    logicOrigins: Map<String, String> = emptyMap(),
    callableGroups: Map<String, List<Int>> = emptyMap(),
): JvmFixture {
    val code = GeneratedJvmApplication.prepare(input, libraries, logicOrigins, commandLine = false, callableGroups = callableGroups)
    return JvmFixture(code, code.calls.link())
}

internal fun compileJvmFixtureLinkInput(
    input: CheckedExecutableMir, logicOrigins: Map<String, String> = emptyMap(),
    callableGroups: Map<String, List<Int>> = emptyMap(),
    jvmNames: Map<String, Pair<String, String?>> = emptyMap(),
): JvmLinkInput {
    val code = GeneratedJvmApplication.prepare(input, emptyList(), logicOrigins, commandLine = false, callableGroups = callableGroups,
        jvmNames = jvmNames)
    return JvmLinkInput(code.compileFixture(code.abi + code.nominalHeaders, detached = true), code.calls.plan)
}

private fun ApplicationCode.compileFixture(classpath: Map<String, ByteArray>, detached: Boolean = false): Map<String, ByteArray> {
    val signature = checked.applicationSignature()
    val result = lowerJvmCommandResult(signature.result, signature.config)
    checkJvmResultEncoding(signature.result, signature.config, result)
    val sourceWithFormatter = renderKotlin(checked, valueAbi, sharesCapacityError = true, nominalAbi = nominalAbi,
        exportRoots = false, displayedResult = result, groupedEntries = calls.groupedEntries)
    return compile(classpath, sourceWithFormatter, detached)
}

internal fun <T> withJvmFixture(jar: Path, test: (JvmFixtureCall) -> T): T {
    val classes = buildMap {
        JarFile(jar.toFile()).use { archive ->
            for (file in archive.entries()) {
                if (file.name.endsWith(".class")) {
                    put(file.name, archive.getInputStream(file).use { it.readBytes() })
                } else if (file.name.endsWith(".jar") && isJvmLinkedResource(file.name)) {
                    ZipInputStream(archive.getInputStream(file)).use { dependency ->
                        while (true) {
                            val item = dependency.nextEntry ?: break
                            if (item.name.endsWith(".class")) putIfAbsent(item.name, dependency.readBytes())
                        }
                    }
                }
            }
        }
    }
    val loader = object : ClassLoader(JvmFixtureCall::class.java.classLoader) {
        override fun findClass(name: String): Class<*> {
            val bytes = classes[name.replace('.', '/') + ".class"] ?: throw ClassNotFoundException(name)
            return defineClass(name, bytes, 0, bytes.size)
        }
    }
    return test(JvmFixtureCall(loader.loadClass(JVM_ENTRY_CLASS)))
}

internal class JvmFixtureCall(owner: Class<*>) {
    private val worker = owner.declaredMethods.single { it.name == "lymEntry" }.also { it.isAccessible = true }
    private val formatter = owner.getDeclaredMethod("displayReturnValue", if (worker.returnType == Void.TYPE) Unit::class.java
        else worker.returnType).also { it.isAccessible = true }

    fun call(vararg arguments: Any): Any {
        require(arguments.size == worker.parameterCount)
        val values = worker.parameterTypes.mapIndexed { index, type ->
            val argument = arguments[index]
            when {
                type == BigInteger::class.java && argument is Int -> argument.toBigInteger()
                type == BigInteger::class.java && argument is Long -> argument.toBigInteger()
                type == Char::class.javaPrimitiveType && argument is Int -> argument.toChar()
                else -> argument
            }
        }
        return invoke(worker, *values.toTypedArray()) ?: Unit
    }

    fun display(vararg arguments: Any): String = invoke(formatter, call(*arguments)) as String

    private fun invoke(method: Method, vararg arguments: Any): Any? = try {
        val receiver = if (java.lang.reflect.Modifier.isStatic(method.modifiers)) null else method.declaringClass.getField("INSTANCE").get(null)
        method.invoke(receiver, *arguments)
    } catch (failure: InvocationTargetException) {
        throw failure.targetException
    }
}

internal fun Class<*>.fixtureWorker(vararg parameters: Class<*>): Method =
    getDeclaredMethod("lymEntry", *parameters).also { it.isAccessible = true }

internal fun Class<*>.runJvmMain(vararg arguments: String): String {
    val original = System.out
    val output = ByteArrayOutputStream()
    PrintStream(output, false, Charsets.UTF_8).use { capture ->
        System.setOut(capture)
        try {
            getMethod("main", Array<String>::class.java).invoke(null, arguments)
        } finally {
            System.setOut(original)
        }
    }
    return output.toString(Charsets.UTF_8).trimEnd()
}
