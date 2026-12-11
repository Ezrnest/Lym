package lymc.artifact

import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.Attributes
import java.util.jar.JarFile

/** Describe the actual launcher inputs in order, within one installed library directory. */
fun installedClasspathJars(compilerJar: Path, libraryDirectory: Path, classpath: List<Path>): List<Path>? {
    val jars = classpath.map { it.toRealPath() }
    if (compilerJar.toRealPath() !in jars || jars.any { jar ->
            jar.parent != libraryDirectory || !jar.fileName.toString().endsWith(".jar") || !Files.isRegularFile(jar)
        }) return null
    // A manifest classpath would add executable inputs outside the launcher's list.
    if (jars.any { jar -> JarFile(jar.toFile(), false).use {
            !it.manifest?.mainAttributes?.getValue(Attributes.Name.CLASS_PATH).isNullOrBlank()
        } }) return null
    return jars
}

fun ArtifactIdentityFields.jvmRuntime() {
    text(Runtime.version().toString())
    optionalText(System.getProperty("java.vendor"))
}
