package lymc

import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertTrue

class ArchitectureDependencyTest {
    @Test fun modulesAndTheirPackagesUseOnlyTheirProductionBoundaries() {
        val modules = mapOf(
            "kernel" to setOf("lymc.core", "lymc.intrinsic"),
            "semantics" to setOf("lymc.sir", "lymc.installation", "lymc.signature", "lymc.artifact"),
            "frontend" to setOf("lymc.frontend", "lymc.elab"),
            "compiler" to setOf("lymc.mir", "lymc.erasure", "lymc.translation", "lymc.translation.validation"),
            "backend-jvm" to setOf(
                "lymc.compiler", "lymc.backend.jvm.ir", "lymc.backend.jvm.abi", "lymc.backend.jvm.lowering",
                "lymc.backend.jvm.validation", "lymc.backend.jvm.kotlin", "lymc.backend.jvm.application",
            ),
            "runtime-jvm" to setOf("lymc.launcher", "lymc.runtime"),
            "toolchain" to setOf("lymc.toolchain", "lymc.cli"),
        )
        val dependencies = mapOf(
            "lymc.core" to setOf("lymc.core", "lymc.intrinsic"),
            "lymc.intrinsic" to setOf("lymc.intrinsic"),
            "lymc.artifact" to setOf("lymc.artifact", "lymc.core"),
            "lymc.frontend" to setOf("lymc.frontend"),
            // Callable signatures describe the authored positions of a checked Core telescope.
            "lymc.signature" to setOf("lymc.signature", "lymc.core"),
            "lymc.sir" to setOf("lymc.sir", "lymc.core", "lymc.signature"),
            "lymc.elab" to setOf("lymc.elab", "lymc.frontend", "lymc.core", "lymc.sir", "lymc.signature", "lymc.intrinsic"),
            "lymc.installation" to setOf("lymc.installation", "lymc.core", "lymc.sir", "lymc.signature", "lymc.intrinsic"),
            "lymc.cli" to setOf("lymc.cli", "lymc.toolchain", "lymc.frontend", "lymc.elab", "lymc.core"),
            "lymc.cli.jvm" to setOf(
                "lymc.cli.jvm", "lymc.cli", "lymc.toolchain", "lymc.compiler", "lymc.core", "lymc.elab",
                "lymc.installation", "lymc.frontend", "lymc.erasure", "lymc.translation.validation", "lymc.backend.jvm.application",
            ),
            "lymc.toolchain" to setOf("lymc.toolchain", "lymc.elab", "lymc.installation", "lymc.frontend", "lymc.core", "lymc.sir", "lymc.signature", "lymc.artifact", "lymc.intrinsic"),
            "lymc.mir" to setOf("lymc.mir", "lymc.intrinsic"),
            "lymc.erasure" to setOf("lymc.erasure", "lymc.installation", "lymc.mir", "lymc.sir", "lymc.translation"),
            "lymc.translation" to setOf("lymc.translation", "lymc.installation", "lymc.mir"),
            "lymc.translation.validation" to setOf("lymc.translation.validation", "lymc.translation", "lymc.installation", "lymc.mir", "lymc.sir"),
            "lymc.compiler" to setOf("lymc.compiler", "lymc.launcher", "org.jetbrains.kotlin"),
            "lymc.backend.jvm.ir" to setOf("lymc.backend.jvm.ir", "lymc.mir", "lymc.intrinsic"),
            "lymc.backend.jvm.abi" to setOf("lymc.backend.jvm.abi", "lymc.backend.jvm.ir", "lymc.artifact"),
            "lymc.backend.jvm.lowering" to setOf("lymc.backend.jvm.lowering", "lymc.backend.jvm.ir", "lymc.mir", "lymc.translation.validation", "lymc.intrinsic"),
            "lymc.backend.jvm.validation" to setOf("lymc.backend.jvm.validation", "lymc.backend.jvm.ir", "lymc.core", "lymc.mir", "lymc.translation.validation", "lymc.intrinsic"),
            "lymc.backend.jvm.kotlin" to setOf(
                "lymc.backend.jvm.kotlin", "lymc.backend.jvm.abi", "lymc.backend.jvm.ir", "lymc.backend.jvm.validation",
                "lymc.compiler", "lymc.launcher", "lymc.intrinsic",
            ),
            "lymc.backend.jvm.application" to setOf(
                "lymc.backend.jvm.application", "lymc.backend.jvm.abi", "lymc.backend.jvm.ir", "lymc.backend.jvm.lowering",
                "lymc.backend.jvm.validation", "lymc.backend.jvm.kotlin", "lymc.compiler", "lymc.core",
                "lymc.launcher", "lymc.mir", "lymc.translation.validation", "lymc.artifact",
            ),
            "lymc.launcher" to setOf("lymc.launcher", "lymc.runtime"),
            "lymc.runtime" to setOf("lymc.runtime"),
        )
        val violations = mutableListOf<String>()
        val reference = Regex("""\blymc\.(?:backend\.jvm\.\w+|cli\.jvm\b|translation\.validation\b|\w+)|\borg\.jetbrains\.kotlin\b""")
        val sources = modules.map { (module, packages) -> Path.of("src", module, "src/main/kotlin") to packages } +
            (Path.of("src/toolchain/src/jvm/kotlin") to setOf("lymc.cli.jvm"))
        for ((root, packages) in sources) {
            Files.walk(root).use { paths ->
                paths.filter { it.toString().endsWith(".kt") }.forEach { path ->
                    val code = stripCommentsAndLiterals(Files.readString(path))
                    val declared = Regex("""(?m)^package ([\w.]+)""").find(code)?.groupValues?.get(1)
                    val expected = root.relativize(path.parent).joinToString(".")
                    if (declared != expected) violations += "$path: expected package '$expected'"
                    val layer = reference.find(expected)?.value ?: expected
                    if (layer !in packages) violations += "$path: $root does not own $layer"
                    val allowed = dependencies[layer].orEmpty()
                    for (dependency in reference.findAll(code).map { it.value }.toSet() - allowed) {
                        violations += "$path: $layer must not depend on $dependency"
                    }
                }
            }
        }
        assertTrue(violations.isEmpty(), violations.joinToString("\n"))
    }

    private fun stripCommentsAndLiterals(text: String): String =
        Regex("""/\*.*?\*/|//[^\r\n]*|"{3}.*?"{3}|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'""", RegexOption.DOT_MATCHES_ALL)
            .replace(text) { match -> match.value.map { if (it == '\n' || it == '\r') it else ' ' }.joinToString("") }
}
