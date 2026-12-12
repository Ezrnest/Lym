package lymc.indexer

import java.nio.file.Files
import java.nio.file.Path
import lymc.frontend.CallableSignatureScope
import lymc.frontend.Lexer
import lymc.frontend.Parser
import lymc.frontend.SourceFile
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.Visibility
import lymc.frontend.ordinaryCallableSpelling

/** Use the actual parser and signature encoder. This task needs no installed Prelude or kernel. */
fun main(args: Array<String>) {
    val (root, manifest, output) = args.map(Path::of)
    val entries = sortedMapOf<String, MutableList<String>>()
    val paths = Files.readAllLines(manifest).filter(String::isNotBlank)
    require(paths.isNotEmpty() && paths.distinct().size == paths.size) { "empty or duplicate Prelude paths" }
    val base = root.toRealPath()
    val programs = paths.map { path ->
        require(path.startsWith("lym/") && (path.endsWith(".lym") || path.endsWith(".lymx")) &&
            path.split('/').none { it.isBlank() || it == "." || it == ".." }) { "invalid Prelude source '$path'" }
        val source = base.resolve(path).toRealPath()
        require(source.startsWith(base)) { "Prelude source escapes its root: '$path'" }
        val file = SourceFile(path, Files.readString(source))
        val (program, diagnostics) = Parser(Lexer(file).lex()).parseProgram()
        require(diagnostics.isEmpty()) { diagnostics.joinToString("\n") }
        require(!program.isTrusted && program.packageName == path.substringBeforeLast('/').replace('/', '.')) {
            "invalid constructive Prelude package for '$path'"
        }
        program
    }
    val scope = CallableSignatureScope(programs)
    for ((path, program) in paths.zip(programs)) {
        for (function in program.declarations.filterIsInstance<FunDecl>()) {
            val encoded = ordinaryCallableSpelling(program, function, scope) ?: continue
            val owner = if (function.visibility == Visibility.PRIVATE) path else requireNotNull(program.packageName)
            entries.getOrPut("$owner.${function.name}", ::mutableListOf).add(encoded.removePrefix(function.name))
        }
    }
    Files.createDirectories(output.parent)
    Files.newBufferedWriter(output).use { writer ->
        for ((name, suffixes) in entries) {
            // The producer must explicitly select a signature if a host binding becomes overloaded.
            writer.append(name).append('\t').append(suffixes.singleOrNull() ?: "?").append('\n')
        }
    }
}
