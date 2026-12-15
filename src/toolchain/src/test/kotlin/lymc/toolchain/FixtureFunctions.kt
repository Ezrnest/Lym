package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import lymc.core.LName
import lymc.elab.logicSymbols
import lymc.elab.parseLogic
import lymc.elab.sourceDeclarationSpelling
import lymc.frontend.CallableSignatureScope
import lymc.frontend.SourceFile
import lymc.frontend.ast.FunDecl

/** Capture expected declaration identities before a test deletes or replaces the provider source. */
internal fun Path.functionNames(source: String = Files.readString(this)): (String) -> LName {
    // ModuleSources resolves symlinks before deriving private names. Some tests prepare
    // the expected identity before writing the file, so resolve its existing ancestors too.
    val program = parseLogic(SourceFile(toFile().canonicalPath, source))
    val scope = CallableSignatureScope(listOf(program))
    val names = program.declarations.filterIsInstance<FunDecl>().groupBy(
        { function -> listOfNotNull(program.packageName, function.name).joinToString(".") },
        { function -> logicSymbols(program, function, scope).single().name },
    )
    return { spelling -> names.getValue(spelling).single() }
}

internal fun Path.functionName(spelling: String, source: String = Files.readString(this)): LName = functionNames(source)(spelling)

/** A snapshot records the resolved file imports, including types selected by wildcard imports. */
internal fun PublishedLogicModule.functionName(spelling: String): LName =
    files.flatMap { it.declarations.flatten() }.single { it.name.sourceDeclarationSpelling() == spelling }.name
