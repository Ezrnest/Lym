package lymc.toolchain

import lymc.core.LName
import lymc.elab.LogicDiagnostic
import lymc.elab.LogicNameBinding
import lymc.elab.LogicSymbol
import lymc.elab.ReceiverMemberKind
import lymc.elab.bindLogicNames
import lymc.elab.implicitCoreReferences
import lymc.elab.inferValueShapes
import lymc.elab.logicSymbolsByDeclaration
import lymc.elab.reexportRequiresExplicitImport
import lymc.elab.resolveImport
import lymc.elab.sourceDeclarationSpelling
import lymc.elab.withValueShapes
import lymc.frontend.CallableSignatureScope
import lymc.frontend.SourceSpan
import lymc.frontend.ast.AxiomDecl
import lymc.frontend.ast.ImportDecl
import lymc.frontend.ast.Program
import lymc.frontend.ast.Visibility
import lymc.frontend.defaultCoreSpellings
import lymc.frontend.defaultLogicConnectiveSpellings

internal data class Export(
    val binding: LogicNameBinding,
    val declaringPackage: String,
    val explicitOnly: Boolean = false,
) {
    val name: LName get() = binding.name
    val includeByPrefix: Boolean get() = binding.member == null || binding.member?.kind == ReceiverMemberKind.NOMINAL_METHOD || binding.member?.derived == true

    fun reexportedAs(spelling: String): Export = copy(
        explicitOnly = binding.member == null && reexportRequiresExplicitImport(spelling, name.value, declaringPackage),
    )
}

internal fun ownExports(name: String, symbols: List<LogicSymbol>): Map<String, List<Export>> {
    val exports = linkedMapOf<String, MutableList<Export>>()
    val attached = symbols.mapNotNull { function ->
        function.instance?.let { it.source to function.toNameBinding() }
    }.groupBy({ it.first }, { it.second })
    for (symbol in symbols) {
        if (symbol.visibility != Visibility.PUBLIC) continue
        val declaration = symbol.toNameBinding()
        val binding = Export(attached[symbol.name]?.let { declaration.copy(attached = it) } ?: declaration, name)
        for (spelling in symbol.sourceSpellings) exports.getOrPut(spelling, ::mutableListOf).add(binding)
    }
    return exports
}

internal fun Map<String, List<Export>>.withoutUnavailable(names: Set<LName>): Map<String, List<Export>> =
    if (names.isEmpty()) this else buildMap {
        for ((spelling, candidates) in this@withoutUnavailable) {
            val retained = candidates.filter { it.name !in names }
            if (retained.isNotEmpty()) put(spelling, retained)
        }
    }

internal fun decisionReexports(
    exports: Map<String, Map<String, List<Export>>>, scopes: Map<String, PackageScopes>,
): Map<LName, Set<LName>> = buildMap<LName, MutableSet<LName>> {
    for ((name, table) in exports) for (bindings in table.values) for (binding in bindings) {
        if (binding.declaringPackage != name && binding.declaringPackage in scopes) {
            getOrPut(binding.name, ::mutableSetOf).addAll(scopes.getValue(name).publicNames)
        }
    }
}

internal class PackageScopes(name: String, val files: List<ReplayFileScope>) {
    val symbolsByFile = files.associate { it.origin to it.declarations.flatten() }
    private val symbols = symbolsByFile.values.flatten()
    val declaredNames = symbols.mapTo(mutableSetOf()) { it.name }
    private val sharedSymbols = symbols.filter { it.visibility != Visibility.PRIVATE }
    val shared by lazy(LazyThreadSafetyMode.NONE) { bindLogicNames(name.ifEmpty { null }, sharedSymbols) }
    val publicNames = symbols.filter { it.visibility == Visibility.PUBLIC }.mapTo(mutableSetOf()) { it.name }
    val sharedNames: Set<LName> = java.util.Set.copyOf(sharedSymbols.mapTo(implicitCoreReferences.toMutableList()) { it.name })
    val explicitAxioms = files.flatMapTo(mutableSetOf()) { it.explicitAxioms }
}

/** Both the syntax pass and the declaration pass follow exactly the same public import graph. */
internal class ExportIndex(
    private val imports: Map<String, List<Pair<ImportDecl, String>>>,
    private val own: Map<String, Map<String, List<Export>>>,
    private val external: (String, SourceSpan?) -> Map<String, List<Export>>,
    private val syntaxOnly: Boolean = false,
) {
    // The syntax pass has no entries for non-operator declarations. Check for missing names in the full pass.
    fun resolve(spec: ImportDecl, provider: String) =
        resolveImport(spec, provider, invoke(provider, spec.span), Export::explicitOnly, Export::includeByPrefix,
            requireMember = !syntaxOnly)

    private val indexed = linkedMapOf<String, Map<String, List<Export>>>()
    private val visiting = linkedSetOf<String>()
    operator fun invoke(name: String, span: SourceSpan?): Map<String, List<Export>> {
        val local = imports[name] ?: return external(name, span)
        indexed[name]?.let { return it }
        if (!visiting.add(name)) {
            throw LogicInputError("$span: cyclic public re-exports: ${(visiting.toList() + name).joinToString(" -> ")}")
        }
        val exported = linkedMapOf<String, MutableList<Export>>()
        for ((spec, provider) in local) {
            if (!spec.isPublic) continue
            val resolved = resolve(spec, provider)
            for ((spelling, _, binding) in resolved) {
                exported.getOrPut(spelling, ::mutableListOf).add(binding.reexportedAs(spelling))
            }
        }
        for ((spelling, bindings) in own.getValue(name)) {
            exported.getOrPut(spelling, ::mutableListOf).addAll(bindings)
        }
        return exported.mapValues { it.value.distinct() }.also {
            visiting.remove(name)
            indexed[name] = it
        }
    }
}

/** Index only source names here. The installer supplies all checked types and definitions. */
internal class LogicModuleScope(
    packages: Map<String, List<Program>>,
    packageFor: (Program, ImportDecl) -> String,
    external: (String, SourceSpan?) -> Map<String, List<Export>>,
) {
    val files = packages.values.flatten()
    private val fileImports = files.associateWith { file -> file.imports.map { it to packageFor(file, it) } }
    val importedPackages: Set<String> = fileImports.values.flatten().mapTo(linkedSetOf()) { it.second } - packages.keys
    private val namedImportTargets = mutableMapOf<ImportDecl, Set<LName>>()

    val declarationSymbols: Map<Program, List<List<LogicSymbol>>>
    val exports: Map<String, Map<String, List<Export>>>
    val imports: Map<Program, Map<String, List<LogicNameBinding>>>
    val scopes: Map<String, PackageScopes>
    val decisionReexports: Map<LName, Set<LName>>

    init {
        val declared = run {
            val providers = fileImports.mapValues { (_, imports) -> imports.toMap() }
            val dependencies = importedPackages.associateWith { external(it, null) }
            val aliases = buildMap {
                for (exports in dependencies.values) for (bindings in exports.values) for (export in bindings) {
                    export.binding.aliasShape?.let { put(export.name.value, it) }
                }
            }
            val scope = CallableSignatureScope(files, { file, spec -> providers.getValue(file).getValue(spec) }, aliases) { provider ->
                buildMap {
                    for ((spelling, candidates) in dependencies.getValue(provider)) {
                        val original = candidates.map { it.name.sourceDeclarationSpelling() }.distinct().singleOrNull() ?: continue
                        put(spelling, original)
                    }
                }
            }
            logicSymbolsByDeclaration(files, scope)
        }
        val own = packages.mapValues { (name, programs) ->
            ownExports(name, programs.flatMap { declared.getValue(it).flatten() })
        }
        val conditionalNames = declared.values.asSequence().flatten().flatten()
            .filter { it.checkedFamilyMemberOf != null }.mapTo(mutableSetOf(), LogicSymbol::name)
        val claimedMembers = mutableSetOf<LName>()
        for ((file, slots) in declared) {
            for ((declaration, symbols) in file.declarations.zip(slots)) {
                val conflict = symbols.firstOrNull { it.name in conditionalNames && !claimedMembers.add(it.name) }
                if (conflict != null) {
                    val kind = if (conflict.name.value.endsWith(".nestedRec")) "a generated nested recursor" else "a record field"
                    throw LogicDiagnostic(declaration.span, "declaration '${conflict.name}' conflicts with $kind")
                }
            }
        }
        val index = ExportIndex(packages.mapValues { (_, programs) -> programs.flatMap(fileImports::getValue) }, own, external)
        val indexedExports = packages.keys.associateWith { index(it, null) }
        val defaults = if (packages.keys.all { it == "lym.core" }) emptyMap() else buildMap {
            for ((provider, spellings) in listOf("lym.core" to defaultCoreSpellings, "lym.logic" to defaultLogicConnectiveSpellings)) {
                for ((spelling, symbols) in index(provider, null)) {
                    if (spelling !in spellings) continue
                    val bindings = symbols.filter {
                        it.declaringPackage == provider && it.binding.member?.kind != ReceiverMemberKind.EXTENSION_FUNCTION
                    }.map { it.binding.copy(receiverLookup = false) }
                    if (bindings.isEmpty()) continue
                    put(spelling, bindings)
                    put("$provider.$spelling", bindings)
                }
            }
        }
        val indexedImports = files.associateWith { file ->
            val names = linkedMapOf<String, MutableList<LogicNameBinding>>()
            for ((spec, provider) in fileImports.getValue(file)) {
                val candidates = index(provider, spec.span)
                val direct = candidates[spec.name.removePrefix("$provider.")]
                if (spec.name != provider && direct?.any { it.binding.checkedFamilyMemberOf != null } == true) {
                    namedImportTargets[spec] = direct.mapTo(mutableSetOf(), Export::name)
                }
                val resolved = resolveImport(spec, provider, candidates, Export::explicitOnly, Export::includeByPrefix)
                for ((spelling, qualified, export) in resolved) {
                    val origin = export.declaringPackage
                    if (origin != provider && origin !in packages) {
                        val declarations = external(origin, spec.span)
                        check(declarations.values.any { choices -> choices.any { it.name == export.name && it.declaringPackage == origin } }) {
                            "unavailable original declaration '${export.name}' for re-export by '$provider'"
                        }
                    }
                    val lexical = export.binding
                    names.getOrPut(spelling, ::mutableListOf).add(lexical)
                    if (qualified != spelling) names.getOrPut(qualified, ::mutableListOf).add(lexical.copy(receiverLookup = false))
                    if (!export.includeByPrefix && spec.alias == null && qualified == spec.name) {
                        val memberName = qualified.removePrefix("$provider.")
                        if (memberName != spelling) {
                            names.getOrPut(memberName, ::mutableListOf).add(lexical.copy(receiverLookup = false))
                        }
                    }
                }
            }
            if (file.packageName == "lym.core") names else defaults + names
        }
        val values = inferValueShapes(declared, indexedImports)
        if (values.isEmpty()) {
            declarationSymbols = declared
            exports = indexedExports
            imports = indexedImports
        } else {
            fun bind(binding: LogicNameBinding) = values[binding.name]?.let { binding.copy(sourceShape = it) } ?: binding
            declarationSymbols = declared.mapValues { (_, slots) -> slots.withValueShapes(values) }
            exports = indexedExports.mapValues { (_, names) ->
                names.mapValues { (_, entries) -> entries.map { it.copy(binding = bind(it.binding)) } }
            }
            imports = indexedImports.mapValues { (_, names) ->
                names.mapValues { (_, entries) -> entries.map(::bind) }
            }
        }
        scopes = packages.mapValues { (name, programs) ->
            PackageScopes(name, programs.map { file ->
                val slots = declarationSymbols.getValue(file)
                val visible = mutableSetOf<LName>()
                for (names in imports.getValue(file).values) for (binding in names) {
                    visible.add(binding.name)
                    binding.attached.mapTo(visible) { it.name }
                }
                val axioms = if (file.isTrusted) file.declarations.indices.filter { file.declarations[it] is AxiomDecl }
                    .mapTo(mutableSetOf()) { slots[it].single().name } else emptySet()
                ReplayFileScope(checkNotNull(file.sourcePath), slots, visible, axioms)
            })
        }
        decisionReexports = decisionReexports(exports, scopes)
    }

    fun requireAvailableImports(unavailable: Set<LName>) {
        if (unavailable.isEmpty()) return
        for ((spec, targets) in namedImportTargets) {
            if (targets.all { it in unavailable }) {
                val reason = if (targets.all { it.value.endsWith(".nestedRec") }) "has no checked nested recursor"
                else "has no projection under the checked Prop elimination rule"
                throw LogicDiagnostic(spec.span, "'${spec.name}' $reason")
            }
        }
    }
}
