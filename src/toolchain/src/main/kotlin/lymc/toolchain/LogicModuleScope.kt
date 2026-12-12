package lymc.toolchain

import lymc.core.LName
import lymc.elab.LogicDiagnostic
import lymc.elab.LogicNameBinding
import lymc.elab.LogicSymbol
import lymc.elab.ReceiverMember
import lymc.elab.ReceiverMemberKind
import lymc.elab.bindLogicNames
import lymc.elab.implicitCoreReferences
import lymc.elab.logicSymbolsByDeclaration
import lymc.elab.reexportRequiresExplicitImport
import lymc.elab.resolveImport
import lymc.elab.sourceDeclarationSpelling
import lymc.frontend.CallableSignatureScope
import lymc.frontend.SourceSpan
import lymc.frontend.ast.AxiomDecl
import lymc.frontend.ast.ImportDecl
import lymc.frontend.ast.Program
import lymc.frontend.ast.Visibility
import lymc.frontend.defaultCoreSpellings
import lymc.frontend.defaultLogicConnectiveSpellings

internal data class Export(
    val name: LName,
    val declaringPackage: String,
    val explicitOnly: Boolean = false,
    val member: ReceiverMember? = null,
    val operatorName: String? = null,
    val parameterNames: List<String>? = null,
    val recordProjectionOf: LName? = null,
    val parameterGroupSizes: List<Int> = emptyList(),
    val finalRequirementNames: List<String?> = emptyList(),
    val aliasParameterGroups: List<Int> = emptyList(),
    val resultParameterGroups: List<Int> = emptyList(),
    val effectGroupWorker: Boolean = false,
) {
    val includeByPrefix: Boolean get() = member == null || member.kind == ReceiverMemberKind.NOMINAL_METHOD

    fun binding() = LogicNameBinding(name, member, operatorName = operatorName, parameterNames = parameterNames,
        recordProjectionOf = recordProjectionOf, parameterGroupSizes = parameterGroupSizes, finalRequirementNames = finalRequirementNames,
        aliasParameterGroups = aliasParameterGroups, resultParameterGroups = resultParameterGroups,
        effectGroupWorker = effectGroupWorker)

    fun reexportedAs(spelling: String): Export = copy(
        explicitOnly = member == null && reexportRequiresExplicitImport(spelling, name.value, declaringPackage),
    )
}

internal fun ownExports(name: String, symbols: List<LogicSymbol>): Map<String, List<Export>> {
    val exports = linkedMapOf<String, MutableList<Export>>()
    for (symbol in symbols) {
        if (symbol.visibility != Visibility.PUBLIC) continue
        val binding = Export(symbol.name, name, member = symbol.member, operatorName = symbol.operatorName,
            parameterNames = symbol.parameterNames, recordProjectionOf = symbol.recordProjectionOf,
            parameterGroupSizes = symbol.parameterGroupSizes, finalRequirementNames = symbol.finalRequirementNames,
            aliasParameterGroups = symbol.aliasParameterGroups, resultParameterGroups = symbol.resultParameterGroups,
            effectGroupWorker = symbol.effectGroupWorker)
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
    val shared = bindLogicNames(name.ifEmpty { null }, symbols.filter { it.visibility != Visibility.PRIVATE })
    val publicNames = symbols.filter { it.visibility == Visibility.PUBLIC }.mapTo(mutableSetOf()) { it.name }
    // Spelling aliases and qualified bindings can refer to the same declaration. Resolve those
    // identities once per package, retaining import order before the common scope in each file.
    val permissions = run {
        val common = shared.values.asSequence().flatten().mapTo(implicitCoreReferences.toMutableSet()) { it.name }
        files.map { file -> if (file.importedNames.isEmpty()) common else file.importedNames + common }
    }
    val explicitAxioms = files.flatMapTo(mutableSetOf()) { it.explicitAxioms }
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
    val declarationSymbols = run {
        val providers = fileImports.mapValues { (_, imports) -> imports.toMap() }
        val dependencies = importedPackages.associateWith { external(it, null) }
        val aliasGroups = buildMap {
            for (exports in dependencies.values) for (bindings in exports.values) for (binding in bindings) {
                if (binding.aliasParameterGroups.isNotEmpty()) put(binding.name.value, binding.aliasParameterGroups)
            }
        }
        val scope = CallableSignatureScope(files, { file, spec -> providers.getValue(file).getValue(spec) }, aliasGroups) { provider ->
            buildMap {
                for ((spelling, candidates) in dependencies.getValue(provider)) {
                    val original = candidates.map { it.name.sourceDeclarationSpelling() }.distinct().singleOrNull() ?: continue
                    put(spelling, original)
                }
            }
        }
        logicSymbolsByDeclaration(files, scope)
    }
    private val own = packages.mapValues { (name, programs) ->
        ownExports(name, programs.flatMap { declarationSymbols.getValue(it).flatten() })
    }
    private val namedImportTargets = mutableMapOf<ImportDecl, Set<LName>>()

    val exports: Map<String, Map<String, List<Export>>>
    val imports: Map<Program, Map<String, List<LogicNameBinding>>>
    val scopes: Map<String, PackageScopes>
    val decisionReexports: Map<LName, Set<LName>>

    init {
        val projectionNames = declarationSymbols.values.asSequence().flatten().flatten()
            .filter { it.recordProjectionOf != null }.mapTo(mutableSetOf(), LogicSymbol::name)
        val claimedProjections = mutableSetOf<LName>()
        for ((file, slots) in declarationSymbols) {
            for ((declaration, symbols) in file.declarations.zip(slots)) {
                val conflict = symbols.firstOrNull { it.name in projectionNames && !claimedProjections.add(it.name) }
                if (conflict != null) {
                    throw LogicDiagnostic(declaration.span, "declaration '${conflict.name}' conflicts with a record field")
                }
            }
        }
        val indexed = linkedMapOf<String, Map<String, List<Export>>>()
        val visiting = linkedSetOf<String>()
        fun index(name: String, span: SourceSpan?): Map<String, List<Export>> {
            val local = packages[name] ?: return external(name, span)
            indexed[name]?.let { return it }
            if (!visiting.add(name)) {
                throw LogicInputError("$span: cyclic public re-exports: ${(visiting.toList() + name).joinToString(" -> ")}")
            }
            val exported = linkedMapOf<String, MutableList<Export>>()
            for (file in local) for ((spec, provider) in fileImports.getValue(file)) {
                if (!spec.isPublic) continue
                val resolved = resolveImport(spec, provider, index(provider, spec.span), Export::explicitOnly, Export::includeByPrefix)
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

        exports = packages.keys.associateWith { index(it, null) }
        val defaults = if (packages.keys.all { it == "lym.core" }) emptyMap() else buildMap {
            for ((provider, spellings) in listOf("lym.core" to defaultCoreSpellings, "lym.logic" to defaultLogicConnectiveSpellings)) {
                for ((spelling, symbols) in index(provider, null)) {
                    if (spelling !in spellings) continue
                    val bindings = symbols.filter { it.declaringPackage == provider && it.member?.kind != ReceiverMemberKind.EXTENSION_FUNCTION }
                        .map { it.binding().copy(receiverLookup = false) }
                    if (bindings.isEmpty()) continue
                    put(spelling, bindings)
                    put("$provider.$spelling", bindings)
                }
            }
        }
        imports = files.associateWith { file ->
            val names = linkedMapOf<String, MutableList<LogicNameBinding>>()
            for ((spec, provider) in fileImports.getValue(file)) {
                val candidates = index(provider, spec.span)
                val direct = candidates[spec.name.removePrefix("$provider.")]
                if (spec.name != provider && direct?.any { it.recordProjectionOf != null } == true) {
                    namedImportTargets[spec] = direct.mapTo(mutableSetOf(), Export::name)
                }
                val resolved = resolveImport(spec, provider, candidates, Export::explicitOnly, Export::includeByPrefix)
                for ((spelling, qualified, binding) in resolved) {
                    val origin = binding.declaringPackage
                    if (origin != provider && origin !in packages) {
                        val declarations = external(origin, spec.span)
                        check(declarations.values.any { choices -> choices.any { it.name == binding.name && it.declaringPackage == origin } }) {
                            "unavailable original declaration '${binding.name}' for re-export by '$provider'"
                        }
                    }
                    val lexical = binding.binding()
                    names.getOrPut(spelling, ::mutableListOf).add(lexical)
                    if (qualified != spelling) names.getOrPut(qualified, ::mutableListOf).add(lexical.copy(receiverLookup = false))
                    if (!binding.includeByPrefix && spec.alias == null && qualified == spec.name) {
                        val memberName = qualified.removePrefix("$provider.")
                        if (memberName != spelling) {
                            names.getOrPut(memberName, ::mutableListOf).add(lexical.copy(receiverLookup = false))
                        }
                    }
                }
            }
            if (file.packageName == "lym.core") names else defaults + names
        }
        scopes = packages.mapValues { (name, programs) ->
            PackageScopes(name, programs.map { file ->
                val slots = declarationSymbols.getValue(file)
                val visible = imports.getValue(file).values.asSequence().flatten().mapTo(mutableSetOf()) { it.name }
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
                throw LogicDiagnostic(spec.span, "'${spec.name}' has no projection under the checked Prop elimination rule")
            }
        }
    }
}
