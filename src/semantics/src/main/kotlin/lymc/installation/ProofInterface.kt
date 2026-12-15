package lymc.installation

import lymc.core.CoreInterfaceEntry
import lymc.core.LName
import lymc.core.LymEnvironment
import lymc.core.interfaceReferences
import lymc.core.termDependencies

/** A subset of the original logical interface. The package table may keep only
 * original public symbols from the retained entries, never local proof steps. */
class ProofInterface internal constructor(val surface: PublishedModuleInterface, val names: Set<LName>)

/** Only the defining module can be reduced from this evidence. Bodies behind
 * imported signatures and worker entries may need additional declarations later. */
internal fun LymEnvironment.selectProofInterface(
    surface: PublishedModuleInterface, target: LName, evidence: List<EvidenceDeclaration>,
    layouts: Map<LName, CheckedNominalClass>,
): ProofInterface? {
    // A worker can introduce additional requirements only once it is submitted.
    // Keep its complete module if the proof reaches any of its local entries.
    val effects = surface.effects.mapTo(hashSetOf()) { it.name }
    val generated = surface.nominalClasses.flatMapTo(hashSetOf()) { layouts.getValue(it.name).generatedNames }
    val entries = mutableMapOf<LName, CoreInterfaceEntry>()
    val pending = ArrayDeque<LName>()
    pending.add(target)
    for (entry in surface.core) {
        if (entry is CoreInterfaceEntry.Inductives) {
            for (member in entry.block.inductives) {
                val family = checkNotNull(lookupInductive(member.name))
                for (symbol in family.generatedMembers()) entries[symbol] = entry
            }
        } else {
            entries[entry.providedName()] = entry
            // Do not reduce the package trust summary to what a particular proof uses.
            if (entry is CoreInterfaceEntry.Definition && entry.declaration.trusted) pending.add(entry.declaration.name)
        }
    }
    for (step in evidence) {
        pending.add(step.name)
        pending.addAll(termDependencies(step.type, step.value))
        for (block in step.inductives) pending.addAll(block.externalTypes())
    }
    val accessors = surface.accessors.groupBy { it.family }
    val kept = linkedSetOf<LName>()
    while (pending.isNotEmpty()) {
        val symbol = pending.removeFirst()
        if (symbol in generated || symbol in effects || linkedEntryOwner(symbol) in effects ||
            symbol in surface.pureNominalOwners) return null
        val entry = entries[symbol] ?: continue
        if (entry is CoreInterfaceEntry.Regenerate) return null
        val name = entry.providedName()
        if (!kept.add(name)) continue
        pending.addAll(interfaceReferences(entry))
        if (entry is CoreInterfaceEntry.Inductives) {
            for (member in entry.block.inductives) {
                for (field in accessors[member.name].orEmpty()) pending.add(field.accessor)
            }
        }
        surface.signatures[name]?.let { signature ->
            pending.addAll(signature.interfaceReferences())
            surface.purePostconditions[name]?.let(pending::add)
            surface.defaultDecisions[name]?.let(pending::add)
        }
    }
    if (kept.size == surface.core.size && surface.ruleGroups.isEmpty() && effects.isEmpty()) return null
    val names = entries.filterValues { it.providedName() in kept }.keys
    val selected = PublishedModuleInterface(
        core = surface.core.filter { it.providedName() in kept },
        effects = emptyList(),
        signatures = surface.signatures.filterKeys { it in names },
        accessors = surface.accessors.filter { it.family in names },
        ghostParameters = surface.ghostParameters.filterKeys { it in names },
        purePostconditions = surface.purePostconditions.filterKeys { it in names },
        constructorParameters = surface.constructorParameters.filterKeys { it in names },
        defaultDecisions = surface.defaultDecisions.filterKeys { it in names },
    )
    return ProofInterface(selected, names)
}
