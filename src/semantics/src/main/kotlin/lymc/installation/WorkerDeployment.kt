package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreInterfaceEntry
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.projectCoreInterface
import lymc.core.substituteConstants
import lymc.core.termDependencies

/** A public computation has one checked definition. Private types needed to
 * check its body are never source bindings or declarations of the caller. */
internal class LogicalEffectEntry(
    val declaration: UncheckedDeclaration, val exposesRequest: Boolean,
    private val families: List<CoreInterfaceEntry.Inductives> = emptyList(),
) {
    fun checkIn(kernel: LymKernel): Set<LName> {
        // Only ordinary inductive blocks, rechecked for formation and positivity.
        // Signatures, equations and primitive registrations cannot enter here.
        val support = if (families.isEmpty()) emptySet() else kernel.installPinnedCoreInterface(families)
        kernel.checkDeclaration(declaration)
        return support
    }
}

/** Close private equations at their actual universes. A constructor or
 * recursor cannot be substituted by a definition. Rebuild just the families
 * its owner supplied in independently checked implementation evidence. */
internal fun closeDeployment(
    kernel: LymKernel, publication: LymKernel, entry: UncheckedDeclaration, external: Collection<CheckedModule>,
): LogicalEffectEntry {
    fun reject(reason: String): Nothing = throw CoreKernelException("execution entry '${entry.name}': $reason")
    val active = mutableMapOf<LName, UncheckedDeclaration>()
    val closed = mutableMapOf<LName, UncheckedDeclaration>()
    val pending = ArrayDeque<LName>()
    val typeRoots = linkedSetOf<LName>()
    fun visit(body: LymTerm) {
        for (name in termDependencies(body, null)) {
            if (name in closed || publication.environment.lookup(name) != null || external.none { it.ownsDeclaration(name) }) continue
            if (name in active) reject("cyclic private deployment equation '$name'")
            pending.addLast(name)
        }
    }
    val raw = checkNotNull(entry.value)
    visit(raw)
    while (pending.isNotEmpty()) {
        val name = pending.removeLast()
        if (name in closed || name in typeRoots) continue
        val ready = active.remove(name)
        if (ready != null) {
            closed[name] = ready.copy(value = checkNotNull(ready.value).substituteConstants(closed))
            continue
        }
        val declaration = external.firstNotNullOfOrNull { it.workerEquation(name) }
        if (declaration == null) {
            typeRoots.add(name)
            continue
        }
        active[name] = declaration
        pending.addLast(name)
        visit(checkNotNull(declaration.value))
    }
    val result = raw.substituteConstants(closed)
    if (!kernel.isDefEq(CoreContext.empty, entry.type, raw, result)) reject("closing a deployment changes the checked computation")
    val families = if (typeRoots.isEmpty()) emptyList() else {
        val members = external.flatMapTo(hashSetOf()) { it.workerFamilyMembers }
        members.removeAll { publication.environment.lookup(it) != null }
        for (root in typeRoots) if (root !in members) reject("cannot close private deployment reference '$root'")
        val projection = kernel.projectCoreInterface(members, typeRoots, emptySet())
        for (reference in projection.externalReferences) if (publication.environment.lookup(reference) == null) {
            reject("private deployment type needs unavailable declaration '$reference'")
        }
        projection.entries.map {
            it as? CoreInterfaceEntry.Inductives ?: reject("unexpected non-inductive private deployment support")
        }
    }
    return LogicalEffectEntry(entry.copy(value = result), exposesRequest = false, families)
}
