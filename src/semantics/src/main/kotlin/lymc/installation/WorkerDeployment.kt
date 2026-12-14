package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreInterfaceEntry
import lymc.core.CoreKernelException
import lymc.core.CoreTransparency
import lymc.core.LName
import lymc.core.LymCoreItem
import lymc.core.LymCoreModule
import lymc.core.LymEnvironment
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.projectCoreImplementation
import lymc.core.substituteConstants
import lymc.core.termDependencies

/** A public computation has one checked definition. Private types needed to
 * check its body are never source bindings or declarations of the caller. */
internal class LogicalEffectEntry(
    val declaration: UncheckedDeclaration, val exposesRequest: Boolean,
    private val support: List<LymCoreItem> = emptyList(),
) {
    fun checkIn(kernel: LymKernel): Set<LName> {
        if (support.isEmpty()) {
            kernel.checkDeclaration(declaration)
            return emptySet()
        }
        // Check the whole dependency order on a fork. Installing an interface
        // here would also mark the private definitions as exported equations.
        val before = kernel.environment
        kernel.checkModule(LymCoreModule(support + LymCoreItem.Declaration(declaration)))
        return kernel.environment.allDeclarations().mapNotNullTo(linkedSetOf()) {
            it.name.takeIf { name -> name != declaration.name && before.lookup(name) == null }
        }
    }
}

/** Close private equations at their actual universes. A constructor or
 * recursor cannot be substituted by a definition. Rebuild just the families
 * its owner supplied in independently checked implementation evidence. */
internal fun closeDeployment(
    kernel: LymKernel, imports: LymEnvironment, installed: LymEnvironment,
    entry: UncheckedDeclaration, external: Collection<CheckedModule>,
): LogicalEffectEntry {
    fun reject(reason: String): Nothing = throw CoreKernelException("execution entry '${entry.name}': $reason")
    val active = mutableMapOf<LName, UncheckedDeclaration>()
    val closed = mutableMapOf<LName, UncheckedDeclaration>()
    val pending = ArrayDeque<LName>()
    val typeRoots = linkedSetOf<LName>()
    fun visit(body: LymTerm) {
        for (name in termDependencies(body, null)) {
            // A private alias may already have been checked for an earlier
            // entry. Closing the body must also work in isolation on replay.
            if (name in closed || imports.lookup(name) != null || external.none { it.ownsDeclaration(name) }) continue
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
            if (installed.lookup(name) == null) typeRoots.add(name)
            continue
        }
        active[name] = declaration
        pending.addLast(name)
        visit(checkNotNull(declaration.value))
    }
    val result = raw.substituteConstants(closed)
    if (!kernel.isDefEq(CoreContext.empty, entry.type, raw, result)) reject("closing a deployment changes the checked computation")
    val support = if (typeRoots.isEmpty()) emptyList() else {
        val members = external.flatMapTo(hashSetOf()) { it.workerTypeSupport }
        members.removeAll { installed.lookup(it) != null }
        for (root in typeRoots) if (root !in members) reject("cannot close private deployment reference '$root'")
        val projection = kernel.projectCoreImplementation(members, typeRoots)
        for (reference in projection.externalReferences) if (installed.lookup(reference) == null) {
            reject("private deployment type needs unavailable declaration '$reference'")
        }
        projection.entries.map { item ->
            when (item) {
                is CoreInterfaceEntry.Inductives -> LymCoreItem.InductiveBlock(item.block)
                is CoreInterfaceEntry.Definition -> {
                    val d = item.declaration
                    if (d.trusted || d.value == null || d.transparency != CoreTransparency.TRANSPARENT) {
                        reject("private deployment type needs a checked equation for '${d.name}'")
                    }
                    LymCoreItem.Declaration(d)
                }
                is CoreInterfaceEntry.Signature, is CoreInterfaceEntry.Regenerate ->
                    reject("private deployment types cannot introduce signatures or registrations")
            }
        }
    }
    return LogicalEffectEntry(entry.copy(value = result), exposesRequest = false, support)
}
