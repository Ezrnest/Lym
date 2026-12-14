package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.weaken
import lymc.signature.RuntimeRequirementArgument
import lymc.sir.EffectArgumentTelescope
import lymc.sir.EffectCallbackType
import lymc.sir.SirDeclaredAccess
import lymc.sir.nominalTypeHead

/** A prefix check on the same operands as the installed computation. A
 * reference can leave through a store, an exit, or a call without a matching
 * guarantee. A distinct binder alone never establishes separation. */
internal class ReferencePublication private constructor(
    private val kernel: LymKernel, private val roots: Map<Int, CheckedNominalClass>,
    private val nominal: (LName) -> CheckedNominalClass?,
) {
    companion object {
        fun check(
            kernel: LymKernel, access: SirDeclaredAccess?, arguments: EffectArgumentTelescope,
            nominal: (LName) -> CheckedNominalClass?,
        ): ReferencePublication? {
            val positions = access?.noEscape?.takeIf { it.isNotEmpty() } ?: return null
            var scope = arguments.typeParameters.fold(CoreContext.empty) { at, type -> at.extend(type.nameHint, type.type) }
            val scopes = arguments.parameterTypes.map { type -> scope.also { scope = scope.extend(null, type) } }
            val roots = positions.associateWith { position ->
                val at = scopes.getOrNull(position) ?: throw CoreKernelException("#noescape needs an authored value parameter")
                val type = kernel.whnf(at, arguments.parameterTypes[position])
                val owner = nominalTypeHead(type)?.name?.let(nominal)
                if (owner == null || CheckedNominalInstance.instantiate(kernel, at, owner, type) == null) {
                    throw CoreKernelException("#noescape needs an object at parameter ${position + 1}")
                }
                owner
            }
            val result = ReferencePublication(kernel, roots, nominal)
            // Failed entry decisions run before the worker. They can allocate a
            // fresh error but may not pack a protected reference in that error.
            for (premise in arguments.requirements) {
                val failure = premise.runtime?.failure ?: continue
                for (operand in failure.arguments) if (operand is RuntimeRequirementArgument.Parameter) {
                    val at = scopes.getOrNull(operand.position) ?: throw CoreKernelException("invalid entry failure argument")
                    result.expose(at, arguments.parameterTypes[operand.position], "entry failure")
                }
            }
            return result
        }
    }

    private fun reject(position: Int, channel: String): Nothing =
        throw CoreKernelException("#noescape cannot exclude publication of parameter ${position + 1} through $channel")

    fun expose(scope: CoreContext, type: LymTerm, channel: String) {
        for ((position, root) in roots) if (!separate(scope, type, root, emptyMap())) reject(position, channel)
    }

    fun invoke(
        scope: CoreContext, target: LName, arguments: List<LymTerm>, protection: List<Int>,
        origin: (LymTerm.BVar) -> Int?,
    ) {
        for ((position, root) in roots) {
            // The callee protects this exact object, including its aliases.
            if (protection.any { index -> (arguments.getOrNull(index) as? LymTerm.BVar)?.let(origin) == position }) continue
            if (arguments.any { !separate(scope, kernel.infer(scope, it), root, emptyMap()) }) {
                reject(position, "call to '$target' without matching #noescape")
            }
        }
    }

    /** Follow ALL fields, including immutable captures and fields hidden
     * behind an inductive constructor. Follow a recursive edge only when the
     * entire family instance repeats. An abstract domain can carry aliases. */
    private fun separate(
        scope: CoreContext, type: LymTerm, root: CheckedNominalClass, active: Map<LName, Seen>,
    ): Boolean {
        if (kernel.isErasedRuntimeBinding(scope, type)) return true
        val normalized = kernel.whnf(scope, type)
        val (head, args) = normalized.constantApplication() ?: return false
        if (head.name == EffectCallbackType.handle) return false
        val seen = active[head.name]
        if (seen != null) return normalized == seen.type.weaken(scope.size - seen.depth)
        val next = active + (head.name to Seen(normalized, scope.size))
        val layout = nominal(head.name)
        if (layout != null) {
            if (layout.constructor.open || layout.referenceOnly || layout.referenceProtocol != null || layout.indexed ||
                layout.hasVirtualSlots || root.referenceProtocol != null || root.constructor.open) return false
            if (generateSequence(layout) { it.parent }.any { it.name == root.name }) return false
            val instance = CheckedNominalInstance.instantiate(kernel, scope, layout, normalized) ?: return false
            return instance.ancestry(kernel, scope).all { owner ->
                !owner.layout.referenceOnly && owner.layout.constructor.argumentTypes.all {
                    separate(scope, owner.specialize(it), root, next)
                }
            }
        }
        val family = kernel.environment.lookupInductive(head.name) ?: return false
        val levels = family.universeParameters.zip(head.levels).toMap()
        for (constructor in family.constructors) {
            var fields = constructor.type.instantiateLevels(levels)
            for (parameter in args.take(family.parameterCount)) {
                val binder = fields as? LymTerm.Pi ?: return false
                fields = binder.codomain.instantiateArguments(listOf(parameter))
            }
            var at = scope
            while (fields is LymTerm.Pi) {
                if (!separate(at, fields.domain, root, next)) return false
                at = at.extend(fields.nameHint, fields.domain)
                fields = fields.codomain
            }
        }
        return true
    }

    private data class Seen(val type: LymTerm, val depth: Int)
}
