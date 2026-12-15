package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.weaken
import lymc.signature.RuntimeRequirementArgument
import lymc.sir.EffectArgumentTelescope
import lymc.sir.EffectCallbackType
import lymc.sir.EffectRequirement
import lymc.sir.SirDeclaredAccess
import lymc.sir.nominalTypeHead

/** A prefix check on the same operands as the installed computation. A
 * reference can leave through a store, an exit, or a call without a matching
 * guarantee. A distinct binder alone never establishes separation. */
internal class ReferencePublication private constructor(
    private val kernel: LymKernel, private val roots: Map<Int, Root>,
    private val nominal: (LName) -> CheckedNominalClass?,
) {
    private sealed interface Root {
        class Object(val owner: CheckedNominalClass) : Root
        data object Handle : Root
    }

    companion object {
        fun check(
            kernel: LymKernel, access: SirDeclaredAccess?, arguments: EffectArgumentTelescope,
            nominal: (LName) -> CheckedNominalClass?,
        ): ReferencePublication? {
            if (access?.noEscape.isNullOrEmpty() && arguments.callbackParameters.values.none { !it.bounds?.protectedReceivers.isNullOrEmpty() }) return null
            val prefix = arguments.typeParameters.fold(CoreContext.empty) { at, type -> at.extend(type.nameHint, type.type) }
            var scope = prefix
            for ((position, type) in arguments.parameterTypes.withIndex()) {
                arguments.callbackParameters[position]?.let { checkCallback(kernel, scope, it, nominal) }
                scope = scope.extend(null, type)
            }
            val protected = access?.noEscape?.takeIf { it.isNotEmpty() } ?: return null
            val receivers = protected.associateWith { position ->
                if (position !in arguments.parameterTypes.indices) throw CoreKernelException("#noescape needs an authored value parameter")
                bound(arguments.parameterTypes.lastIndex - position)
            }
            // Declaration guards index the generic prefix as well.
            return checkPositions(kernel, scope, receivers, arguments.requirements, 0, nominal, arguments.callbackParameters.keys)
        }

        /** An adapter or factory may expose a decision even if the private
         * worker assumes the premise statically. Check the actual public view. */
        fun checkCallback(
            kernel: LymKernel, scope: CoreContext, shape: EffectCallbackType.Shape, nominal: (LName) -> CheckedNominalClass?,
        ) {
            val protected = shape.bounds?.protectedReceivers?.takeIf { it.isNotEmpty() } ?: return
            val at = shape.parameterTypes.fold(scope) { context, type -> context.extend(null, type) }
            val receivers = protected.associateBy { term ->
                val slot = (term as? LymTerm.BVar)?.index ?: throw CoreKernelException("#noescape needs a stable receiver")
                // Negative positions denote the immutable capture prefix.
                shape.parameterTypes.lastIndex - slot
            }
            checkPositions(kernel, at, receivers, shape.requirements, scope.size, nominal)
        }

        private fun checkPositions(
            kernel: LymKernel, scope: CoreContext, receivers: Map<Int, LymTerm>,
            requirements: List<EffectRequirement>, offset: Int, nominal: (LName) -> CheckedNominalClass?,
            callbacks: Set<Int> = emptySet(),
        ): ReferencePublication {
            val roots = receivers.mapValues { (position, receiver) ->
                val type = kernel.whnf(scope, kernel.infer(scope, receiver))
                if (position in callbacks && EffectCallbackType.shape(type)?.hasSupportedBound == true) {
                    return@mapValues Root.Handle
                }
                val owner = nominalTypeHead(type)?.name?.let(nominal)
                if (owner == null || CheckedNominalInstance.instantiate(kernel, scope, owner, type) == null) {
                    throw CoreKernelException("#noescape needs an object or program callback at ${rootLabel(position)}")
                }
                Root.Object(owner)
            }
            val result = ReferencePublication(kernel, roots, nominal)
            // Failed entry decisions run before the worker. They can allocate a
            // fresh error but may not pack a protected reference in that error.
            for (premise in requirements) {
                val failure = premise.runtime?.failure ?: continue
                for (operand in failure.arguments) if (operand is RuntimeRequirementArgument.Parameter) {
                    val index = offset + operand.position
                    if (index !in offset until scope.size) throw CoreKernelException("invalid entry failure argument")
                    result.expose(scope, kernel.infer(scope, bound(scope.size - 1 - index)), "entry failure")
                }
            }
            return result
        }
    }

    private fun reject(position: Int, channel: String): Nothing =
        throw CoreKernelException("#noescape cannot exclude publication of ${rootLabel(position)} through $channel")

    fun expose(scope: CoreContext, type: LymTerm, channel: String) {
        for ((position, root) in roots) if (!separate(scope, type, root, emptyMap())) reject(position, channel)
    }

    fun invokeCallback(
        scope: CoreContext, parameter: Int?, shape: EffectCallbackType.Shape, arguments: List<LymTerm>,
        origin: (LymTerm.BVar) -> Int?,
    ) {
        val bounds = shape.bounds
        val protected = bounds?.protectedAt(arguments).orEmpty()
        for ((position, root) in roots) when (root) {
            // A callback can have unknown captures, even with no arguments.
            is Root.Object -> if (protected.none { (it as? LymTerm.BVar)?.let(origin) == position }) {
                reject(position, "a callback without matching #noescape")
            }
            // Invoking the very handle under protection is safe only when
            // neither an exceptional exit nor a write through a captured
            // alias can publish it. The caller still checks every use of
            // the returned value. A write bound alone is insufficient.
            Root.Handle -> {
                if (parameter != position || EffectCallbackType.exceptionBound(shape.errorType) != EffectCallbackType.publicError ||
                    shape.requirements.any { it.runtime != null }) reject(position, "an unprotected callback invocation")
                val writes = bounds?.writeRootsAt(arguments) ?: reject(position, "a callback without a write bound")
                for (receiver in writes) {
                    if (!separate(scope, kernel.infer(scope, receiver), root, emptyMap())) {
                        reject(position, "a callback write that may carry a handle")
                    }
                }
            }
        }
    }

    fun invoke(
        scope: CoreContext, target: LName, arguments: List<LymTerm>, protection: List<Int>,
        origin: (LymTerm.BVar) -> Int?,
    ) {
        for ((position, root) in roots) {
            // The callee protects this exact object, including its aliases.
            if (protection.any { index -> (arguments.getOrNull(index) as? LymTerm.BVar)?.let(origin) == position }) continue
            if (arguments.any { !separate(scope, kernel.infer(scope, it), root, emptyMap()) }) {
                val spelling = target.value.substringAfterLast('.').substringBefore('$')
                reject(position, "call to '$spelling' without matching #noescape")
            }
        }
    }

    /** Follow ALL fields, including immutable captures and fields hidden
     * behind an inductive constructor. Follow a recursive edge only when the
     * entire family instance repeats. An abstract domain can carry aliases. */
    private fun separate(
        scope: CoreContext, type: LymTerm, root: Root, active: Map<LName, Seen>,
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
                layout.hasVirtualSlots) return false
            if (root is Root.Object && (root.owner.referenceProtocol != null || root.owner.constructor.open ||
                    generateSequence(layout) { it.parent }.any { it.name == root.owner.name })) return false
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

private fun rootLabel(position: Int): String =
    if (position < 0) "the protected capture" else "parameter ${position + 1}"
