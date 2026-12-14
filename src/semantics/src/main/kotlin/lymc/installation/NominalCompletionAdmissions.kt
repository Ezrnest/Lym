package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.termDependencies
import lymc.sir.CallableContract
import lymc.sir.EffectArgumentTelescope
import lymc.sir.RecordFieldBinding
import lymc.sir.SirDeclaredAccess
import lymc.sir.SirHeapPost
import lymc.sir.SirHeapReceiver
import lymc.sir.nominalTypeHead

internal data class OpenCompletionReceiver(val layout: CheckedNominalClass, val fields: List<CheckedNominalField>)

/** Object positions derivable from an authored signature and its exact, available layouts. */
internal class NominalCompletionAdmissions(
    private val kernel: LymKernel,
    private val findLayout: (LName) -> CheckedNominalClass?,
    private val trackFieldSeparation: Boolean,
    private val recordReference: (LName) -> Unit,
    private val recordAccessor: (LName) -> RecordFieldBinding?,
) {
    private fun select(scope: CoreContext, path: SirHeapReceiver.Parameter, values: List<LymTerm>): LymTerm {
        val root = values.getOrNull(path.index) ?: throw CoreKernelException("heap observation needs an actual receiver")
        return path.select(kernel, scope, root) { name ->
            recordAccessor(name)?.also { recordReference(it.accessor) }
        }
    }

    /** The admitted positions belong to the entire callable. A separate
     * proof for one exit has the same entry telescope as all other exits. */
    fun parameters(
        arguments: EffectArgumentTelescope, contract: CallableContract,
    ): Map<SirHeapReceiver.Parameter, CheckedNominalClass> = buildMap {
        val claims = contract.postconditions.filterIsInstance<SirHeapPost>()
        val access = contract.access
        for ((position, type) in arguments.parameterTypes.withIndex()) {
            val layout = layoutOf(type) ?: continue
            put(SirHeapReceiver.Parameter(position), layout)
        }
        val observed = claims.flatMap { it.observations }.mapNotNull { it.receiver as? SirHeapReceiver.Parameter }
        val roots = (access?.reads.orEmpty() + access?.modifies.orEmpty()).map { it.root }
        val paths = (observed + roots).filter { it.projections.isNotEmpty() }.distinct()
        if (paths.isEmpty()) return@buildMap
        val prefix = arguments.typeParameters.fold(CoreContext.empty) { scope, binder -> scope.extend(binder.nameHint, binder.type) }
        val scope = arguments.parameterTypes.fold(prefix) { current, type -> current.extend(null, type) }
        val values = arguments.parameterTypes.indices.reversed().map(::bound)
        for (path in paths) {
            val type = kernel.whnf(scope, kernel.infer(scope, select(scope, path, values)))
            val layout = layoutOf(type)
            if (layout != null) put(path, layout)
            else if (path in observed) throw CoreKernelException("record selection needs a checked reference layout")
        }
    }

    fun openParameters(arguments: EffectArgumentTelescope, access: SirDeclaredAccess?): Map<Int, OpenCompletionReceiver> = buildMap {
        val grants = access?.reads.orEmpty() + access?.modifies.orEmpty()
        for ((position, type) in arguments.parameterTypes.withIndex()) {
            val layout = nominalTypeHead(type)?.name?.let(findLayout) ?: continue
            if (layout.exportsOpaqueReference || layout.referenceOnly || !layout.constructor.open && !layout.hasVirtualSlots) continue
            val paths = grants.filter { it.parameter == position && it.root.projections.isEmpty() }
            val fields = layout.storedFields.filter { field ->
                !field.privateToOwner && paths.any { it.fields.isEmpty() || it.fields.first().spelling == field.spelling }
            }
            if (fields.isNotEmpty()) put(position, OpenCompletionReceiver(layout, fields))
        }
    }

    fun openFields(scope: CoreContext, parameters: Map<Int, OpenCompletionReceiver>, values: List<LymTerm>): List<CompletionFieldPlace> =
        parameters.flatMap { (position, shape) ->
            val (layout, fields) = shape
            val receiver = values[position]
            val type = kernel.whnf(scope, kernel.infer(scope, receiver))
            val instance = CheckedNominalInstance.instantiate(kernel, scope, layout, type)
                ?: throw CoreKernelException("nominal completion needs a checked instance of '${layout.name}'")
            recordReference(layout.addressAccessor.name)
            val address = LymTerm.App(instance.apply(layout.addressAccessor), receiver)
            fields.map { field ->
                termDependencies(field.key, null).forEach(recordReference)
                CompletionFieldPlace(instance.specialize(field.type), address, field.key)
            }
        }

    fun layoutOf(type: LymTerm): CheckedNominalClass? {
        val owner = nominalTypeHead(type)?.name ?: return null
        val layout = findLayout(owner) ?: return null
        val exactVisibleLayout = !layout.constructor.open && layout.parent == null &&
            !layout.hasVirtualSlots && (layout.publicProjectionFields.isNotEmpty() ||
                !layout.exportsOpaqueReference && !layout.referenceOnly)
        return layout.takeIf { it.indexed || exactVisibleLayout }
    }

    fun places(
        scope: CoreContext, rank: CoreLevel, parameters: Map<SirHeapReceiver.Parameter, CheckedNominalClass>, values: List<LymTerm>,
    ): List<CompletionObjectPlace> = parameters.map { (path, layout) ->
        val receiver = select(scope, path, values)
        shape(scope, rank, layout, kernel.infer(scope, receiver)).at(receiver)
    }

    fun shape(scope: CoreContext, rank: CoreLevel, layout: CheckedNominalClass, type: LymTerm): CompletionObjectShape {
        val instance = CheckedNominalInstance.instantiate(kernel, scope, layout, kernel.whnf(scope, type))
            ?: throw CoreKernelException("nominal completion needs a checked instance of '${layout.name}'")
        recordReference(layout.addressAccessor.name)
        recordReference(layout.descriptor.name)
        if (trackFieldSeparation) recordReference(layout.separatedFieldLayout.name)
        layout.stable?.metadataAccessor?.let { recordReference(it.name) }
        return instance.objectShape(rank, trackFieldSeparation)
    }
}
