package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.isTypeBinding
import lymc.sir.RecordFieldBinding
import lymc.sir.RuntimeDecisionProjection
import lymc.sir.SirHeapReceiver

/** Recheck the declared parent fields under the original parameters and all earlier fields.
 * A field of a generic type A is not a parent just because some caller instantiated A with a record. */
internal fun LymKernel.hasRecordPrefix(record: LRecordClass, count: Int): Boolean {
    var scope = CoreContext.empty
    var type = record.constructors.single().type
    repeat(record.parameterCount + count) { index ->
        val binder = type as? LymTerm.Pi ?: return false
        if (index >= record.parameterCount) {
            val domain = whnf(scope, binder.domain)
            val (head, arguments) = domain.constantApplication() ?: return false
            val parent = environment.lookupInductive(head.name) as? LRecordClass ?: return false
            if (arguments.size != parent.parameterCount || isProposition(scope, domain)) return false
        }
        scope = scope.extend(null, binder.domain)
        type = binder.codomain
    }
    return true
}

/** Reconstruct one ordinary projection from the actual receiver and the signed accessor. */
internal fun LymKernel.runtimeDecisionProjection(
    scope: CoreContext, accessor: LName, receiver: LymTerm, findAccessor: (LName) -> RecordFieldBinding?,
): RuntimeDecisionProjection? {
    val field = findAccessor(accessor)?.takeIf { it.accessor == accessor && !it.isGhost } ?: return null
    val receiverType = whnf(scope, infer(scope, receiver))
    val (head, parameters) = receiverType.constantApplication() ?: return null
    val record = environment.lookupInductive(head.name) as? LRecordClass ?: return null
    if (head.name != field.family || field.projection !in record.projectionNames || parameters.size != record.parameterCount ||
        isProposition(scope, receiverType)) {
        return null
    }
    val term = (parameters + receiver).fold(LymTerm.Const(accessor, head.levels) as LymTerm, LymTerm::App)
    val type = infer(scope, term)
    if (isProposition(scope, type) || isTypeBinding(scope, type)) return null
    return RuntimeDecisionProjection(field, head.levels, parameters, term, type)
}

/** Rebuild each logical selection from the actual operand. A named pure
 * selector can hide the private projections of an opaque family. It must
 * accept exactly that family's indices and the receiver, just like a
 * record accessor. It never grants a runtime projection. */
internal fun SirHeapReceiver.Parameter.select(
    kernel: LymKernel, scope: CoreContext, argument: LymTerm, accessor: (LName) -> RecordFieldBinding?,
    record: ((LName) -> Unit)? = null,
): LymTerm = projections.fold(argument) { receiver, projection ->
    fun reject(): Nothing = throw CoreKernelException("invalid record projection '$projection' in heap observation")
    val name = RecordFieldBinding.accessorName(projection)
    val field = accessor(name)
    if (field != null) {
        val checked = kernel.runtimeDecisionProjection(scope, name, receiver) { field }
            ?.takeIf { it.field.projection == projection } ?: reject()
        record?.invoke(name)
        checked.term
    } else {
        val declaration = kernel.environment.lookup(projection)?.takeIf { it.kind.definition } ?: reject()
        val domain = kernel.whnf(scope, kernel.infer(scope, receiver))
        val (head, arguments) = domain.constantApplication() ?: reject()
        if (head.levels.size != declaration.universeParameters.size || kernel.isProposition(scope, domain)) reject()
        val selected = applyConstant(projection, head.levels, arguments + receiver)
        val type = kernel.infer(scope, selected)
        if (kernel.isProposition(scope, type) || kernel.isTypeBinding(scope, type)) reject()
        record?.invoke(projection)
        selected
    }
}

/** Install checked recursor definitions for source field reads. */
internal fun installRecordAccessors(record: LRecordClass, kernel: LymKernel, ghostParameters: Set<Int>): List<RecordFieldBinding> {
    val recursor = record.recursor
    val parameters = record.parameterBinders.map { it.type }
    val constructor = record.constructors.single()
    var signature = constructor.type
    val fields = buildList {
        repeat(record.parameterCount) { signature = (signature as LymTerm.Pi).codomain }
        while (true) {
            val field = signature as? LymTerm.Pi ?: break
            add(field.domain)
            signature = field.codomain
        }
    }
    check(fields.size == record.fieldCount)

    val reference: LymTerm = LymTerm.Const(record.name, record.levelArguments)
    val parameterValues = parameters.indices.reversed().map { bound(it) }
    val owner = parameterValues.fold(reference, LymTerm::App)
    val context = parameters.fold(CoreContext.empty) { scope, type -> scope.extend(null, type) }
    val receiverContext = context.extend("self", owner)
    val projected = parameters.indices.reversed().mapTo(mutableListOf<LymTerm>()) { bound(it + 1) }
    val receiverArguments = projected.toList() + bound(0)
    val universeArguments = record.universeParameters.zip(record.levelArguments).toMap()

    val constructorContext = fields.fold(context) { scope, type -> scope.extend(null, type) }
    val constructorArguments = (parameters.size + fields.size - 1 downTo 0).map { bound(it) }
    val constructorHead: LymTerm = LymTerm.Const(constructor.name, record.levelArguments)
    val constructed = constructorArguments.fold(constructorHead, LymTerm::App)

    return record.projectionNames.mapIndexed { index, projection ->
        val result = fields[index].instantiateArguments(projected)
        val sort = kernel.whnf(receiverContext, kernel.infer(receiverContext, result)) as LymTerm.Sort
        val recursorLevels = recursor.universeParameters.map { id ->
            if (id == recursor.motiveLevelParameter) sort.level else universeArguments.getValue(id)
        }
        val motive = LymTerm.Lam("self", owner, result)
        val branch = fields.foldRight(bound(fields.lastIndex - index), LymTerm::Lam)
        val recursorHead: LymTerm = LymTerm.Const(recursor.recursorName, recursorLevels)
        val computation = (parameterValues + listOf(motive, branch)).fold(recursorHead, LymTerm::App)
        val name = RecordFieldBinding.accessorName(projection)
        kernel.checkDeclaration(UncheckedDeclaration(name,
            parameters.foldRight(LymTerm.Pi("self", owner, result), LymTerm::Pi),
            parameters.foldRight(computation, LymTerm::Lam), universeParameters = record.universeParameters))

        val accessor: LymTerm = LymTerm.Const(name, record.levelArguments)
        val read = (constructorArguments.take(parameters.size) + constructed).fold(accessor, LymTerm::App)
        val selected = constructorArguments[parameters.size + index]
        check(kernel.isDefEq(constructorContext, kernel.infer(constructorContext, selected), read, selected)) {
            "checked accessor '$name' does not compute its source field"
        }
        projected.add(receiverArguments.fold(accessor, LymTerm::App))
        RecordFieldBinding(record.name, projection, name, record.parameterCount + index in ghostParameters)
    }
}
