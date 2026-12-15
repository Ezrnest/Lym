package lymc.translation.validation

import lymc.installation.ImportedPureRuntimeFunction
import lymc.installation.PureExecutionEntry
import lymc.installation.PureRuntimeFunction
import lymc.installation.RuntimeArrayLength
import lymc.installation.CheckedNominalStableField
import lymc.installation.RuntimeCall
import lymc.installation.RuntimeCallTarget
import lymc.installation.RuntimeCallable
import lymc.installation.RuntimeConstant
import lymc.installation.RuntimeDataType
import lymc.installation.RuntimeErasedType
import lymc.installation.RuntimeIndex
import lymc.installation.RuntimeIndexedRecursor
import lymc.installation.RuntimeMatch
import lymc.installation.RuntimeNominalClassTemplate
import lymc.installation.RuntimeNominalType
import lymc.installation.RuntimeQuotientCall
import lymc.installation.RuntimePureLoop
import lymc.installation.RuntimeValueScope
import lymc.installation.RuntimeValueType
import lymc.installation.nominalReferences
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirCallConvention
import lymc.mir.MirConstructor
import lymc.mir.MirDataType
import lymc.mir.MirFunction
import lymc.mir.MirLoopCapture
import lymc.mir.MirLoopRegion
import lymc.mir.MirLoopStep
import lymc.mir.MirNominalLayout
import lymc.mir.MirNominalType
import lymc.mir.MirProgram
import lymc.mir.MirResultType
import lymc.mir.MirValue
import lymc.mir.pureLoopAt
import lymc.mir.rootedPureProgram
import lymc.mir.tailLoopAt
import lymc.sir.SirValue
import lymc.translation.toMirConstructor
import lymc.translation.mirIdentity
import lymc.translation.mirTypeArguments
import lymc.translation.toMirNominalInstantiations
import lymc.translation.toMirResultType
import lymc.translation.toMirType

/** Resolve the candidate operation from the checked call target without invoking erasure. */
internal fun checkedCallOperands(
    source: RuntimeCall, candidate: MirValue, follow: (Int, RuntimeCallTarget) -> Unit,
    checkLayout: (RuntimeNominalType) -> Unit, reject: (String) -> Nothing,
    checkOperand: (Int, SirValue, MirValue) -> Unit,
) {
    val operands = checkedIntrinsicOperands(source.target, candidate, reject) ?: run {
        if (candidate !is MirValue.Call) reject("drops a call to '${source.target.name}'")
        if (candidate.typeArguments != source.typeArguments.mapValues { (_, type) -> type.toMirResultType() }) {
            reject("changes the checked type arguments of '${source.target.name}'")
        }
        if (candidate.nominalInstantiations != source.nominalInstantiations.toMirNominalInstantiations(checkLayout)) {
            reject("changes the checked nominal instantiations of '${source.target.name}'")
        }
        source.typeArguments.values.asSequence().flatMap(RuntimeValueType::nominalReferences).forEach(checkLayout)
        follow(candidate.target, source.target)
        candidate.arguments
    }
    if (operands.size != source.arguments.size) reject("changes the call arity")
    for ((slot, expected) in source.arguments.withIndex()) {
        val actual = operands[slot]
        if (source.parameterTypes[slot] == RuntimeErasedType) {
            if (actual != MirValue.ErasedOperand) reject("changes the erased call operand at slot ${slot + 1}")
        } else {
            checkOperand(slot, expected, actual)
        }
    }
}

private fun checkedIntrinsicOperands(
    target: RuntimeCallTarget, candidate: MirValue, reject: (String) -> Nothing,
): List<MirValue>? {
    val operation = target.intrinsic ?: return null
    if (candidate !is MirValue.Intrinsic || candidate.operation != operation) reject("changes the checked intrinsic operation")
    if (candidate.type != target.resultType.toMirType()) reject("changes the checked intrinsic result type")
    return candidate.operands
}

private fun checkQuotientWorker(source: RuntimeQuotientCall, candidate: MirValue, reject: (String) -> Nothing) {
    when (source) {
        is RuntimeQuotientCall.Make -> {
            val type = source.quotientType.toMirType()
            val constructor = checkNotNull(type.variantConstructors()).single()
            if (candidate !is MirValue.Constructor || candidate.type != type || candidate.constructor != constructor ||
                candidate.fields != listOf(MirValue.Parameter(0))) {
                reject("changes the checked quotient representative or constructor")
            }
        }
        is RuntimeQuotientCall.Lift -> {
            if (candidate !is MirValue.Invoke || candidate.type != source.callbackType.toMirType() ||
                candidate.steps != 1 || candidate.function != MirValue.Parameter(0)) {
                reject("changes the checked quotient lift callback")
            }
            val quotient = source.quotientType
            if (quotient == null) {
                if (candidate.arguments.isNotEmpty()) reject("retains the erased quotient representative")
                return
            }
            val type = quotient.toMirType()
            val constructor = checkNotNull(type.variantConstructors()).single()
            val match = candidate.arguments.singleOrNull() as? MirValue.Match
                ?: reject("drops the checked quotient representative")
            val branch = match.cases.singleOrNull()
            if (match.subject != MirValue.Parameter(1) || match.subjectType != type ||
                match.result != constructor.fields.single() || branch?.constructor != constructor || branch.body != MirValue.Local(1)) {
                reject("changes the checked quotient representative")
            }
        }
    }
}

private fun checkIndexedRecursor(
    source: RuntimeIndexedRecursor, target: Int, candidate: MirValue, reject: (String) -> Nothing,
) {
    if (candidate !is MirValue.Invoke || candidate.type != source.branchType.toMirType() ||
        candidate.steps != 2 || candidate.function != MirValue.Parameter(1) ||
        candidate.arguments.size != 2 || candidate.arguments.first() != MirValue.Parameter(0)) {
        reject("changes the checked recursive branch or its current index")
    }
    val callback = candidate.arguments[1] as? MirValue.Lambda
        ?: reject("drops the checked recursive callback")
    if (callback.type != source.callbackType.toMirType()) reject("changes the checked recursive callback type")
    val proof = callback.body as? MirValue.Lambda ?: reject("moves the recursive call before proof application")
    if (proof.type != (source.callbackType.result as RuntimeCallable).toMirType()) {
        reject("changes the checked recursive proof application")
    }
    val recursive = proof.body as? MirValue.Call ?: reject("drops the checked recursive call")
    if (recursive.target != target || recursive.arguments != listOf(MirValue.Local(0), MirValue.Parameter(1)) ||
        recursive.typeArguments != source.mirTypeArguments() || recursive.nominalInstantiations.isNotEmpty()) {
        reject("changes the checked recursive target, index or branch")
    }
}

internal fun checkRuntimeConstant(expected: RuntimeConstant, actual: MirValue, reject: (String) -> Nothing) {
    when (expected) {
        is RuntimeConstant.Natural -> if (actual !is MirValue.Natural || actual.type != expected.type.toMirType() ||
            actual.value != expected.value) reject("changes the materialized natural number")
        is RuntimeConstant.Text -> if (expected.type.toMirType() != MirBuiltinScalars.textType ||
            actual != MirValue.Text(expected.value)) reject("changes the materialized text")
        is RuntimeConstant.Float64 -> if (actual != MirValue.Float64(expected.bits)) reject("changes the materialized Float64")
        is RuntimeConstant.Constructed -> {
            val constructor = MirConstructor(expected.constructor.value, expected.fields.map { it.type.toMirType() })
            val fields = matchingConstructionOperands(expected.type.toMirType(), constructor, expected.type.array, actual, reject)
                ?: reject("changes the materialized constructor")
            if (fields.size != expected.fields.size) reject("changes the fields of the materialized value")
            for ((field, emitted) in expected.fields.zip(fields)) checkRuntimeConstant(field, emitted, reject)
        }
    }
}

/** A checked erasure relates every reachable candidate function to its exact source specialization. */
class CheckedMir private constructor(
    override val program: MirProgram,
    val bodies: CheckedPureBodies,
    publicClasses: Set<MirNominalType> = emptySet(),
) : CheckedExecutableMir {
    override val roots: List<Int> get() = bodies.roots
    override val publicClasses: Set<MirNominalType> = java.util.Set.copyOf(publicClasses)
    val entry: PureRuntimeFunction get() = bodies.sourceAt(checkNotNull(roots.firstOrNull()) {
        "checked MIR has no callable entry"
    })

    fun rootedAt(index: Int): CheckedMir = bodies.rootedAt(index)

    companion object {
        fun verifyErasure(entry: PureExecutionEntry, candidate: MirProgram): CheckedMir =
            verifyErasure(mapOf(0 to entry.function), candidate)

        internal fun verifyErasure(
            roots: Map<Int, PureRuntimeFunction>, candidate: MirProgram, publicClasses: List<RuntimeNominalType> = emptyList(),
            nominalTemplates: List<RuntimeNominalClassTemplate> = emptyList(),
        ): CheckedMir {
            require(roots.isNotEmpty() || publicClasses.isNotEmpty() || nominalTemplates.isNotEmpty()) { "library erasure needs checked roots" }
            val layouts = candidate.layouts.associateBy { it.nominal }
            val used = mutableMapOf<MirNominalType, RuntimeNominalType>()
            fun reject(message: String): Nothing = throw IllegalArgumentException(message)
            fun checkLayout(type: RuntimeNominalType) = checkNominalLayout(type, layouts, used, reject = ::reject)
            for (type in publicClasses) checkLayout(type)
            checkNominalTemplates(nominalTemplates, candidate.nominalTemplates, ::checkLayout, ::reject)
            val bodies = CheckedPureBodies.verifyErasure(roots, candidate.functions.withIndex().associate { it.index to it.value }, layouts, used)
            require(used.keys == layouts.keys) { "ordinary erasure added unused nominal layouts" }
            return CheckedMir(candidate, bodies, publicClasses.mapTo(linkedSetOf(), RuntimeNominalType::mirIdentity))
        }
    }
}

/** An ordinary reference selected for a native binding, with its erased calling convention. */
class CheckedNativeReference private constructor(internal val source: PureRuntimeFunction) {
    val name: String get() = source.name.value
    val parameters: List<MirResultType> = java.util.List.copyOf(source.runtimeParameters.map { it.type.toMirResultType() })
    val result: MirResultType = source.resultType.toMirResultType()

    companion object {
        fun from(source: PureRuntimeFunction): CheckedNativeReference {
            require(source.sir.genericParameterCount == 0 && source.sir.universeParameters.isEmpty()) {
                "native binding for '${source.name}' needs a monomorphic reference"
            }
            require(source.intrinsic == null) { "native binding for '${source.name}' requires an ordinary call target" }
            return CheckedNativeReference(source)
        }
    }
}

/** Verified pure functions retain the original table's indices, including in a mixed executable. */
class CheckedPureBodies private constructor(
    functions: Map<Int, MirFunction>,
    sources: Map<Int, RuntimeCallTarget>,
    roots: List<Int>,
    private val layouts: Map<MirNominalType, MirNominalLayout>,
) {
    private val functions = java.util.Map.copyOf(functions)
    private val sources: Map<Int, RuntimeCallTarget> = java.util.Map.copyOf(sources)
    val roots: List<Int> = java.util.List.copyOf(roots)

    fun functionAt(index: Int): MirFunction = functions.getValue(index)
    private val controlFlow by lazy { functions.mapNotNull { (index, function) ->
        (function.pureLoopAt() ?: function.tailLoopAt(index))?.let { index to it }
    }.toMap() }

    /** The ordinary ABI is retained when the checked body has a shared block-based implementation. */
    fun controlFlowAt(index: Int): MirFunction? = controlFlow[index]

    internal fun sourceAt(index: Int): PureRuntimeFunction = requireNotNull(sources.getValue(index) as? PureRuntimeFunction) {
        "pure MIR entry needs a local body"
    }
    fun rootedAt(index: Int): CheckedMir =
        CheckedMir.verifyErasure(mapOf(0 to sourceAt(index)), rootedPureProgram(index, ::functionAt, layouts))

    /** A project host binding can substitute only its checked, monomorphic source declaration. */
    fun matchesNativeReference(index: Int, binding: CheckedNativeReference): Boolean {
        val source = sources[index] as? PureRuntimeFunction ?: return false
        val reference = binding.source
        val declaration = reference.declaration ?: return false
        return source.declaration === declaration && declaration.genericParameterCount == 0 &&
            declaration.universeParameters.isEmpty() && source.typeBinders.isEmpty() && reference.typeBinders.isEmpty() &&
            source.runtimeParameters == reference.runtimeParameters && source.resultType == reference.resultType
    }

    /** A closed published wrapper may appear in multiple installed worker scopes. */
    fun sameClosedDeclaration(first: Int, second: Int): Boolean {
        val source = sources.getValue(first)
        val other = sources.getValue(second)
        return when (source) {
            is ImportedPureRuntimeFunction -> source == other
            is RuntimeQuotientCall -> source == other && source.typeBinders.isEmpty()
            is RuntimeIndexedRecursor -> source == other && source.typeBinders.isEmpty()
            is PureRuntimeFunction -> {
                val declaration = source.declaration
                declaration != null && other is PureRuntimeFunction && declaration === other.declaration &&
                    declaration.genericParameterCount == 0 && declaration.universeParameters.isEmpty()
            }
        }
    }
    fun scalarConstructorsOf(type: MirDataType): List<MirConstructor>? =
        if (type.shape == null) roots.firstNotNullOfOrNull {
            (sources.getValue(it) as? PureRuntimeFunction)?.scalarConstructorsOf(type.classifier)
        }?.map { it.toMirConstructor() } else null

    companion object {
        internal fun verifyErasure(
            roots: Map<Int, RuntimeCallTarget>, functions: Map<Int, MirFunction>,
            layouts: Map<MirNominalType, MirNominalLayout>, usedLayouts: MutableMap<MirNominalType, RuntimeNominalType>,
            checkLayout: (RuntimeNominalType, (String) -> Nothing) -> Unit = { type, reject ->
                checkNominalLayout(type, layouts, usedLayouts, reject = reject)
            },
            drainEffects: ((Int, RuntimeCallTarget) -> Unit) -> Unit = {},
        ): CheckedPureBodies {
            val orderedRoots = sortedSetOf<Int>()
            val pending = ArrayDeque<Int>()
            val sourceByIndex = mutableMapOf<Int, RuntimeCallTarget>()
            val indexBySource = mutableMapOf<RuntimeCallTarget, Int>()
            fun follow(index: Int, target: RuntimeCallTarget) {
                require(index in functions) { "pure MIR target '${target.name}' is unavailable" }
                val previous = sourceByIndex.putIfAbsent(index, target)
                require(previous == null || previous == target) { "pure MIR changes a call specialization" }
                val previousIndex = indexBySource.putIfAbsent(target, index)
                require(previousIndex == null || previousIndex == index) { "pure MIR duplicates a call specialization" }
                if (previous == null) pending.addLast(index)
            }
            fun root(index: Int, target: RuntimeCallTarget) {
                follow(index, target)
                orderedRoots += index
            }
            for ((index, target) in roots.toSortedMap()) root(index, target)

            fun operands(type: RuntimeDataType, constructor: MirConstructor, actual: MirValue, context: String): List<MirValue> =
                checkNotNull(matchingConstructionOperands(type.toMirType(), constructor, type.array, actual) {
                    throw IllegalArgumentException("$context $it")
                })

            fun verifyType(type: RuntimeValueType, context: String) {
                type.nominalReferences().forEach { nominal ->
                    checkLayout(nominal) { throw IllegalArgumentException("$context $it") }
                }
            }

            fun checkValue(
                source: PureRuntimeFunction,
                expected: SirValue,
                actual: MirValue,
                scope: RuntimeValueScope = source.valueScope,
            ) {
                val context = "erasure for '${source.name}'"
                fun checkStableField(read: CheckedNominalStableField, receiver: SirValue, candidate: MirValue) {
                    checkLayout(read.owner) { throw IllegalArgumentException("$context $it") }
                    require(candidate is MirValue.ReadStableField && candidate.owner == read.storageOwner.mirIdentity() &&
                        candidate.slot == read.storageSlot) {
                        "$context changes the stable field read"
                    }
                    checkValue(source, receiver, candidate.receiver, scope)
                }
                fun checkLength(length: RuntimeArrayLength) {
                    verifyType(length.receiverType, context)
                    require(actual is MirValue.ArrayLength && actual.receiverType == length.receiverType.toMirType() &&
                        actual.type == length.type.toMirType()) { "$context changes the array length operation" }
                    val projection = length.projection
                    if (projection == null) checkValue(source, length.receiver, actual.receiver, scope)
                    else checkStableField(projection, length.receiver, actual.receiver)
                }
                fun checkCall(call: RuntimeCall) {
                    fun reject(detail: String): Nothing = throw IllegalArgumentException("$context $detail")
                    checkedCallOperands(call, actual, ::follow, { checkLayout(it, ::reject) }, ::reject) { _, expected, actual ->
                        checkValue(source, expected, actual, scope)
                    }
                }
                fun closureBody(layers: List<RuntimeCallable>, candidate: MirValue): MirValue {
                    var body = candidate
                    for (layer in layers) {
                        verifyType(layer, context)
                        val lambda = body as? MirValue.Lambda
                        require(lambda != null && lambda.type == layer.toMirType()) { "$context changes a closure signature" }
                        body = lambda.body
                    }
                    return body
                }
                fun checkMatch(match: RuntimeMatch) {
                    verifyType(match.subjectType, context)
                    verifyType(match.result, context)
                    require(actual is MirValue.Match && actual.subjectType == match.subjectType.toMirType() &&
                        actual.result == match.result.toMirResultType() && actual.cases.size == match.cases.size) {
                        "$context changes a match signature"
                    }
                    checkValue(source, match.subject, actual.subject, scope)
                    for ((branch, erased) in match.cases.zip(actual.cases)) {
                        require(erased.constructor == branch.constructor.toMirConstructor()) { "$context changes a match case" }
                        var body = erased.body
                        for (argument in branch.forwarded) {
                            verifyType(argument.type, context)
                            require(body is MirValue.Let && body.type == argument.type.toMirResultType()) {
                                "$context changes an applied match argument"
                            }
                            checkValue(source, argument.operand, body.initializer, scope)
                            body = body.body
                        }
                        checkValue(source, branch.body, body, branch.scope)
                    }
                }
                fun checkLoop(loop: RuntimePureLoop, candidate: MirLoopRegion, outside: RuntimeValueScope) {
                    loop.carried.forEach { verifyType(it, context) }
                    require(candidate.carried == loop.carried.map { it.toMirResultType() } &&
                        candidate.initial.size == loop.initial.size) { "$context changes the loop state slots" }
                    for ((expectedInitial, actualInitial) in loop.initial.zip(candidate.initial)) {
                        checkValue(source, expectedInitial, actualInitial, outside)
                    }

                    fun checkStep(expected: SirValue, actual: MirLoopStep, at: RuntimeValueScope) {
                        when {
                            expected === loop.next -> {
                                require(actual is MirLoopStep.Repeat && actual.arguments.size == loop.nextValues.size) {
                                    "$context changes the loop backedge"
                                }
                                for ((argument, operand) in loop.nextValues.zip(actual.arguments)) {
                                    checkValue(source, argument, operand, at)
                                }
                            }
                            expected === loop.exit -> require(actual == MirLoopStep.Exit) { "$context changes the loop exit" }
                            expected is SirValue.Let -> {
                                val nested = source.loop(expected, at)
                                if (nested != null) {
                                    require(actual is MirLoopStep.While) { "$context drops a nested loop" }
                                    checkLoop(nested, actual.loop, at)
                                    checkStep(nested.continuation, actual.continuation, nested.after)
                                } else {
                                    val (type, body) = source.bind(expected, at)
                                    if (type == null) checkStep(expected.body, actual, body)
                                    else {
                                        verifyType(type, context)
                                        require(actual is MirLoopStep.Let && actual.type == type.toMirResultType()) {
                                            "$context drops or changes a loop local binding"
                                        }
                                        checkValue(source, expected.initializer, actual.initializer, at)
                                        checkStep(expected.body, actual.body, body)
                                    }
                                }
                            }
                            expected === loop.guard -> {
                                val match = source.loopGuard(loop, at)
                                verifyType(match.subjectType, context)
                                require(actual is MirLoopStep.Match && actual.subjectType == match.subjectType.toMirType() &&
                                    actual.cases.size == match.cases.size) { "$context changes the loop match signature" }
                                checkValue(source, match.subject, actual.subject, at)
                                for ((branch, erased) in match.cases.zip(actual.cases)) {
                                    require(erased.constructor == branch.constructor.toMirConstructor()) {
                                        "$context changes a loop match case"
                                    }
                                    var body = erased.body
                                    for (argument in branch.forwarded) {
                                        verifyType(argument.type, context)
                                        require(body is MirLoopStep.Let && body.type == argument.type.toMirResultType()) {
                                            "$context changes a loop guard argument"
                                        }
                                        checkValue(source, argument.operand, body.initializer, at)
                                        body = body.body
                                    }
                                    checkStep(branch.body, body, branch.scope)
                                }
                            }
                            else -> error("checked pure loop has a path without a backedge or exit")
                        }
                    }

                    checkStep(loop.step, candidate.step, loop.header)
                }
                if (expected === source.returned && scope === source.valueScope) {
                    source.structuralMatch?.let { return checkMatch(it) }
                }
                when (expected) {
                    is SirValue.Local -> {
                        val local = scope.localSlot(expected.index)
                        val matches = if (local != null) actual == MirValue.Local(local)
                        else actual is MirValue.Parameter && actual.slot == source.runtimeSlot(expected.index, scope)
                        require(matches) { "$context changes the returned operand" }
                    }
                    is SirValue.IndexUse -> when (val index = source.runtimeIndex(expected)) {
                        is RuntimeIndex.Parameter -> require(actual == MirValue.Parameter(index.slot)) {
                            "$context changes the supplied runtime index"
                        }
                        is RuntimeIndex.Constant -> {
                            verifyType(index.value.type, context)
                            checkRuntimeConstant(index.value, actual) {
                                throw IllegalArgumentException("$context changes the materialized index")
                            }
                        }
                        is RuntimeArrayLength -> checkLength(index)
                    }
                    is SirValue.Natural -> require(actual is MirValue.Natural && actual.type == MirDataType(expected.family.value) &&
                        actual.value == expected.value) { "$context changes a natural literal" }
                    is SirValue.Text -> require(actual == MirValue.Text(expected.value)) { "$context changes a text literal" }
                    is SirValue.Constructor -> {
                        val construction = source.construction(expected, scope)
                        verifyType(construction.type, context)
                        val constructor = construction.constructor
                        val fields = operands(construction.type, constructor.toMirConstructor(), actual, context)
                        require(fields.size == construction.operands.size) { "$context changes the retained fields" }
                        for ((field, emitted) in construction.operands.zip(fields)) {
                            checkValue(source, field, emitted, scope)
                        }
                    }
                    is SirValue.Proof -> throw IllegalArgumentException("$context needs proof operand erasure")
                    is SirValue.TypeValue -> error("erasure verification received a type operand in a runtime position")
                    is SirValue.Ghost -> error("erasure verification received a ghost operand in a runtime position")
                    is SirValue.Let -> {
                        source.loop(expected, scope)?.let { loop ->
                            val result = source.typeOf(loop.continuation, loop.after)
                            verifyType(result, context)
                            val captures = source.runtimeParameters.mapIndexed { slot, parameter ->
                                MirLoopCapture(parameter.type.toMirResultType(), MirValue.Parameter(slot))
                            } + scope.runtimeLocals.mapIndexed { slot, type ->
                                MirLoopCapture(type.toMirResultType(), MirValue.Local(slot))
                            }
                            require(actual is MirValue.While && actual.captures == captures &&
                                actual.parameterCount == source.runtimeParameters.size && actual.result == result.toMirResultType()) {
                                "$context changes the loop continuation signature or its captures"
                            }
                            checkLoop(loop, actual.loop, scope)
                            return checkValue(source, loop.continuation, actual.continuation, loop.after)
                        }
                        val (type, bodyScope) = source.bind(expected, scope)
                        if (type == null) {
                            checkValue(source, expected.body, actual, bodyScope)
                        } else {
                            verifyType(type, context)
                            require(actual is MirValue.Let && actual.type == type.toMirResultType()) {
                                "$context drops or changes a local binding"
                            }
                            checkValue(source, expected.initializer, actual.initializer, scope)
                            checkValue(source, expected.body, actual.body, bodyScope)
                        }
                    }
                    is SirValue.Projection -> {
                        val field = source.projectionOf(expected, scope)
                        require(actual is MirValue.ReadField && actual.receiverType == field.receiverType.toMirType() && actual.slot == field.slot) {
                            "$context changes the selected record field"
                        }
                        checkValue(source, expected.receiver, actual.receiver, scope)
                    }
                    is SirValue.StableField -> checkStableField(source.stableFieldOf(expected, scope), expected.receiver, actual)
                    is SirValue.SameRef -> {
                        require(actual is MirValue.SameRef) { "$context changes the identity comparison" }
                        checkValue(source, expected.left, actual.left, scope)
                        checkValue(source, expected.right, actual.right, scope)
                    }
                    is SirValue.NominalUpcast -> {
                        val checked = source.nominalUpcastOf(expected, scope)
                        checkLayout(checked.source) { throw IllegalArgumentException("$context $it") }
                        require(actual is MirValue.NominalUpcast && actual.source == checked.source.mirIdentity() &&
                            actual.target == checked.target.mirIdentity()) { "$context changes the nominal upcast" }
                        checkValue(source, checked.receiver, actual.receiver, scope)
                    }
                    is SirValue.Call -> {
                        source.forwardedOperand(expected, scope)?.let { return checkValue(source, it, actual, scope) }
                        source.arrayLength(expected, scope)?.let { return checkLength(it) }
                        source.arrayTabulation(expected, scope)?.let {
                            verifyType(it.callable, context)
                            require(actual is MirValue.Tabulate && actual.type == it.type.toMirType() &&
                                actual.lengthType == it.lengthType.toMirType() && actual.callable == it.callable.toMirType()) {
                                "$context changes the array tabulation"
                            }
                            checkValue(source, it.length, actual.length, scope)
                            return checkValue(source, it.callback, actual.callback, scope)
                        }
                        checkCall(source.runtimeCall(expected, scope))
                    }
                    is SirValue.Match, is SirValue.RecursorCall -> {
                        if (expected is SirValue.RecursorCall) source.indexedRecursionOf(expected, scope)?.let { recursion ->
                            val worker = recursion.worker
                            require(actual is MirValue.Call && actual.arguments.size == 2 &&
                                actual.typeArguments == worker.mirTypeArguments() && actual.nominalInstantiations.isEmpty()) {
                                "$context changes the checked indexed recursion call"
                            }
                            follow(actual.target, worker)
                            checkValue(source, recursion.index, actual.arguments[0], scope)
                            val branch = worker.branchType
                            val body = closureBody(listOf(branch, branch.result as RuntimeCallable), actual.arguments[1])
                            return checkValue(source, recursion.branch.body, body, recursion.branchScope)
                        }
                        val emptyResult = source.emptyEliminationType(expected, scope)
                        if (emptyResult != null) {
                            require(actual == MirValue.Unreachable(emptyResult.toMirType())) {
                                "$context changes the checked empty elimination"
                            }
                        } else {
                            check(expected is SirValue.Match) { "erasure verification received an unadmitted eliminator call" }
                            checkMatch(source.match(expected, scope))
                        }
                    }
                    is SirValue.MatchedValue -> require(actual == MirValue.Local(checkNotNull(scope.matchedSlot(expected.match)))) {
                        "$context changes the matched operand"
                    }
                    is SirValue.RecursiveCall -> checkCall(source.recursiveCall(expected, scope))
                    is SirValue.Lambda -> {
                        val (layers, bodyScope) = source.bindLambda(expected, scope)
                        checkValue(source, expected.body, closureBody(layers, actual), bodyScope)
                    }
                    is SirValue.Apply -> {
                        source.matchApplication(expected, scope)?.let { return checkMatch(it) }
                        source.arrayUpdate(expected, scope)?.let { update ->
                            verifyType(update.type, context)
                            require(actual is MirValue.UpdateArray && actual.type == update.type.toMirType() &&
                                actual.indexType == update.indexType.toMirType()) { "$context changes the array update" }
                            checkValue(source, update.receiver, actual.receiver, scope)
                            checkValue(source, update.index, actual.index, scope)
                            return checkValue(source, update.replacement, actual.replacement, scope)
                        }
                        val read = source.arrayRead(expected, scope)
                        if (read != null) {
                            verifyType(read.receiverType, context)
                            require(actual is MirValue.ReadArray && actual.receiverType == read.receiverType.toMirType()) {
                                "$context changes the array read"
                            }
                            require(actual.indexType == read.indexType.toMirType()) { "$context changes the array index type" }
                            checkValue(source, read.receiver, actual.receiver, scope)
                            checkValue(source, read.index, actual.index, scope)
                        } else {
                            val applied = source.application(expected, scope)
                            verifyType(applied.callable, context)
                            require(actual is MirValue.Invoke && actual.type == applied.callable.toMirType() &&
                                actual.steps == applied.steps && actual.arguments.size == applied.arguments.size) {
                                "$context changes the function application"
                            }
                            checkValue(source, expected.function, actual.function, scope)
                            for ((operand, erased) in applied.arguments.zip(actual.arguments)) {
                                checkValue(source, operand, erased, scope)
                            }
                        }
                    }
                }
            }

            drainEffects(::root)
            while (pending.isNotEmpty()) {
                val index = pending.removeFirst()
                val source = sourceByIndex.getValue(index)
                val function = functions.getValue(index)
                val name = source.name.value
                require(function.name == name) { "erasure for '$name' changes the function identity" }
                require(function.convention == MirCallConvention.ORDINARY) { "erasure for '$name' changes the call convention" }
                require(function.typeBinders == source.typeBinders) { "erasure for '$name' changes the authored type binders" }
                require(function.importedInterface == (source is ImportedPureRuntimeFunction)) {
                    "erasure for '$name' changes the imported interface status"
                }
                val parameters = source.runtimeParameters
                val retained = function.ordinaryParameterTypes
                require(retained.size == parameters.size) { "erasure for '$name' changes the runtime arity" }
                for ((slot, expected) in parameters.withIndex()) {
                    val type = expected.type
                    verifyType(type, "erasure for '$name'")
                    require(retained[slot] == type.toMirResultType()) {
                        "erasure for '$name' changes the type of runtime parameter ${slot + 1}"
                    }
                }
                val result = source.resultType
                verifyType(result, "erasure for '$name'")
                require(function.returnType == result.toMirResultType()) { "erasure for '$name' changes the result type" }
                if (source is PureRuntimeFunction) {
                    val returned = requireNotNull(function.returnExpression) { "erasure for '$name' changes the ordinary return block" }
                    val intrinsicOperands = checkedIntrinsicOperands(source, returned) {
                        throw IllegalArgumentException("erasure for '$name' $it")
                    }
                    if (intrinsicOperands == null) checkValue(source, source.returned, returned)
                    else require(intrinsicOperands.size == retained.size && intrinsicOperands.withIndex().all { (slot, value) ->
                        value == MirValue.Parameter(slot)
                    }) { "erasure for '$name' changes the intrinsic entry arguments" }
                } else if (source is RuntimeQuotientCall) {
                    val returned = requireNotNull(function.returnExpression) { "erasure for '$name' changes the quotient worker return" }
                    checkQuotientWorker(source, returned) { throw IllegalArgumentException("erasure for '$name' $it") }
                } else if (source is RuntimeIndexedRecursor) {
                    val returned = requireNotNull(function.returnExpression) { "erasure for '$name' changes the indexed recursor return" }
                    checkIndexedRecursor(source, index, returned) { throw IllegalArgumentException("erasure for '$name' $it") }
                }
                drainEffects(::root)
            }
            require(sourceByIndex.keys == functions.keys) {
                "ordinary erasure has unbound candidate functions"
            }
            return CheckedPureBodies(functions, sourceByIndex, orderedRoots.toList(), layouts)
        }
    }
}
