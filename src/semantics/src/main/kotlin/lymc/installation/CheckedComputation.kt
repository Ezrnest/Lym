package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.normalize
import lymc.core.weaken

private val computationFamily = LName("lym.program.computation.Computation")
private val heapFamily = LName("lym.program.computation.HeapOp")
private val context = CoreContext.empty

/** A closed member of the installed Core Computation family with typed operational operands. */
class CheckedComputation internal constructor(
    internal val scope: ComputationScope,
    val term: LymTerm,
    val resultType: LymTerm,
) {
    val errorType: LymTerm get() = scope.errorType

    fun step(): ComputationStep = scope.step(this)

    fun heap(initial: LymTerm): CheckedHeap = scope.heap.open(initial)

    fun runProof(before: CheckedHeap, machine: LymTerm): ComputationExecution = scope.runProof(this, before, machine)

    internal companion object {
        fun open(
            name: LName, levels: List<CoreLevel>, arguments: List<LymTerm>, publication: LymKernel,
            implementation: LymKernel, visibleNames: Set<LName>,
        ): CheckedComputation {
            val opened = openComputationDefinition(name, levels, arguments, publication, implementation, visibleNames, computationFamily)
            return CheckedComputation(opened.scope, opened.term, opened.result)
        }
    }
}

internal class OpenComputationDefinition(val scope: ComputationScope, val term: LymTerm, val result: LymTerm)

internal fun openComputationDefinition(
    name: LName, levels: List<CoreLevel>, arguments: List<LymTerm>, publication: LymKernel,
    implementation: LymKernel, visibleNames: Set<LName>, family: LName,
): OpenComputationDefinition {
    val checker = publication.copy()
    val definition = checker.environment.lookup(name)
    if (definition == null || implementation.environment.lookup(name)?.value == null) {
        throw CoreKernelException("computation '$name' needs a checked definition")
    }
    if (levels.size != definition.universeParameters.size || levels.any { it.maxParameterId >= 0 }) {
        throw CoreKernelException("computation '$name' needs closed universe arguments")
    }
    for (argument in arguments) checkInput(name, argument, visibleNames)
    val callee: LymTerm = LymTerm.Const(name, levels.map(CoreLevel::normalize))
    val term = arguments.fold(callee, LymTerm::App)
    val type = checker.whnf(context, checker.infer(context, term)).constantApplication()
    if (type?.first?.name != family || type.second.size != 3) {
        throw CoreKernelException("entry '$name' must return a closed ${family.value.substringAfterLast('.')}")
    }
    val (world, failure, result) = type.second
    val scope = ComputationScope(implementation.copy(), name, type.first.levels, world, failure, visibleNames)
    return OpenComputationDefinition(scope, term, result)
}

class CheckedComputationValue internal constructor(
    internal val scope: ComputationScope, val term: LymTerm, internal val type: LymTerm,
)

class CheckedContinuation internal constructor(
    internal val scope: ComputationScope,
    internal val function: LymTerm,
    val inputType: LymTerm,
    private val resultType: LymTerm,
) {
    fun resume(value: CheckedComputationValue): CheckedComputation {
        require(value.scope === scope) { "continuation reply belongs to another computation" }
        if (value.type !== inputType && !scope.kernel.isTypeDefEq(context, value.type, inputType)) {
            scope.kernel.checkTerm(context, value.term, inputType)
        }
        return CheckedComputation(scope, LymTerm.App(function, value.term), resultType)
    }

    internal fun reply(term: LymTerm): CheckedComputation {
        scope.checkReply(term, inputType)
        return resume(CheckedComputationValue(scope, term, inputType))
    }
}

sealed interface ComputationStep {
    data class Done(val value: CheckedComputationValue) : ComputationStep
    data class Raise(val error: CheckedComputationValue) : ComputationStep
    data class Bind(val first: CheckedComputation, val next: CheckedContinuation) : ComputationStep
    data class Handle(val first: CheckedComputation, val handler: CheckedContinuation) : ComputationStep
    class Invoke internal constructor(
        internal val computation: CheckedComputation,
        val argumentType: LymTerm,
        val resultFamily: LymTerm,
        val callee: LymTerm,
        val argument: LymTerm,
    ) : ComputationStep
    class Perform internal constructor(val request: HeapRequest, internal val next: CheckedContinuation) : ComputationStep {
        /** Check reply visibility and type. Only a separate heap witness can establish its semantic validity. */
        fun reply(term: LymTerm): CheckedComputation = next.reply(term)

        fun stepHeap(before: CheckedHeap): CheckedHeapStep = next.scope.heap.step(request, before, next)
    }
}

sealed interface HeapRequest {
    val term: LymTerm
    val replyType: LymTerm

    @ConsistentCopyVisibility
    data class Read internal constructor(
        override val term: LymTerm, override val replyType: LymTerm, val cellType: LymTerm, val reference: LymTerm,
    ) : HeapRequest

    @ConsistentCopyVisibility
    data class Write internal constructor(
        override val term: LymTerm, override val replyType: LymTerm, val cellType: LymTerm,
        val reference: LymTerm, val value: LymTerm,
    ) : HeapRequest

    @ConsistentCopyVisibility
    data class Inspect internal constructor(
        override val term: LymTerm, override val replyType: LymTerm, val cellType: LymTerm,
        val reference: LymTerm, val projection: LymTerm,
    ) : HeapRequest

    @ConsistentCopyVisibility
    data class Update internal constructor(
        override val term: LymTerm, override val replyType: LymTerm, val cellType: LymTerm, val partType: LymTerm,
        val reference: LymTerm, val projection: LymTerm, val value: LymTerm,
    ) : HeapRequest

    @ConsistentCopyVisibility
    data class Allocate internal constructor(
        override val term: LymTerm, override val replyType: LymTerm, val cellType: LymTerm,
        val origin: LymTerm, val value: LymTerm,
    ) : HeapRequest

    @ConsistentCopyVisibility
    data class ReadField internal constructor(
        override val term: LymTerm, override val replyType: LymTerm, val fieldType: LymTerm,
        val receiver: LymTerm, val key: LymTerm,
    ) : HeapRequest

    @ConsistentCopyVisibility
    data class WriteField internal constructor(
        override val term: LymTerm, override val replyType: LymTerm, val fieldType: LymTerm,
        val receiver: LymTerm, val key: LymTerm, val value: LymTerm,
    ) : HeapRequest

    @ConsistentCopyVisibility
    data class View internal constructor(
        override val term: LymTerm, override val replyType: LymTerm, val metadataType: LymTerm,
        val source: LymTerm, val reference: LymTerm, val sourceName: LymTerm, val targetName: LymTerm,
    ) : HeapRequest

    @ConsistentCopyVisibility
    data class SelectVirtual internal constructor(
        override val term: LymTerm, override val replyType: LymTerm, val receiver: LymTerm, val key: LymTerm,
    ) : HeapRequest

    @ConsistentCopyVisibility
    data class Create internal constructor(
        override val term: LymTerm, override val replyType: LymTerm, val site: LymTerm, val capture: LymTerm,
    ) : HeapRequest

    @ConsistentCopyVisibility
    data class InstallGroup internal constructor(
        override val term: LymTerm, override val replyType: LymTerm, val batch: LymTerm,
    ) : HeapRequest
}

internal class ComputationScope(
    val kernel: LymKernel,
    private val entry: LName,
    private val levels: List<CoreLevel>,
    val system: LymTerm,
    val errorType: LymTerm,
    private val visibleNames: Set<LName>,
) {
    val rank: CoreLevel get() = levels.single()
    val heap by lazy { HeapOperations(this, kernel, entry, levels, system, visibleNames) }

    fun runProof(initial: CheckedComputation, before: CheckedHeap, machine: LymTerm): ComputationExecution {
        require(before.scope === this) { "initial heap belongs to another checked computation" }
        checkInput(entry, machine, visibleNames)
        return ComputationExecution(initial, before.state(), ComputationMachine.heap(this, machine))
    }

    fun checkInput(term: LymTerm) = checkInput(entry, term, visibleNames)

    fun step(computation: CheckedComputation): ComputationStep {
        val (head, arguments) = constructor(computation.term, computationFamily)
        val result = computation.resultType
        val whole = type(result)
        fun checkResult(resultIndex: Int, expectedCount: Int) {
            requireArity(head.name, arguments, expectedCount)
            if (!kernel.isTypeDefEq(context, arguments[resultIndex], result)) reject("constructor changes the result type")
        }
        return when (head.name) {
            computationFamily.child("done") -> {
                checkResult(2, 4)
                ComputationStep.Done(value(arguments[3], result))
            }
            computationFamily.child("raise") -> {
                checkResult(2, 4)
                ComputationStep.Raise(value(arguments[3], errorType))
            }
            computationFamily.child("bind") -> {
                checkResult(3, 6)
                ComputationStep.Bind(computation(arguments[4], arguments[2]),
                    continuation(arguments[5], arguments[2], whole, result))
            }
            computationFamily.child("handle") -> {
                checkResult(2, 5)
                ComputationStep.Handle(computation(arguments[3], result),
                    continuation(arguments[4], errorType, whole, result))
            }
            computationFamily.child("perform") -> {
                checkResult(3, 6)
                val replyType = arguments[2]
                ComputationStep.Perform(request(arguments[4], replyType),
                    continuation(arguments[5], replyType, whole, result))
            }
            computationFamily.child("invoke") -> {
                requireArity(head.name, arguments, 6)
                val family = arguments[3]
                val argument = arguments[5]
                if (!kernel.isTypeDefEq(context, LymTerm.App(family, argument), result)) {
                    reject("invocation changes the dependent result type")
                }
                ComputationStep.Invoke(computation, arguments[2], family, arguments[4], argument)
            }
            else -> reject("reference observation does not yet support '${head.name}'")
        }
    }

    fun computation(term: LymTerm, result: LymTerm): CheckedComputation {
        kernel.checkTerm(context, term, type(result))
        return CheckedComputation(this, term, result)
    }

    fun checkReply(term: LymTerm, type: LymTerm) {
        checkInput(entry, term, visibleNames)
        kernel.checkTerm(context, term, type)
    }

    fun withReflexiveArgument(function: LymTerm, mismatch: String): LymTerm.App {
        val type = kernel.whnf(context, kernel.infer(context, function)) as? LymTerm.Pi
            ?: reject("expected a checked equality premise")
        return LymTerm.App(function, reflexiveEvidence(type.domain, mismatch))
    }

    fun reflexiveEvidence(proposition: LymTerm, mismatch: String): LymTerm {
        val equality = kernel.whnf(context, proposition).constantApplication()
        if (equality?.first?.name != CorePrelude.EQ || equality.second.size != 3) reject("expected a checked equality premise")
        val (operandType, left, right) = equality.second
        if (!kernel.isDefEq(context, operandType, left, right)) reject(mismatch)
        return CorePrelude.eqRefl(operandType, left, equality.first.levels.single())
    }

    fun field(term: LymTerm, family: LName, name: String): LymTerm {
        val record = record(family)
        val slot = record.fieldNames.indexOf(name)
        val shape = kernel.whnf(context, term).constantApplication()
        if (slot < 0 || shape?.first?.name != record.constructorName ||
            shape.second.size != record.parameterCount + record.fieldCount) {
            reject("no checked '$name' field in '$family'")
        }
        return shape.second[record.parameterCount + slot]
    }

    fun record(family: LName): LRecordClass =
        kernel.environment.lookupInductive(family) as? LRecordClass ?: reject("missing checked record '$family'")

    private fun value(term: LymTerm, type: LymTerm): CheckedComputationValue =
        CheckedComputationValue(this, kernel.normalize(context, type, term), type)

    private fun continuation(term: LymTerm, input: LymTerm, output: LymTerm, result: LymTerm): CheckedContinuation {
        kernel.checkTerm(context, term, LymTerm.Pi(input, output.weaken(1)))
        return CheckedContinuation(this, term, input, result)
    }

    private fun type(result: LymTerm): LymTerm =
        listOf(system, errorType, result).fold(LymTerm.Const(computationFamily, levels) as LymTerm, LymTerm::App)

    private fun request(term: LymTerm, replyType: LymTerm): HeapRequest {
        val type = LymTerm.App(LymTerm.App(LymTerm.Const(heapFamily, levels), system), replyType)
        kernel.checkTerm(context, term, type)
        val (head, arguments) = constructor(term, heapFamily)
        return when (head.name) {
            heapFamily.child("read") -> {
                requireArity(head.name, arguments, 3)
                HeapRequest.Read(term, replyType, arguments[1], arguments[2])
            }
            heapFamily.child("write") -> {
                requireArity(head.name, arguments, 4)
                HeapRequest.Write(term, replyType, arguments[1], arguments[2], arguments[3])
            }
            heapFamily.child("inspect") -> {
                requireArity(head.name, arguments, 5)
                HeapRequest.Inspect(term, replyType, arguments[1], arguments[3], arguments[4])
            }
            heapFamily.child("update") -> {
                requireArity(head.name, arguments, 6)
                HeapRequest.Update(term, replyType, arguments[1], arguments[2], arguments[3], arguments[4], arguments[5])
            }
            heapFamily.child("allocate") -> {
                requireArity(head.name, arguments, 4)
                HeapRequest.Allocate(term, replyType, arguments[1], arguments[2], arguments[3])
            }
            heapFamily.child("readField") -> {
                requireArity(head.name, arguments, 4)
                HeapRequest.ReadField(term, replyType, arguments[1], arguments[2], arguments[3])
            }
            heapFamily.child("writeField") -> {
                requireArity(head.name, arguments, 5)
                HeapRequest.WriteField(term, replyType, arguments[1], arguments[2], arguments[3], arguments[4])
            }
            heapFamily.child("view") -> {
                requireArity(head.name, arguments, 6)
                HeapRequest.View(term, replyType, arguments[1], arguments[2], arguments[3], arguments[4], arguments[5])
            }
            heapFamily.child("selectVirtual") -> {
                requireArity(head.name, arguments, 4)
                HeapRequest.SelectVirtual(term, replyType, arguments[2], arguments[3])
            }
            heapFamily.child("create") -> {
                requireArity(head.name, arguments, 6)
                HeapRequest.Create(term, replyType, arguments[4], arguments[5])
            }
            heapFamily.child("installGroup") -> {
                requireArity(head.name, arguments, 2)
                HeapRequest.InstallGroup(term, replyType, kernel.whnf(context, arguments[1]))
            }
            else -> reject("reference observation does not yet support '${head.name}'")
        }
    }

    private fun constructor(term: LymTerm, family: LName): Pair<LymTerm.Const, List<LymTerm>> {
        val application = kernel.whnf(context, term).constantApplication()
            ?: reject("expected a concrete '$family' constructor")
        val declared = kernel.environment.lookupInductive(family)?.constructors.orEmpty()
        if (declared.none { it.name == application.first.name }) reject("expected a checked '$family' constructor")
        return application
    }

    private fun requireArity(name: LName, arguments: List<LymTerm>, arity: Int) {
        if (arguments.size != arity) reject("unexpected checked constructor signature for '$name'")
    }

    private fun reject(detail: String): Nothing = throw CoreKernelException("computation '$entry': $detail")
}
