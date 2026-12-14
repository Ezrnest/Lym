package lymc.sir

import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CoreLiteral
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken
import lymc.signature.NominalFieldName

/** Core indices for the heap telescope of a callback. Receivers are Core operands so
 * weakening, specialization, capture conversion and replay all preserve identity. */
object CallbackHeapContract {
    val state = LName("lym.program.computation.CallbackState")
    val field = LName("lym.program.computation.CallbackField")
    val fact = LName("lym.program.computation.CallbackFact")
    private val entry = LymTerm.Const(CorePrelude.BOOL.child("true"))
    private val exit = LymTerm.Const(CorePrelude.BOOL.child("false"))

    fun withPost(bound: LymTerm, clause: LymTerm): LymTerm =
        LymTerm.App(LymTerm.App(LymTerm.Const(state), bound), clause)

    fun observe(
        universe: CoreLevel, domain: LymTerm, receiver: LymTerm, key: NominalFieldName, phase: SirHeapPhase,
        valueType: LymTerm, tail: LymTerm,
    ): LymTerm = listOf(domain, receiver, CorePrelude.textLiteral(key.owner.value), CorePrelude.textLiteral(key.spelling),
        if (phase == SirHeapPhase.ENTRY) entry else exit, LymTerm.Pi(valueType, tail))
        .fold(LymTerm.Const(field, listOf(universe)) as LymTerm, LymTerm::App)

    internal fun decode(goal: LymTerm, prefix: List<LymTerm>, arguments: Int, proofs: Int): SirHeapPost {
        fun reject(): Nothing = throw CoreKernelException("invalid callback heap observation telescope")
        fun text(term: LymTerm): String = ((term as? LymTerm.Literal)?.value as? CoreLiteral.TextValue)?.value ?: reject()
        val observations = mutableListOf<SirHeapObservation>()
        val operands = prefix.map { it.weaken(arguments + proofs + 1) } +
            (arguments - 1 downTo 0).map { bound(it + proofs + 1) }
        var rest = goal
        while (true) {
            val layer = rest as? LymTerm.App ?: reject()
            if (layer.function == LymTerm.Const(fact)) {
                if (observations.isEmpty()) reject()
                return SirHeapPost(observations, layer.argument)
            }
            val items = ArrayDeque<LymTerm>()
            var head = rest
            repeat(6) {
                val application = head as? LymTerm.App ?: reject()
                items.addFirst(application.argument)
                head = application.function
            }
            if ((head as? LymTerm.Const)?.name != field) reject()
            val phase = when (items[4]) {
                entry -> SirHeapPhase.ENTRY
                exit -> SirHeapPhase.EXIT
                else -> reject()
            }
            val at = observations.size
            val receiver = if (items[1] == bound(at) && phase == SirHeapPhase.EXIT) SirHeapReceiver.Result else {
                val index = operands.indexOfFirst { it.weaken(at) == items[1] }
                if (index < 0) throw CoreKernelException("callback observation needs an actual captured or supplied receiver")
                SirHeapReceiver.Parameter(index)
            }
            val key = NominalFieldName(LName(text(items[2])), text(items[3]))
            observations.add(SirHeapObservation(phase, receiver, SirHeapProjection.Field(key)))
            rest = (items[5] as? LymTerm.Pi)?.codomain ?: reject()
        }
    }
}
