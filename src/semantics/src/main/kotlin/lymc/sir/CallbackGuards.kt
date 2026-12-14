package lymc.sir

import lymc.core.CoreKernelException
import lymc.core.CoreLiteral
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.signature.NominalFieldName
import lymc.signature.RuntimeDecisionArgument
import lymc.signature.RuntimeRequirement
import lymc.signature.RuntimeRequirementArgument
import lymc.signature.RuntimeRequirementFailure

/** The declared checker is a term of Decidable<P> in the handle index. Open it
 * under the public inputs and preceding proofs, without running a new search
 * for a decision in the importing module. */
object CallbackGuards {
    val input = LName("lym.program.computation.CallbackInput")
    val family = LName("lym.program.computation.CallbackCheck")
    val decision = LName("lym.program.computation.CallbackDecision")
    val failure = LName("lym.program.computation.CallbackFailure")
    val argument = LName("lym.program.computation.CallbackArgument")
    val text = LName("lym.program.computation.CallbackText")
    val end = LymTerm.Const(LName("lym.core.True"))

    private fun reject(): Nothing = throw CoreKernelException("invalid callback decision or failure in the public precondition")

    private fun application(term: LymTerm): Pair<LymTerm.Const, List<LymTerm>> {
        val arguments = ArrayDeque<LymTerm>()
        var head = term
        while (head is LymTerm.App) {
            arguments.addFirst(head.argument)
            head = head.function
        }
        return (head as? LymTerm.Const ?: reject()) to arguments
    }

    private fun LymTerm.layer(name: LName, size: Int): List<LymTerm> {
        val (head, arguments) = application(this)
        if (head.name != name || arguments.size != size) reject()
        return arguments
    }

    fun withInputs(index: LymTerm, observations: List<EffectEntryObservation>): LymTerm =
        observations.foldRight(index) { observation, body ->
            val field = (observation.projection as SirHeapProjection.Field).field
            listOf(body, CorePrelude.natLiteral(observation.parameter.toBigInteger()), CorePrelude.textLiteral(field.owner.value),
                CorePrelude.textLiteral(field.spelling)).fold(LymTerm.Const(input) as LymTerm, LymTerm::App)
        }

    internal class Inputs(val body: LymTerm, val paths: List<EffectEntryPath>)

    internal fun inputs(index: LymTerm): Inputs {
        var rest = index
        val paths = mutableListOf<EffectEntryPath>()
        fun text(term: LymTerm): String = ((term as? LymTerm.Literal)?.value as? CoreLiteral.TextValue)?.value ?: reject()
        while (rest is LymTerm.App) {
            var root: LymTerm = rest
            while (root is LymTerm.App) root = root.function
            if ((root as? LymTerm.Const)?.name != input) break
            val (head, args) = application(rest)
            if (args.size != 4 || head.levels.isNotEmpty()) reject()
            val position = ((args[1] as? LymTerm.Literal)?.value as? CoreLiteral.NatValue)?.value ?: reject()
            if (position.bitLength() > 31) reject()
            val field = NominalFieldName(LName(text(args[2])), text(args[3]))
            paths.add(EffectEntryPath(position.toInt(), SirHeapProjection.Field(field)))
            rest = args.first()
        }
        if (paths.distinct().size != paths.size) reject()
        return Inputs(rest, paths)
    }

    internal fun split(term: LymTerm): Pair<LymTerm, LymTerm>? {
        val checked = term as? LymTerm.App ?: return null
        val inner = checked.function as? LymTerm.App ?: return null
        if (inner.function != LymTerm.Const(family)) return null
        return inner.argument to checked.argument
    }

    internal fun open(
        index: LymTerm, parameters: List<LymTerm>, requirements: List<EffectRequirement>, valueCount: Int,
    ): List<EffectRequirement> {
        if (split(index) == null) return requirements
        val result = requirements.toMutableList()
        var last = -1
        var current = index
        while (true) {
            val (next, declaration) = split(current) ?: break
            var body = declaration
            for (type in parameters) {
                val pi = body as? LymTerm.Pi ?: reject()
                if (pi.domain != type) reject()
                body = pi.codomain
            }
            var ordinal = 0
            while (body is LymTerm.Pi) {
                if (body.domain != requirements.getOrNull(ordinal)?.proposition) reject()
                body = body.codomain
                ordinal++
            }
            if (ordinal <= last || ordinal >= result.size) reject()
            val (proposition, applied, count, error) = body.layer(decision, 4)
            if (requirements[ordinal].proposition != proposition) reject()
            val (head, actuals) = application(applied)
            val erased = ((count as? LymTerm.Literal)?.value as? CoreLiteral.NatValue)?.value ?: reject()
            if (erased.bitLength() > 31 || erased.toInt() !in 0..actuals.size) reject()
            fun position(value: LymTerm.BVar): Int = (parameters.size + ordinal - 1 - value.index)
                .takeIf { it in parameters.indices } ?: reject()
            fun operand(input: LymTerm): RuntimeDecisionArgument {
                if (runtimeRequirementLiteralShape(input)) return RuntimeDecisionArgument.Literal(input)
                val fields = ArrayDeque<LName>()
                var root = input
                while (root !is LymTerm.BVar) {
                    val (projection, terms) = application(root)
                    fields.addFirst(projection.name)
                    root = terms.lastOrNull() ?: reject()
                }
                val parameter = position(root)
                return if (parameter < valueCount) RuntimeDecisionArgument.Parameter(parameter, fields.toList())
                else RuntimeDecisionArgument.Observation(parameter - valueCount, fields.toList())
            }
            val (owner, payload) = error.layer(failure, 2)
            if (owner !is LymTerm.Const || owner.levels.isNotEmpty()) reject()
            val arguments = mutableListOf<RuntimeRequirementArgument>()
            var tail = payload
            while (tail != end) {
                val (kind, values) = application(tail)
                arguments.add(when (kind.name) {
                    argument -> {
                        if (values.size != 3) reject()
                        val value = values[1]
                        if (value is LymTerm.BVar) RuntimeRequirementArgument.Parameter(position(value).takeIf { it < valueCount } ?: reject())
                        else RuntimeRequirementArgument.Literal(value)
                    }
                    text -> {
                        if (values.size != 2) reject()
                        val literal = (values.first() as? LymTerm.Literal)?.value as? CoreLiteral.TextValue ?: reject()
                        RuntimeRequirementArgument.SourceText(literal.value)
                    }
                    else -> reject()
                })
                tail = values.last()
            }
            val runtime = RuntimeRequirement(head.name.value, actuals.drop(erased.toInt()).map(::operand),
                RuntimeRequirementFailure(owner.name.value, arguments), head.levels, actuals.take(erased.toInt()))
            result[ordinal] = result[ordinal].copy(runtime = runtime)
            last = ordinal
            current = next
        }
        return result
    }

    // The installation and correspondence checks verify that the literal
    // has a runtime representation and that every projection is authentic.
    private fun runtimeRequirementLiteralShape(term: LymTerm) = term.maxLooseBVarIndex < 0
}
