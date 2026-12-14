package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.prop
import lymc.core.weaken
import lymc.signature.preludeName

internal val addressEqualSound = preludeName("lym.math.nat.compare.natEqualSound")
internal val positionUnique = LName("lym.program.semantics.positionUnique")
private val readPart = LName("lym.program.semantics.readPart")
internal val aliasPositionType = LName("lym.program.semantics.RefAt")
private val transport = preludeName("lym.core.transport")

/** Two reads can use different position witnesses even if their addresses
 * are equal. Abstract the position before transporting the address (or a
 * record selecting it), then instantiate it in the new fibre. */
internal class AliasObservation(
    private val kernel: LymKernel, private val scope: CoreContext, private val rank: CoreLevel,
    private val type: LymTerm, private val left: LymTerm, private val right: LymTerm,
) {
    private val reads = mutableListOf<Pair<LymTerm.App, LymTerm.App>>()
    private var budget = 32

    private fun collect(first: LymTerm, second: LymTerm) {
        if (budget-- <= 0 || first === second || first !is LymTerm.App || second !is LymTerm.App) return
        val (head, a) = first.constantApplication() ?: return
        val (other, b) = second.constantApplication() ?: return
        if (head != other || a.size != b.size) return
        if (head.name == readPart) {
            if (a.size == 7 && a[3] == b[3]) reads.add(first to second)
            return
        }
        for (i in a.indices) collect(a[i], b[i])
    }

    init { collect(left, right) }

    val applicable get() = reads.isNotEmpty()

    fun across(domain: LymTerm, inputLevel: CoreLevel, from: LymTerm, to: LymTerm, evidence: LymTerm): LymTerm? {
        for ((first, second) in reads) {
            val position = second.argument
            val read = right.abstractOccurrences(position) ?: continue
            if (read.abstractOccurrences(to.weaken(1)) == null) continue
            val at = kernel.whnf(scope, kernel.infer(scope, second.function)) as? LymTerm.Pi ?: continue
            val goal = CorePrelude.eqType(type.weaken(1), left.weaken(1), read, rank)
            val motive = LymTerm.Pi(at.domain, goal).abstractOccurrences(to) ?: continue
            val source = motive.instantiateArguments(listOf(from)) as? LymTerm.Pi ?: continue
            try {
                kernel.checkTerm(scope.extend(null, domain), motive, prop())
                val (family, arguments) = kernel.whnf(scope, source.domain).constantApplication() ?: continue
                if (family.name != aliasPositionType || arguments.size != 4 || family.levels.size != 2) continue
                kernel.checkTerm(scope, first.argument, source.domain)
                val initial = source.codomain.instantiateArguments(listOf(first.argument))
                if (!kernel.isTypeDefEq(scope, initial, CorePrelude.eqType(type, left, left, rank))) continue
                val equal = applyConstant(positionUnique, listOf(family.levels.last()), arguments.map { it.weaken(1) } +
                    listOf(first.argument.weaken(1), bound(0)))
                val universe = (kernel.whnf(scope, kernel.infer(scope, source.domain)) as LymTerm.Sort).level
                val prove = applyConstant(transport, listOf(universe, level(0)), listOf(source.domain.weaken(1),
                    LymTerm.Lam(source.domain, source.codomain).weaken(1), first.argument.weaken(1), bound(0), equal,
                    CorePrelude.eqRefl(type, left, rank).weaken(1)))
                val moved = applyConstant(transport, listOf(inputLevel, level(0)), listOf(domain, LymTerm.Lam(domain, motive),
                    from, to, evidence, LymTerm.Lam(source.domain, prove)))
                val proof = LymTerm.App(moved, position)
                kernel.checkTerm(scope, proof, CorePrelude.eqType(type, left, right, rank))
                return proof
            } catch (failure: CoreKernelException) {
                if (failure.missingDeclaration != null) throw failure
            }
        }
        return null
    }
}
