package lymc.core

import java.lang.ref.WeakReference

internal interface TheoremCertificateSink {
    fun record(name: LName, proof: LymTerm)

    /** Restore the recorded certificates if the enclosing proof transaction is discarded. */
    fun checkpoint(): () -> Unit
}

/** The result of auditing theorem dependencies in a fresh kernel replay. */
class TheoremClosureReplay internal constructor(
    val certificateCount: Int,
    val opaqueTheorems: Set<LName>,
    val axioms: Set<LName>,
)

fun LymKernel.replayTheoremClosure(roots: List<LName>, certificate: (LName) -> LymTerm?): TheoremClosureReplay {
    val replay = TheoremReplay()
    val count = replay.check(this, roots, certificate)
    val axioms = roots.flatMapTo(linkedSetOf()) { checkNotNull(replay.axioms(it)) }
    return TheoremClosureReplay(count, java.util.Set.copyOf(replay.importedTheorems), java.util.Set.copyOf(axioms))
}

/** Replays through the same kernel check used for source declarations. */
internal class TheoremReplay {
    private data class Verified(val declaration: WeakReference<LDeclaration>, val axioms: Set<LName>)
    private val replayed = mutableMapOf<LName, MutableList<Verified>>()
    private val axiomsByName = mutableMapOf<LName, Set<LName>>()

    private val imported = linkedSetOf<LName>()
    /** Authenticated opaque hypotheses reached while following the audited proofs. */
    val importedTheorems: Set<LName> get() = imported

    fun axioms(name: LName): Set<LName>? = axiomsByName[name]

    fun hasReplayed(declaration: LDeclaration): Boolean =
        replayed[declaration.name]?.any { it.declaration.get() === declaration } == true

    fun check(kernel: LymKernel, names: Iterable<LName>, certificate: (LName) -> LymTerm?): Int {
        val active = mutableSetOf<LName>()
        val references = mutableMapOf<LName, Set<LName>>()
        val verifier = kernel.copy()
        var count = 0

        fun verify(name: LName): Set<LName> {
            val declaration = verifier.environment.lookup(name)
                ?: throw CoreKernelException("missing checked theorem '$name'")
            if (!declaration.kind.theorem) {
                throw CoreKernelException("expected a checked theorem '$name'")
            }
            val versions = replayed.getOrPut(name) { mutableListOf() }
            versions.removeAll { it.declaration.get() == null }
            versions.firstOrNull { it.declaration.get() === declaration }?.let {
                axiomsByName[name] = it.axioms
                return it.axioms
            }
            if (!active.add(name)) throw CoreKernelException("circular theorem dependency at '$name'")
            val pending = ArrayDeque(declaration.proofDependencies)
            // Set iteration can vary between JVMs. Visit siblings in name order
            // while still recording every certificate after its dependencies.
            if (pending.size > 1) pending.sortDescending()
            val visited = mutableSetOf<LName>()
            val axioms = linkedSetOf<LName>()
            while (pending.isNotEmpty()) {
                val dependencyName = pending.removeLast()
                if (!visited.add(dependencyName)) continue
                val dependency = verifier.environment.lookup(dependencyName)
                    ?: throw CoreKernelException("missing dependency '$dependencyName' of '$name'")
                if (dependency.kind.theorem) {
                    axioms.addAll(verify(dependencyName))
                } else {
                    if (dependency.kind == LDeclarationKind.TRUSTED_AXIOM) axioms.add(dependencyName)
                    pending.addAll(dependency.proofDependencies)
                    pending.addAll(references.getOrPut(dependencyName) { termDependencies(dependency.type, dependency.value) })
                }
            }
            if (declaration.kind.fromInterface) {
                imported += name
            } else {
                val proof = certificate(name) ?: throw CoreKernelException("missing certificate for '$name'")
                verifier.replayTheorem(declaration, proof)
                count++
            }
            active.remove(name)
            versions += Verified(WeakReference(declaration), axioms)
            axiomsByName[name] = axioms
            return axioms
        }

        for (name in names) verify(name)
        return count
    }
}
