import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.LName
import lymc.core.lccDefinition
import lymc.core.prop
import lymc.core.type

private val universe = type(0)
private val idType = LymTerm.Lam(universe, LymTerm.BVar(0))
private fun alias(index: Int) = LymTerm.Const(LName("D" + index))
private fun checkedAliases(): LymKernel {
    val kernel = LymKernel.create()
    for (i in 0..128) {
        val value = if (i == 0) prop() else alias(i - 1)
        kernel.checkDeclaration(lccDefinition("D" + i, universe, value))
    }
    return kernel
}
private fun beta(depth: Int, seed: LymTerm): LymTerm {
    var term = seed
    repeat(depth) { term = LymTerm.App(idType, term) }
    return term
}
private fun input(kind: String, depth: Int, variant: Int, bad: Boolean = false): LymTerm {
    if (kind == "whnf") return beta(depth, prop())
    if (kind == "aliases") {
        val arg = if (bad) universe else LymTerm.BVar(0)
        return LymTerm.Lam(alias(depth - 1), LymTerm.App(LymTerm.Lam(prop(), LymTerm.BVar(0)), arg))
    }
    if (kind == "binders") {
        var term: LymTerm = LymTerm.BVar(variant % depth)
        for (i in depth - 1 downTo 0) term = LymTerm.Lam(LymTerm.BVar(i), term)
        return LymTerm.Lam(universe, term)
    }
    val arg = if (bad) universe else LymTerm.BVar(0)
    val app = LymTerm.App(LymTerm.Lam(beta(depth, LymTerm.BVar(1)), LymTerm.BVar(0)), arg)
    return LymTerm.Lam(universe, LymTerm.Lam(LymTerm.BVar(0), app))
}
private fun query(base: LymKernel, kind: String, e: LymTerm): Boolean {
    val kernel = base.copy()
    return when (kind) {
        "whnf" -> kernel.whnf(CoreContext.empty, e) == prop()
        else -> kernel.infer(CoreContext.empty, e) is LymTerm.Pi
    }
}
fun main() {
    val count = 128
    val empty = LymKernel.create()
    val aliases = checkedAliases()
    for (kind in listOf("binders", "conversion", "whnf", "aliases")) {
        val env = if (kind == "aliases") aliases else empty
        for (depth in listOf(16, 64, 128)) {
            val terms = List(count) { input(kind, depth, it) }
            if (kind == "conversion" || kind == "aliases") {
                val rejected = try { query(env, kind, input(kind, depth, 0, bad = true)); false }
                    catch (_: CoreKernelException) { true }
                check(rejected) { "invalid conversion accepted" }
            }
            for (round in 0 until 15) {
                val start = System.nanoTime()
                for (i in 0 until count) check(query(env, kind, terms[(i + round) % count]))
                val nanos = System.nanoTime() - start
                if (round >= 8) println("$kind,$depth,$round,$count,$nanos")
            }
        }
    }
}
