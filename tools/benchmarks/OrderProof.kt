import lymc.core.*

private val n = LymTerm.Const(LName("Fixture.N"))
private val z = LymTerm.Const(LName("Fixture.N.zero"))
private val succ = LymTerm.Const(LName("Fixture.N.succ"))
private val le = LymTerm.Const(LName("Fixture.Le"))
private val base = LymTerm.Const(LName("Fixture.Le.base"))
private val step = LymTerm.Const(LName("Fixture.Le.step"))
private val rec = LymTerm.Const(LName("Fixture.N.rec"), listOf(CoreLevel.Fixed(0)))
private fun LymTerm.apply(argument: LymTerm): LymTerm = LymTerm.App(this, argument)
private fun LymTerm.applyAll(vararg arguments: LymTerm): LymTerm = arguments.fold(this, LymTerm::App)
private fun below(a: LymTerm, b: LymTerm) = le.apply(a).apply(b)

private fun context(): LymKernel = LymKernel.create().also { k ->
    k.checkInductive(lccInductive("Fixture.N", type(0)) {
        constructor("Fixture.N.zero", n)
        constructor("Fixture.N.succ", lccTerm { pi("n", n) { n } })
    })
    k.checkInductive(lccInductive("Fixture.Le", lccTerm { pi("x", n) { pi("y", n) { prop() } } }) {
        constructor("Fixture.Le.base", lccTerm { pi("y", n) { below(z, "y".v) } })
        constructor("Fixture.Le.step", lccTerm {
            pi("x", n) { pi("y", n) { pi("h", below("x".v, "y".v)) { below(succ.apply("x".v), succ.apply("y".v)) } } }
        })
    })
}
private fun shifted(term: LymTerm, distance: Int): LymTerm {
    var result = term
    repeat(distance) { result = succ.apply(result) }
    return result
}
private fun goal(distance: Int) = lccTerm { pi("x", n) { below("x".v, shifted("x".v, distance)) } }
private enum class Case { VALID, BAD_BASE, BAD_STEP }
private fun proof(case: Case, distance: Int = 0): LymTerm = lccTerm {
    lam("x", n) {
        val motive = lam("k", n) { below("k".v, shifted("k".v, distance)) }
        val origin = base.apply(if (case == Case.BAD_BASE) succ.apply(z) else shifted(z, distance))
        val induction = lam("k", n) {
            lam("ih", below("k".v, shifted("k".v, distance))) {
                if (case == Case.BAD_STEP) base.apply(succ.apply("k".v)) else step.applyAll("k".v, shifted("k".v, distance), "ih".v)
            }
        }
        rec.applyAll(motive, origin, induction, "x".v)
    }
}
private fun register(k: LymKernel, name: LName, goal: LymTerm, body: LymTerm): Boolean =
    k.checkTheorem(name, goal, body).environment.lookup(name)?.kind == LDeclarationKind.CHECKED_THEOREM

fun main(args: Array<String>) {
    val k = context()
    val good = proof(Case.VALID)
    check(register(k.copy(), LName("Fixture.reflexive"), goal(0), good))
    println("VALID registered")
    for (variant in listOf(Case.BAD_BASE, Case.BAD_STEP)) {
        try {
            register(k.copy(), LName("Fixture.rejected"), goal(0), proof(variant))
            error("$variant unexpectedly accepted")
        } catch (e: CoreKernelException) {
            check(e.message.orEmpty().contains("type mismatch")) { "unexpected rejection: ${e.message}" }
            println("$variant rejected: ${e.message}")
        }
    }
    if (args.contentEquals(arrayOf("validate"))) return
    require(args.contentEquals(arrayOf("measure")))
    val names = List(128) { LName("Fixture.batch$it") }
    val sameTheorem = goal(0) to good
    for (kind in listOf("shared", "varied")) {
        val theorems = List(names.size) { i ->
            val distance = i % 8
            if (kind == "shared") sameTheorem else goal(distance) to proof(Case.VALID, distance)
        }
        for (round in 0 until 15) {
            val batchKernel = k.copy()
            val start = System.nanoTime()
            for (i in names.indices) {
                val j = (i + round) % names.size
                val (type, body) = theorems[j]
                check(register(batchKernel, names[j], type, body))
            }
            val elapsed = System.nanoTime() - start
            if (round >= 8) println("sample,$kind,$round,${names.size},$elapsed")
        }
    }
}
