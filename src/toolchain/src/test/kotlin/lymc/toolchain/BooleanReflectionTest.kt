package lymc.toolchain

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class BooleanReflectionTest {
    @TempDir lateinit var root: Path

    @Test fun closedBooleanBranchesDoNotCaptureLaterEvidenceOrDependentValues() {
        val source = root.resolve("comparison").createDirectories().resolve("Closed.lymx")
        val text = """
            package comparison
            import lym.core.*
            public inductive class Box<b: Bool>(value: Bool, proof: value == b): Type
            public fun flip(b: Bool): Bool #transparent = !b
            public fun ordinary(b: Bool, x: Box<b>): Bool #transparent = if (b) false else true
            public theorem stable(b: Bool, h: b == true): flip(b) == !b by proof { @exact(refl) }
            public theorem same(b: Bool, x: Box<b>): ordinary(b, x) == flip(b) by proof { @exact(refl) }
        """.trimIndent()
        CompilationSession().use { session ->
            source.writeText(text)
            session.check(listOf(source), listOf(root))
            source.writeText(text.replace("if (b) false else true", "if (b) true else false"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
            assertContains(failure.message.orEmpty(), "type mismatch")
        }
    }

    @Test fun nestedGuardsRefineEvidenceContainingAnEvaluatedLocal() {
        val source = root.resolve("comparison").createDirectories().resolve("Nested.lymx")
        source.writeText("""
            package comparison
            import lym.core.*
            import lym.logic.bool.*
            import lym.math.nat.compare.natEqual
            import lym.math.nat.order.natLeBool

            private fun high(x: Nat): Bool #transparent = boolNot(natLeBool(x, 10))
            public fun checkPair(left: Nat, right: Nat): Bool {
                val first = high(left)
                val second = high(right)
                if (natEqual(left, right)) false
                else if (boolXor(first, second)) {
                    if (if (natEqual(if (first) left else right, 11))
                        natEqual(if (first) right else left, 0) else false) true
                    else if (first) false else true
                } else false
            }
        """.trimIndent())
        CompilationSession().use { it.check(listOf(source), listOf(root)) }
    }

    @Test fun unrelatedRecursiveFlagsDoNotPreventReusingTheActualComparison() {
        val source = root.resolve("comparison").createDirectories().resolve("Guard.lymx")
        val definitions = """
            package comparison
            import lym.core.*
            import lym.math.nat.compare.natEqual

            private fun descend(n: Nat): Bool #transparent = when (n) {
                case Zero => false
                case Succ(k) => descend(k)
            }
            private fun needsSame(x: Nat, y: Nat): Bool #requires static { same: x == y } = true
            public fun check(x: Nat, y: Nat): Bool {
                val match = natEqual(x, y)
                if (descend(1000000000)) true
                else if (match) needsSame(x, y) else false
            }
        """.trimIndent()
        CompilationSession().use { session ->
            source.writeText(definitions)
            session.check(listOf(source), listOf(root))
            source.writeText(definitions.replace("if (match)", "if (natEqual(x, 0))"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
            assertContains(failure.message.orEmpty(), "missing static evidence for precondition 'same'")
        }
    }

    @Test fun comparisonEvidenceAppliesToTheTwoComparedValues() {
        val source = root.resolve("comparison").createDirectories().resolve("Guard.lym")
        val definitions = """
            package comparison
            import lym.core.*
            import lym.logic.Not
            import lym.math.nat.compare.natEqual
            import lym.math.nat.order.natLe
            import lym.math.nat.order.natLeBool

            fun same<A>(x: A, y: A): Bool #total #requires static { equal: x == y } = true
            fun apart<A>(x: A, y: A): Bool #total #requires static { unequal: Not<x == y> } = false
            fun ordered(x: Nat, y: Nat): Bool #total #requires static { le: natLe(x, y) } = true
            fun unordered(x: Nat, y: Nat): Bool #total #requires static { noLe: Not<natLe(x, y)> } = false

            public fun natural(x: Nat, y: Nat): Bool #total =
                if (x == y) same(x, y) else apart(x, y)
            public fun bounds(x: Nat, y: Nat): Bool #total {
                val accepted = x <= y
                return if (accepted) ordered(x, y) else unordered(x, y)
            }
            public fun size(x: Size, y: Size): Bool #total =
                if (x == y) same(x, y) else apart(x, y)
            public fun floating(x: Float64, y: Float64): Bool #total {
                val equal = x == y
                return if (equal) same(x, y) else apart(x, y)
            }
        """.trimIndent()
        CompilationSession().use { session ->
            source.writeText(definitions)
            session.check(listOf(source), listOf(root))
            for (guard in listOf("x == z", "float64NumericEqual(x, y)")) {
                source.writeText(definitions + "\n" + """
                    public fun invalid(x: Float64, y: Float64, z: Float64): Bool #total =
                        if ($guard) same(x, y) else false
                """.trimIndent())
                val failure = assertFailsWith<LogicDiagnostic>(guard) { session.check(listOf(source), listOf(root)) }
                assertContains(failure.message.orEmpty(), "missing static evidence for precondition 'equal'")
            }
        }
    }

    @Test fun onlyTheGuardedIndexMayDischargeTheLastApplication() {
        val source = root.resolve("bounds").createDirectories().resolve("Read.lym")
        val definitions = """
            package bounds
            import lym.core.*
            import lym.logic.*
            import lym.collections.array.*
            import lym.logic.decidable.decide

            fun yes<P: Prop>(d: Decidable<P>): Bool #total #requires static { P } = true
            fun no<P: Prop>(d: Decidable<P>): Bool #total #requires static { Not<P> } = false
            public fun choose<P: Prop>(d: Decidable<P>): Bool #total {
                val accepted = decide(d)
                return if (accepted) yes(d) else no(d)
            }

            fun at<A, n: Size>(xs: Array<A, n>)(i: Size): A #total
                #requires static { valid: arrayInBounds(xs, i) }
            = xs[i]

            fun outside<A, n: Size>(xs: Array<A, n>, i: Size, fallback: A): A #total
                #requires static { invalid: Not<arrayInBounds(xs, i)> }
            = fallback

            public fun getOr<A, n: Size>(xs: Array<A, n>, i: Size, fallback: A): A #total {
                val read = at(xs)
                val valid = i < xs.size
                if (valid) { return read(i) }
                return outside(xs, i, fallback)
            }

            public fun direct<A, n: Size>(xs: Array<A, n>, i: Size, fallback: A): A #total =
                if (i < xs.size) at(xs)(i) else outside(xs, i, fallback)
        """.trimIndent()
        CompilationSession().use { session ->
            source.writeText(definitions)
            session.check(listOf(source), listOf(root))
            for (guard in listOf("j < xs.size", "i < ys.size", "flag")) {
                source.writeText(definitions + "\n" + """
                    public fun invalid<A, n: Size, m: Size>(xs: Array<A, n>, ys: Array<A, m>,
                        i: Size, j: Size, flag: Bool, fallback: A): A #total {
                        val read = at(xs)
                        val valid = $guard
                        return if (valid) read(i) else fallback
                    }
                """.trimIndent())
                val failure = assertFailsWith<LogicDiagnostic>(guard) { session.check(listOf(source), listOf(root)) }
                assertContains(failure.message.orEmpty(), "missing static evidence for precondition 'valid'")
            }
        }
    }

    @Test fun directAndSavedNegationUseTheDecisionForTheOriginalProposition() {
        val source = root.resolve("comparison").createDirectories().resolve("Negation.lym")
        val definitions = """
            package comparison
            import lym.core.*
            import lym.logic.*
            import lym.math.nat.compare.*

            fun same<A>(x: A, y: A): Bool #total #requires static { equal: x == y } = true
            fun apart<A>(x: A, y: A): Bool #total #requires static { unequal: Not<x == y> } = false
            fun notApart<A>(x: A, y: A): Bool #total #requires static { nn: Not<Not<x == y>> } = true
            public fun direct(x: Nat, y: Nat): Bool #total =
                if (x != y) apart(x, y) else {
                    val recovered = same(x, y)
                    return notApart(x, y)
                }
            public fun saved(x: Nat, y: Nat): Bool #total {
                val different = x != y
                return if (different) apart(x, y) else same(x, y)
            }
            public fun inverted(x: Nat, y: Nat): Bool #total =
                if (!(x == y)) apart(x, y) else same(x, y)
            public fun savedInverse(x: Nat, y: Nat): Bool #total {
                val equal = x == y
                val different = !equal
                return if (different) apart(x, y) else same(x, y)
            }
            public fun lexical<A>(x: A, y: A, context choice: Decidable<x == y>): Bool #total =
                if (x != y) apart(x, y) else same(x, y)
            public fun negativeOnly<A>(x: A, y: A, context choice: Decidable<Not<x == y>>): Bool #total =
                if (x != y) apart(x, y) else notApart(x, y)
        """.trimIndent()
        CompilationSession().use { session ->
            source.writeText(definitions)
            session.check(listOf(source), listOf(root))
            source.writeText(definitions.replace("else notApart(x, y)", "else same(x, y)"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
            assertContains(failure.message.orEmpty(), "missing static evidence for precondition 'equal'")
        }
    }
}
