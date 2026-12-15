package lymc.toolchain

import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import lymc.core.LName
import lymc.elab.LogicDiagnostic

internal class InheritedMemberTest : ReplayCacheFixture() {
    private val declarations = """
        package records
        public interface Base<A: Type> {
            context val seed: A
            fun step(x: A): A
            theorem stable(x: A): step(x) == x
        }
        public interface Mid<A: Type>: Base<A> {
            theorem holds(): step(seed) == super.step(super.seed)
        }
        public interface Leaf<A: Type>: Mid<A> as inner {
            theorem again(x: A): step(x) == x
        }
        public interface Choice: Base<Nat> as first, Leaf<Nat> as second {}
        public fun get(b: Base<Nat>): Nat #transparent = b.seed
    """.trimIndent()

    private fun checkRecords(body: String) = compileClient(source("records/Example.lymx", declarations + "\n" + body.trimIndent()))

    @Test fun inheritedTermsLawsAndExpectedRecordViewsAreChecked() {
        val checked = checkRecords("""
            public fun apply(b: Leaf<Nat>, x: Nat): Nat #transparent = b.step(x)
            public fun function(b: Leaf<Nat>): (x: Nat) -> Nat = b.step
            public fun forget(b: Leaf<Nat>): Base<Nat> #transparent = b
            public theorem result(b: Leaf<Nat>, x: Nat): apply(b, x) == x by proof { @exact(b.stable(x)) }
            public theorem views(b: Leaf<Nat>): get(b) == forget(b).seed by proof { @exact(refl) }
            public theorem same(b: Leaf<Nat>): forget(b) == b.inner.super by proof { @exact(refl) }
            public fun pick(c: Choice): Nat = c.second.seed
            public interface Indexed<b: Base<Nat>> { theorem ok(): b.step(b.seed) == b.seed }
            public interface Bundle: Leaf<Nat> as leaf, Indexed<leaf> as proof {}
            public fun index(b: Bundle): Indexed<b.leaf.inner.super> = b.proof
        """)
        checked.selectExport("records.result").owner.replay(LName("records.result"))
    }

    @Test fun declaredMembersWinAndEqualDiamondsShareTheirActualOwner() {
        checkRecords("""
            public fun step(this: Leaf<Nat>, i: Nat): Nat #transparent = 0
            public fun step(x: Nat): Nat #transparent = 0
            public interface Local: Leaf<Nat> {
                theorem inherited(x: Nat): step(x) == super.inner.super.step(x)
                theorem shadow(seed: Nat): seed == seed
            }
            public fun direct(c: Leaf<Nat>, x: Nat): Nat #transparent = c.step(x)
            public theorem dispatch(c: Leaf<Nat>, x: Nat): direct(c, x) == c.inner.super.step(x) by proof { @exact(refl) }
            public fun readBase<A: Type>(b: Base<A>): A #transparent = b.seed
            public fun inferred<A: Type>(c: Leaf<A>): A { val resultValue = readBase(c)
                return resultValue }
            public fun merged(c: Leaf<Nat>): Nat #transparent = Choice.mk(c.inner.super, c).seed
            public theorem diamond(c: Leaf<Nat>): merged(c) == c.seed by proof { @exact(refl) }
            public interface Replace: Base<Nat> { context val seed: Nat }
            public fun pick(b: Base<Nat>): Nat #transparent = Replace.mk(b, 7).seed
            public theorem chosen(b: Base<Nat>): pick(b) == 7 by proof { @exact(refl) }
        """)
    }

    @Test fun conflictNamesBothPathsAndNeverChoosesTheShorterOne() {
        for (body in listOf(
            "public fun bad(c: Choice): Nat = c.seed",
            "public fun bad(c: Choice): Nat = c.step(0)",
            "public fun bad(c: Choice): Nat = get(c)",
            "public interface Bad: Choice { theorem bad(): seed == seed }",
        )) {
            val message = assertFailsWith<LogicDiagnostic> { checkRecords(body) }.message.orEmpty()
            for (part in listOf("ambiguous", "first", "second.inner.super")) assertContains(message, part)
        }
    }

    @Test fun onlyDeclaredParentsSupplyMembersAndSuperIsImmediate() {
        for (body in listOf(
            "public fun bad(m: Mid<Nat>): Nat = m.parent.seed",
            "public fun bad(l: Leaf<Nat>): Nat = l.super.seed",
            "public fun bad(c: Choice): Nat = c.super.seed",
            "public interface Box { context val parent: Base<Nat> }\npublic fun bad(b: Box): Nat = b.seed",
            "public interface Box { context val parent: Base<Nat> }\npublic fun bad(b: Box): Nat = get(b)",
            "public interface Box { context val super: Base<Nat> }",
        )) assertFailsWith<LogicDiagnostic>(body) { checkRecords(body) }
    }
}
