package lymc.reference

import java.math.BigInteger
import java.nio.file.Path
import kotlin.io.path.writeText
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.bound
import lymc.core.lccInductive
import lymc.core.lccTerm
import lymc.core.level
import lymc.core.prop
import lymc.core.type
import lymc.installation.ModuleInstallation
import lymc.sir.SirCase
import lymc.sir.SirFunction
import lymc.sir.SirValue
import lymc.toolchain.CompilationSession
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class IndexedReferenceTest {
    @TempDir lateinit var root: Path

    @Test fun certifiesPreludeReadsAndTheirRuntimeUpperBounds() {
        val source = root.resolve("Indexed.lymx")
        source.writeText("""
            package reference
            import lym.core.*
            import lym.collections.array.*

            private fun sample(): Array<Bool, 2> #transparent = tabulate<Bool>(2, { i: Index<2> -> when (i.value.toNat) {
                case Nat.Zero => true
                case Nat.Succ(_) => false
            } })
            public fun readZero(): Bool = sample().getIndexed(Index<2>(0, True.intro))
            public fun readOne(): Bool = sample().getIndexed(Index<2>(1, True.intro))

            private fun <n: Size> upperBound(i: Index<n>): Size #transparent = n
            private fun supplied(n: Size, i: Index<n>): Size #transparent = upperBound(i)
            public fun one(): Size = supplied(1, Index<1>(0, True.intro))
            public fun two(): Size = supplied(2, Index<2>(0, True.intro))
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source)) }
        fun size(value: BigInteger) = LymTerm.App(LymTerm.Const(CorePrelude.SIZE.child("intro")), CorePrelude.natLiteral(value))
        val cases = listOf(
            Triple("readZero", CorePrelude.BOOL, LymTerm.Const(CorePrelude.BOOL.child("true"))),
            Triple("readOne", CorePrelude.BOOL, LymTerm.Const(CorePrelude.BOOL.child("false"))),
            Triple("one", CorePrelude.SIZE, size(BigInteger.ONE)),
            Triple("two", CorePrelude.SIZE, size(BigInteger.TWO)),
        )
        for ((entry, type, expected) in cases) {
            val name = LName("reference.$entry")
            val prepared = compilation.program(name.value).prepare()
            val certificate = certifyPureCall(prepared, emptyList())
            assertEquals(expected, certificate.result)
            assertEquals(CorePrelude.eqType(LymTerm.Const(type), LymTerm.Const(name), expected, level(1)), certificate.proposition)
            assertEquals(emptySet(), certificate.axioms)
        }
    }

    @Test fun certifiesAnIndexedReadThroughARecursiveProofFunction() {
        val nat = LymTerm.Const(CorePrelude.NAT)
        val zero = LymTerm.Const(nat.name.child("Zero"))
        val succ = nat.name.child("Succ")
        val one = LymTerm.App(LymTerm.Const(succ), zero)
        val two = LymTerm.App(LymTerm.Const(succ), one)
        val tag = LymTerm.Const(LName("m.Tag"))
        val left = LymTerm.Const(tag.name.child("left"))
        val right = LymTerm.Const(tag.name.child("right"))
        val truth = LymTerm.Const(LName("m.Truth"))
        val witness = LymTerm.Const(truth.name.child("intro"))
        val array = LymTerm.Const(LName("m.Array"))
        val single = array.name.child("single")
        val cons = array.name.child("cons")
        val read = LName("m.read")
        val wrapper = LName("m.last")
        val domains = listOf(nat, LymTerm.App(array, bound(0)))
        val thunk = LymTerm.Pi(truth, tag)
        fun definition(name: LName, result: LymTerm, body: LymTerm) =
            UncheckedDeclaration(name, domains.foldRight(result, LymTerm::Pi), domains.foldRight(body, LymTerm::Lam))

        val module = ModuleInstallation().install("m") {
            inductive(UncheckedInductive(nat.name, type(0), listOf(
                UncheckedConstructor(zero.name, nat), UncheckedConstructor(succ, LymTerm.Pi(nat, nat)),
            )))
            bindNaturalLiterals()
            inductive(UncheckedInductive(tag.name, type(0), listOf(
                UncheckedConstructor(left.name, tag), UncheckedConstructor(right.name, tag),
            )))
            inductive(UncheckedInductive(truth.name, prop(), listOf(UncheckedConstructor(witness.name, truth))))
            inductive(equality(CoreLevel.Param(3)))
            inductive(lccInductive(array.name.value, LymTerm.Pi(nat, type(0))) {
                constructor(single.value, LymTerm.Pi(tag, LymTerm.App(array, one)))
                constructor(cons.value, lccTerm {
                    pi("n", nat) {
                        pi("head", tag) {
                            pi("tail", array("n".v)) { array(const(succ)("n".v)) }
                        }
                    }
                })
            })

            val levels = listOf(level(1))
            val motive = LymTerm.Lam(nat, LymTerm.Lam(LymTerm.App(array, bound(0)), thunk))
            val fields = listOf(nat, tag, LymTerm.App(array, bound(1)), thunk)
            val cases = listOf(
                SirCase(single, listOf(tag), SirValue.Lambda(listOf(truth), SirValue.Local(2))),
                SirCase(cons, fields, SirValue.Lambda(listOf(truth),
                    SirValue.RecursiveCall(0, 4, listOf(SirValue.Proof(bound(0)))))),
            )
            val body = lccTerm {
                const(array.name.child("rec"), levels.single())(
                    motive, LymTerm.Lam(tag, LymTerm.Lam(truth, bound(1))),
                    fields.foldRight(LymTerm.Lam(truth, LymTerm.App(bound(1), bound(0))) as LymTerm, LymTerm::Lam),
                    bound(1), bound(0),
                )
            }
            val match = SirValue.Match(array.name, levels, emptyList(), listOf(bound(1)), motive, SirValue.Local(1), cases)
            program(SirFunction(read, emptyList(), domains, thunk, match, 1), definition(read, thunk, body), exported = false)

            val call = SirValue.Call(read, emptyList(), listOf(bound(1)), listOf(SirValue.Local(1)))
            val returned = SirValue.Apply(call, listOf(SirValue.Proof(witness)))
            val application = lccTerm { const(read)(bound(1), bound(0), witness) }
            program(SirFunction(wrapper, emptyList(), domains, tag, returned, 0), definition(wrapper, tag, application))
        }

        val entry = checkNotNull(module.programOf(wrapper)).specialize(emptyList(), emptyList())
        for ((head, last) in listOf(left to right, right to left)) {
            val value = lccTerm { const(cons)(one, head, const(single)(last)) }
            val receipt = certifyPureCall(entry, listOf(two, value))
            assertEquals(last, receipt.result)
            val application = lccTerm { const(wrapper)(two, value) }
            assertEquals(CorePrelude.eqType(tag, application, last, level(1)), receipt.proposition)
            assertEquals(emptySet(), receipt.axioms)
            assertFailsWith<CoreKernelException> { receipt.invocation.certify(head) }
            assertFailsWith<CoreKernelException> { entry.bind(listOf(one, value)) }
        }
    }
}
