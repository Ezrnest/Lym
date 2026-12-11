package lymc.cli.check

import java.io.ByteArrayOutputStream
import java.io.PrintStream
import java.nio.file.Files
import java.nio.file.Path
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals

class DependentDataTest {
    @TempDir lateinit var root: Path

    private fun check(status: Int, source: String, imports: List<String> = emptyList()): String {
        val file = root.resolve("Data.lymx")
        val header = (listOf("lym.core.*") + imports).joinToString("") { "import $it\n" }
        Files.writeString(file, header + "universe u, v\n" + source.trimIndent())
        val bytes = ByteArrayOutputStream()
        PrintStream(bytes).use { out ->
            assertEquals(status, runLogic(listOf("check", file.toString()), out, out), bytes.toString())
        }
        return bytes.toString()
    }

    @Test fun expectedFamiliesAndOperandsSolveGenericsAndUniverses() {
        check(0, """
            public ghost fun <A: Type u, B: Type v> keep(f: A -> B, x: A): A = x
            public ghost fun <A: Type u, B: Type v> higher(f: A -> B, x: A): A = keep(f, x)
            public ghost fun <A: Type u> nothing(): Option<A> = Option.none
            public ghost fun <A: Type u> identity(x: A): A = x
            public ghost fun <A: Type u> inferred(x: A): Option<A> = Option.some(identity<_>(x))
            public ghost fun <A: Type u, B: A -> Type v> pack(x: A, y: B(x)): Sigma<A, B> = Sigma.intro(x, y)
            public ghost fun <A: Type u, P: A -> Prop> refine(x: A, p: P(x)): Subtype<A, P> = Subtype(x, p)
            public ghost fun <A: Type u, P: A -> Prop> project(r: Subtype<A, P>): A = r.value
            public theorem selected<A: Type u, P: A -> Prop>(x: A, p: P(x)):
                Subtype<A, P>(x, p).value == x by proof { @exact(refl) }
        """)
    }

    @Test fun actualIndexControlsBothDependentPayloads() {
        for (definition in listOf(
            "public ghost fun <A: Type u, B: A -> Type v> bad(x: A, z: A, y: B(z)): Sigma<A, B> = Sigma.intro(x, y)",
            "public ghost fun <A: Type u, P: A -> Prop> bad(x: A, z: A, q: P(z)): Subtype<A, P> = Subtype(x, q)",
        )) assertContains(check(1, definition), "Data.lymx:3:${definition.lastIndexOf(')')}")
    }

    @Test fun aSharedAliasPreservesIndicesInExpectedTypesAndOperands() {
        val declarations = """
            public inductive class Token<n: Nat>(flag: Bool): Type
            public inductive class Other<n: Nat>(flag: Bool): Type
            public type Hidden(n: Nat) = Token<n>
            public fun <n: Nat> make(): Hidden<n> #transparent = Token<n>(true)
            public fun <n: Nat> through(value: Hidden<n>): Hidden<n> #transparent = value
        """.trimIndent()
        assertContains(check(0, declarations + "\n" + """
            public fun expected(): Hidden<Nat.Zero> = make()
            public fun operand(input: Hidden<Nat.Zero>): Hidden<Nat.Zero> {
                val value = through(input)
                return value
            }
        """.trimIndent()), "axioms=[]")
        assertContains(check(1, declarations + "\n" + """
            public fun wrongHead(input: Other<Nat.Zero>): Hidden<Nat.Zero> {
                val value = through(input)
                return value
            }
        """.trimIndent()), "unresolved argument 1 of 'through'")
        assertContains(check(1, declarations + "\n" +
            "public fun wrongIndex(input: Hidden<Nat.Zero>): Hidden<Nat.Succ(Nat.Zero)> = through(input)"), "type mismatch")
    }

    @Test fun aTransparentFormalAliasContributesItsDependentIndices() {
        val declarations = """
            public inductive class Token<A: Type u, n: A>(flag: Bool): Type u
            public inductive class Other<A: Type u, n: A>(flag: Bool): Type u
            public type Hidden(A: Type u, n: A) = Token<A,n>
            public fun <A: Type u, n: A> make(): Hidden<A,n> #transparent = Token<A,n>(true)
            public fun <A: Type u, n: A> through(value: Hidden<A,n>): Hidden<A,n> #transparent = value
        """.trimIndent()
        assertContains(check(0, declarations + "\n" + """
            public fun expected(): Token<Bool,true> = make()
            public fun operand(input: Token<Bool,true>): Token<Bool,true> {
                val value = through(input)
                return value
            }
        """.trimIndent()), "axioms=[]")
        assertContains(check(1, declarations + "\n" + """
            public fun wrongHead(input: Other<Bool,true>): Token<Bool,true> {
                val value = through(input)
                return value
            }
        """.trimIndent()), "unresolved argument 1 of 'through'")
        assertContains(check(1, declarations + "\n" +
            "public fun wrongIndex(input: Token<Bool,true>): Token<Bool,false> = through(input)"), "type mismatch")
    }

    @Test fun aUserSourceCannotRequestABundledNativeBinding() {
        val source = """@intrinsic("array.read") public fun value(): Nat = 1"""
        assertContains(check(1, source), "@intrinsic is reserved for the bundled Prelude")
    }

    @Test fun ordinaryProgramsConstructDependentRecordsAndProjectTheirData() {
        val record = "public inductive class At<n: Size>(value: Size, witness: value == n): Type"
        val entry = "public fun selected(): Nat #ensures { result == 1 } = At<1>(1, Eq.refl<Size>(1)).value.toNat"
        assertContains(check(0, "$record\n$entry"), "selected")
        val qualified = "public fun selected(): Nat #ensures { result == 1 } = At.value(At<Size(1)>(1, Eq.refl<Size>(1))).toNat"
        assertContains(check(0, "$record\n$qualified"), "selected")
        assertContains(check(1, "$record\n${entry.replace("At<1>", "At<2>")}"), "type mismatch")
    }

    @Test fun ordinaryProgramsKeepIndexedMatchesAndRecursiveReadsInTheCheckedBody() {
        val source = """
            public inductive class Box<n: Size>: Type {
                case empty: Box<0>
                case cons<k: Size>(head: Bool, tail: Box<k>): Box<Size(Nat.Succ(k.toNat))>
            }
            public fun <n: Size> keep(box: Box<n>): Box<n> #transparent = when (box) {
                case Box.empty => box
                case Box.cons(_, _, _) => box
            }
            private fun <A: Sort u> absurd(p: False): A #transparent by proof {
                when (p) {}
            }
            private fun <n: Size> read(box: Box<n>, i: Nat): Lt<i, n.toNat> -> Bool #transparent = when (box) {
                case Box.empty => { impossible: Lt<i, Nat.Zero> -> absurd(impossible) }
                case Box.cons(k, head, tail) => when (i) {
                    case Nat.Zero => { valid: Lt<Nat.Zero, Nat.Succ(k.toNat)> -> head }
                    case Nat.Succ(j) => { valid: Lt<Nat.Succ(j), Nat.Succ(k.toNat)> -> read(tail, j)(valid) }
                }
            }
            private fun <n: Size> getIndexed(box: Box<n>, i: Index<n>): Bool #transparent =
                read(box, i.value.toNat)(i.valid)
            private fun <n: Size> headOr(box: Box<n>, head: Bool): Bool #transparent = when (box) {
                case Box.empty => head
                case Box.cons(_, head, _) => head
            }
            private fun two(): Box<2> #transparent = Box.cons<1>(true, Box.cons<0>(false, Box.empty))
            public fun first(): Bool #ensures { result == true } = getIndexed(keep(two()), Index<2>(0, True.intro))
            public fun second(): Bool #ensures { result == false } = getIndexed(keep(two()), Index<2>(1, True.intro))
            public fun shadowed(): Bool #ensures { result == true } = headOr(two(), false)
        """
        val imports = listOf("lym.collections.array.Index", "lym.math.nat.order.Lt")
        val accepted = check(0, source, imports)
        assertContains(accepted, "first")
        assertContains(accepted, "second")
        assertContains(check(1, source.replace("read(tail, j)", "read(box, j)"), imports),
            "recursive call needs a direct smaller constructor field")
    }

    @Test fun noGuessForPhantomParameterAndNoSameUniverseType() {
        assertContains(check(1, """
            public ghost fun <A: Type u, B: Type v> phantom(x: A): A = x
            public ghost fun <A: Type u> bad(x: A): A = phantom(x)
        """), "unresolved")
        assertContains(check(1, """
            public ghost fun <A: Type u, B: Type v> keep(f: A -> B, x: A): A = x
            public ghost fun <A: Type u, F: A -> Type v> bad(f: (y: A) -> F(y), x: A): A = keep(f, x)
        """), "unresolved")
        assertContains(check(1, "public ghost fun bad(): Type u = Type u"), "Data.lymx")
        assertContains(check(1, "public ghost fun <A: Type u> loop(x: A): A = loop(x)"), "termination")
    }

    @Test fun emptyEqualityMatchUsesCheckedDisjointnessOfIndexedConstructors() {
        val declarations = """
            public inductive class Choice<flag: Bool>: Type {
                case absent: Choice<true>
                case present(value: Nat): Choice<true>
            }
        """.trimIndent()
        val proof = """
            public theorem different(value: Nat, p: Choice.absent == Choice.present(value)): False
                by proof { when (p) {} }
        """.trimIndent()
        val program = """
            public fun <A: Type u> impossible(value: Nat, p: Choice.present(value) == Choice.absent): A
                #transparent by proof { when (p) {} }
        """.trimIndent()
        val source = listOf(declarations, proof, program).joinToString("\n")
        val accepted = check(0, source)
        assertContains(accepted, "different")
        assertContains(accepted, "impossible")

        assertContains(check(1, declarations + "\n" + proof.replace("Choice.absent", "Choice.present(value)")),
            "missing constructor case 'lym.core.Eq.refl'")
    }

    @Test fun aFixedConstructorIndexRefinesThePayloadButStillRequiresFeasibleCases() {
        val source = """
            public inductive class Store<D: Type u, Body: D -> Type v, world: List<D>>: Type max(u, v) {
                case empty: Store<D, Body, List.nil<D>>
                case extend<previous: List<D>>(entry: D, prior: Store<D, Body, previous>, value: Body(entry)):
                    Store<D, Body, List.cons<D>(entry, previous)>
            }
            private fun <D: Type u, Body: D -> Type v, previous: List<D>, entry: D>
                lastValue(store: Store<D, Body, List.cons<D>(entry, previous)>): Body(entry) #transparent = when (store) {
                case Store.extend(_, _, prior, value) => value
            }
            private fun <D: Type u, Body: D -> Type v, previous: List<D>, entry: D>
                priorStore(store: Store<D, Body, List.cons<D>(entry, previous)>): Store<D, Body, previous> #transparent = when (store) {
                case Store.extend(_, _, prior, value) => prior
            }
            public fun sample(): Nat #ensures { result == 7 } =
                lastValue(Store.extend<Nat, { _: Nat -> Nat }, List.nil<Nat>>(1, Store.empty<Nat, { _: Nat -> Nat }>, 7))
        """
        assertContains(check(0, source), "axioms=[]")
        val withAnotherCase = source.replace("case empty: Store<D, Body, List.nil<D>>", """
            case empty: Store<D, Body, List.nil<D>>
            case other<previous: List<D>>(entry: D): Store<D, Body, List.cons<D>(entry, previous)>
        """.trimIndent())
        assertContains(check(1, withAnotherCase), "missing constructor case 'Store.other'")
    }

    @Test fun rewriteInfersScopedRuleArgumentsFromTheSelectedSide() {
        val source = """
            public ghost fun <A: Sort u> select(flag: Bool, value: A): A #transparent = when (flag) {
                case true => value
                case false => value
            }
            public theorem selectLaw<A: Sort u>(flag: Bool, value: A): select(flag, value) == value by proof {
                when (flag) {
                    case true => @exact(refl)
                    case false => @exact(refl)
                }
            }
            public theorem byName<A: Sort v>(flag: Bool, value: A): select(flag, value) == value by proof {
                @rewrite(selectLaw)
                @exact(refl)
            }
            public theorem backwards<A: Sort u>(f: A -> A, g: A -> A, value: A, law: (x: A) -> f(x) == g(x)):
                g(value) == f(value) by proof {
                @rewriteBack(law)
                @exact(refl)
            }
        """
        val accepted = check(0, source)
        assertContains(accepted, "byName")
        assertContains(accepted, "backwards")

        assertContains(check(1, source.replace("@rewrite(selectLaw)", "@rewriteBack(selectLaw)")),
            "left parameter 'flag' unsolved")
        assertContains(check(1, source.replace("g(value) == f(value) by proof", "(x: A) -> g(x) == f(x) by proof")),
            "pattern did not match the goal")
    }

    @Test fun structuralCallsRequireTheActualSmallerField() {
        assertContains(check(1, """
            public ghost fun bad(n: Nat): Prop = when (n) {
                case Nat.Zero => True
                case Nat.Succ(k) => bad(n)
            }
        """), "recursive call needs a direct smaller constructor field")
    }

    @Test fun structuralCasesBindFieldsFollowingARecursiveField() {
        check(0, """
            public inductive class Trace: Type {
                case empty: Trace
                case step(previous: Trace, value: Bool): Trace
            }
            public ghost fun first(t: Trace, fallback: Bool): Bool #transparent = when (t) {
                case Trace.empty => fallback
                case Trace.step(previous, value) => first(previous, value)
            }
            public theorem keepsFirst(): first(Trace.step(Trace.step(Trace.empty, true), false), false) == true
                by proof { @exact(refl) }
        """)
    }
}
