package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import lymc.core.termDependencies
import lymc.elab.LogicDiagnostic
import lymc.installation.RuntimeDataType
import lymc.sir.EffectLoopArguments
import lymc.sir.SirEffectTerminator
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class StableMutableStateTest {
    @TempDir lateinit var root: Path

    @Test fun fixedGenericParametersStayOutsideAnOutlinedLoopsDataPacket() {
        val file = root.resolve("carried").createDirectories().resolve("Repeat.lym")
        val source = """
            package carried
            import lym.core.*

            public fun repeat<A: Type,B: Type>(initial: A, replacement: A, ignored: B, count: Size): A #nothrow {
                var value: A = initial
                var i: Size = 0
                while (i < count) {
                    value = replacement
                    i = i + 1
                }
                return value
            }
            public fun run(n: Nat): Nat #nothrow = repeat<Nat,Bool>(0,n,false,3)
        """.trimIndent()
        file.writeText(source)
        val snapshot = root.resolve("repeat.lymlib")
        val name = file.functionName("carried.repeat")
        val digest = CompilationSession().use { compiler ->
            val saved = compiler.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            file.writeText(source.replace("value = replacement", "value = ignored"))
            assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), listOf(root)) }
            saved
        }
        Files.delete(file)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { compiler ->
            val checked = compiler.checkLibraryFor("carried.run")
            val entry = assertNotNull(checked.effectExecutionEntry("carried.run"))
            val worker = assertNotNull(entry.calleeOf(name))
            val signature = worker.sir.partialLoopSignatures.values.single()
            assertTrue(signature.captureTypes.none { it is lymc.core.LymTerm.Sort })
            assertTrue(signature.captures.isNotEmpty())
        }
    }

    @Test fun anIndexedLocalKeepsItsOriginalFamilyThroughAJoinAndMeasuredBackEdge() {
        val file = root.resolve("stable").createDirectories().resolve("State.lym")
        val source = """
            package stable
            import lym.core.*
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*

            public type Mapper = fun(n: Nat): Nat #total
            public inductive class Sum<map: Mapper>(value: Nat): Type
            public fun preserve(map: Mapper, rounds: Nat): Nat #terminating #nothrow {
                var current = Sum<map>(rounds)
                var remaining = rounds
                var next = natPredecessor(remaining)
                while (natLe(Nat.Succ(next), remaining))
                    #invariant { current.value == rounds }
                    #decreases { remaining } {
                    current = Sum<map>(rounds)
                    remaining = next
                    next = natPredecessor(remaining)
                }
                return current.value
            }
            public fun advance(map: Mapper, other: Mapper, rounds: Nat, enabled: Bool): Nat #terminating #nothrow {
                var remaining = rounds
                var subtotal = Sum<map>(0)
                var next = natPredecessor(remaining)
                while (natLe(Nat.Succ(next), remaining))
                    #invariant { remaining == remaining }
                    #decreases { remaining } {
                    if (enabled) { subtotal = Sum<map>(Nat.Succ(subtotal.value)) }
                    remaining = next
                    next = natPredecessor(remaining)
                }
                return subtotal.value
            }
        """.trimIndent()
        file.writeText(source)
        val snapshot = root.resolve("stable.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot) }
        val name = file.functionName("stable.advance")
        Files.delete(file)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { compiler ->
            val checked = compiler.checkLibraryFor(name.value)
            val entry = checked.selectExport(name.value)
            assertTrue(entry.owner.replayDependencies(name).axioms.isEmpty())
            val worker = assertNotNull(checked.effectExecutionEntry(name.value))
            val loop = effectTerminators(worker.sir.blocks).filterIsInstance<SirEffectTerminator.Loop>().single()
            val indexed = loop.carriedTypes.indices.single { loop.carriedTypes[it].maxLooseBVarIndex >= 0 }
            assertIs<RuntimeDataType>(worker.runtimeLocalStateTypeOf(loop, indexed))
        }
        file.writeText(source.replace("subtotal = Sum<map>(Nat.Succ", "subtotal = Sum<other>(Nat.Succ"))
        CompilationSession().use { compiler ->
            val failure = assertFailsWith<IllegalArgumentException> { compiler.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "type mismatch")
        }
    }

    @Test fun anAssumptionCanUseTheMatchedVersionOfAMutableValue() {
        val file = root.resolve("branch").createDirectories().resolve("Branch.lym")
        val source = """
            package branch
            import lym.core.*
            public fun select(n: Nat, target: Nat, other: Nat): Nat #nothrow
                #requires static { same: n == target } {
                var current = n
                when (current) {
                    case Zero => {
                        check { Nat.Zero == target } by proof { @assumption() }
                        current = other
                        return current
                    }
                    case Succ(previous) => {
                        check { Nat.Succ(previous) == target } by proof { @assumption() }
                        return previous
                    }
                }
            }
        """.trimIndent()
        CompilationSession().use { compiler ->
            file.writeText(source)
            compiler.check(listOf(file), listOf(root))
            file.writeText(source.replace("current = other", "current = other\ncheck { current == target } by proof { @assumption() }"))
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "no local evidence")
        }
    }

    @Test fun aMeasuredInvariantCanUseErasedEvidenceInAFixedInitializer() {
        val file = root.resolve("bounds").createDirectories().resolve("Bound.lym")
        val source = """
            package bounds
            import lym.core.*
            public inductive class Index<k: Nat>(value: Nat, valid: value == k): Type
            public fun select(n: Nat, k: Nat): Nat #nothrow #requires static { same: n == k } {
                val i = Index<k>(n,same)
                check { i.value == k } by proof { @exact(i.valid) }
                check { k == k } by proof { @exact(refl) }
                var value = k
                while (true) #decreases { n }
                    #invariant { i.value == k }
                    #invariant { value == k } {
                    value = i.value
                    break
                }
                return value
            }
            public fun caller(n: Nat): Nat #nothrow {
                check { n == n } by proof { @exact(refl) }
                return select(n,n)
            }
        """.trimIndent()
        file.writeText(source)
        val snapshot = root.resolve("bounds.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot) }
        val name = file.functionName("bounds.select")
        Files.delete(file)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { compiler ->
            val checked = compiler.checkLibraryFor("bounds.caller")
            val caller = assertNotNull(checked.effectExecutionEntry("bounds.caller"))
            val worker = assertNotNull(caller.calleeOf(name))
            val loop = effectTerminators(worker.sir.blocks).filterIsInstance<SirEffectTerminator.Loop>().single()
            assertIs<RuntimeDataType>(worker.runtimeLocalStateTypeOf(loop, loop.carriedTypes.indices.single()))
            val refinement = assertNotNull(loop.control.refinement)
            assertTrue(refinement.frozen.isNotEmpty())
            // The input proof combines both clauses over a single Nat state. It need not
            // pack the dependent index and its evidence alongside that state.
            assertTrue(EffectLoopArguments.sigma !in termDependencies(refinement.initial.term, null))
        }
        file.writeText(source.replace("#decreases { n }", ""))
        CompilationSession().use { compiler ->
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "a loop capture needs a Type 0 data value")
        }
    }

    @Test fun measuredPredicatesSpecializeTypesAndIndicesWithoutPackingThemAsRuntimeValues() {
        val file = root.resolve("fixed").createDirectories().resolve("Repeat.lym")
        val source = """
            package fixed
            import lym.core.*
            import lym.math.nat.order.*
            public fun repeat<A: Type,n: Size>(x: A,other: A,r: Size): A #terminating #nothrow
                #requires static { start: natLe(r.toNat,n.toNat) } {
                var y: A = x
                var i: Nat = r.toNat
                check { natLe(i,n.toNat) } by proof { @exact(start) }
                while (true)
                    #invariant { y == x }
                    #invariant { natLe(i,n.toNat) }
                    #exits { y == x }
                    #decreases { i } {
                    ghost val prior = i
                    when (i) {
                        case Zero => { break }
                        case Succ(k) => {
                            val inside = check { Lt<k,n.toNat> } by proof { @assumption() }
                            y = x
                            i = k
                            check { natLe(i,n.toNat) } by proof { @exact(natLeOfSucc(k,n.toNat,inside)) }
                            check { Lt<i,prior> } by proof { @exact(ltSucc(k)) }
                            continue
                        }
                    }
                }
                check { y == x } by proof { @assumption() }
                return y
            }
            public fun run(): Nat #nothrow = repeat<Nat,3>(42,3,3) using (True.intro)
        """.trimIndent()
        file.writeText(source)
        val name = file.functionName("fixed.repeat")
        val snapshot = root.resolve("fixed.lymlib")
        val digest = CompilationSession().use { compiler ->
            val digest = compiler.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            file.writeText(source.replace("y = x", "y = other"))
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "satisfies the invariant")
            digest
        }
        Files.delete(file)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { compiler ->
            val checked = compiler.checkLibraryFor("fixed.run")
            val caller = assertNotNull(checked.effectExecutionEntry("fixed.run"))
            val worker = assertNotNull(caller.calleeOf(name))
            val loop = effectTerminators(worker.sir.blocks).filterIsInstance<SirEffectTerminator.Loop>().single()
            assertTrue(loop.carriedTypes.size == 2)
            val refinement = assertNotNull(loop.control.refinement)
            assertTrue(EffectLoopArguments.sigma !in termDependencies(refinement.initial.term, null))
        }
    }

    @Test fun functionValuedInitializersRetainTheActualCapturedVersion() {
        val file = root.resolve("closures").createDirectories().resolve("Apply.lym")
        val source = """
            package closures
            import lym.core.*

            private fun apply(f: Nat -> Nat,n: Nat,expected: Nat): Nat #nothrow
                #requires static { same: f(n) == expected } = f(n)
            public fun example(factory: Nat -> (Nat -> Nat),first: Nat,second: Nat): Nat #nothrow {
                var current: Nat = first
                val saved = current
                val fixed: Nat -> Nat = { ignored -> saved }
                val choose = factory(first)
                current = second
                val a = apply(fixed,0,first) using (eqRefl(first))
                return apply(choose,a,factory(first)(a)) using (eqRefl(factory(first)(a)))
            }
        """.trimIndent()
        file.writeText(source)
        CompilationSession().use { compiler ->
            val checked = compiler.check(listOf(file), listOf(root))
            assertNotNull(checked.effectExecutionEntry("closures.example"))
            for (bad in listOf(
                source.replace("apply(fixed,0,first)", "apply(fixed,0,current)"),
                source.replace("val choose = factory(first)", "val choose = factory(second)"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "invalid using proof")
            }
        }
    }

    @Test fun anInitializerEquationDescribesOnlyItsOwnVersion() {
        val file = root.resolve("versions").createDirectories().resolve("Versions.lym")
        val source = """
            package versions
            import lym.core.*

            public inductive class Box<k: Nat>(value: Nat): Type
            private fun box<k: Nat>(n: Nat): Box<k> #total #transparent = Box<k>(n)
            public inductive class Index<k: Nat>(value: Nat, valid: value == k): Type
            public fun select(n: Nat, k: Nat): Nat #nothrow #requires static { same: n == k } {
                val i = Index<k>(n,same)
                check { i == Index<k>(n,same) } by proof { @exact(eqRefl(i)) }
                return i.value
            }
            public fun transform(f: Nat -> Nat, x: Nat): Nat #nothrow {
                val y = f(x)
                check { y == f(x) } by proof { @exact(eqRefl(y)) }
                var item = Box<x>(x)
                item = box<x>(y)
                check { item.value == f(x) } by proof { @exact(refl) }
                return item.value
            }
            public fun replace(first: Nat, second: Nat, count: Size): Nat #nothrow {
                var remaining: Nat = count.toNat
                check { remaining == count.toNat } by proof { @exact(refl) }
                var item = Box<first>(first)
                check { item.value == first } by proof { @exact(refl) }
                item = Box<first>(second)
                check { item.value == second } by proof { @exact(refl) }
                return item.value
            }
        """.trimIndent()
        CompilationSession().use { compiler ->
            file.writeText(source)
            compiler.check(listOf(file), listOf(root))
            file.writeText(source.replace("item.value == second", "item.value == first"))
            assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), listOf(root)) }
        }
    }

    @Test fun aLocalMayUseAFixedIndexButNotTrackReassignmentsOfAnotherVariable() {
        val file = root.resolve("fixed").createDirectories().resolve("State.lym")
        val source = """
            package fixed
            import lym.core.*
            public inductive class Box<k: Nat>(value: Nat): Type
            public fun replace(first: Nat, second: Nat): Nat #nothrow {
                val k = Nat.Succ(first)
                var item: Box<k> = Box<k>(first)
                item = Box<k>(second)
                return item.value
            }
        """.trimIndent()
        CompilationSession().use { compiler ->
            file.writeText(source)
            compiler.check(listOf(file), listOf(root))
            val alias = source.replace("val k = Nat.Succ(first)", "var cursor = first; val k = cursor")
                .replace("item = Box<k>(second)", "cursor = second; item = Box<k>(second)")
            for (index in listOf("k", "first")) {
                val fixed = alias.replace("Box<k>", "Box<$index>")
                for (typed in listOf(fixed, fixed.replace(": Box<$index> =", " ="))) {
                    file.writeText(typed)
                    compiler.check(listOf(file), listOf(root))
                }
            }
            file.writeText(source.replace("val k", "var k").replace("item = Box<k>(second)", "k = second"))
            val failure = assertFailsWith<IllegalArgumentException> { compiler.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "indexed by fixed values")
        }
    }
}
