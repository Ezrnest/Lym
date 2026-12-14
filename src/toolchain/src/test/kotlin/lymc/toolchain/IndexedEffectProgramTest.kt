package lymc.toolchain

import java.math.BigInteger
import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.core.CoreKernelException
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.sir.SirAccessBound
import lymc.sir.SirAccessPath
import lymc.sir.SirAccessSelector
import lymc.sir.SirDeclaredAccess
import lymc.sir.SirEffectCase
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import org.junit.jupiter.api.io.TempDir

class IndexedEffectProgramTest {
    @TempDir lateinit var root: Path

    @Test fun indexedResultsAndObservedMeasuresSurvivePeerReplayTogether() {
        val fixture = Path.of("../../tests/fixtures/program-contracts/surface/MeasuredPeerReturns.lym")
        val source = Files.copy(fixture, root.resolve("twophase").createDirectories().resolve(fixture.fileName))
        val original = Files.readString(source)
        val library = root.resolve("dependent.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), library) }
        fun reject(change: String, diagnostic: String) {
            Files.writeString(source, change)
            val error = assertFailsWith<IllegalArgumentException> {
                CompilationSession().use { it.check(listOf(source), listOf(root)) }
            }
            assertContains(error.message.orEmpty(), diagnostic)
        }
        reject(original.replace("Vec.cons<k>(seed,left(k, allowed))", "left(k, allowed)"), "type mismatch")
        reject(original.replace("left(k, allowed)", "left(k, false)"), "missing static evidence for precondition")
        Files.delete(source)
        val input = LogicLibraryInput.localSnapshot(library, digest)
        val image = PublishedLogicLibrary.read(input).contents
        val publication = image.modules.getValue("twophase")
        val name = publication.functionName("twophase.right")
        CompilationSession(listOf(input)).use { session ->
            val owner = session.checkLibraryFor("twophase.run").selectExport("twophase.run").owner
            for (method in listOf("left", "right", "run", "observe")) {
                val worker = publication.functionName("twophase.$method")
                assertTrue(assertNotNull(owner.effectInterfaceOf(worker)).terminating)
                assertTrue(assertNotNull(owner.localDeclarationEvidence(worker.child("\$termination"))).trustedAxioms.isEmpty())
                owner.replay(worker)
            }
        }
        fun mismatch(observes: Boolean, dependent: Boolean) {
            val steps = publication.steps.map { step ->
                val candidate = step.candidate
                if (candidate !is DeclarationCandidate.EffectProgram || candidate.sir.name != name) return@map step
                val sir = candidate.sir
                val blocks = sir.blocks.map blocks@ { block ->
                    val match = block.end as? SirEffectTerminator.Match ?: return@blocks block
                    assertTrue(match.observesSubject && match.dependentResult)
                    block.copy(end = SirEffectTerminator.Match(match.subject, match.subjectType, match.cases, match.join,
                        observesSubject = observes, dependentResult = dependent))
                }
                val altered = SirEffectFunction(name, sir.parameterTypes, sir.returnType, blocks, requirements = sir.arguments.requirements,
                    coreErrorType = sir.coreErrorType, measure = sir.measure)
                step.copy(candidate = candidate.copy(sir = altered))
            }
            val changed = LogicLibraryCodec.encode(image.copy(modules = mapOf("twophase" to publication.copy(steps = steps))))
            val corrupt = Files.write(root.resolve("wrong-$observes-$dependent.lymlib"), changed)
            val wrong = LogicLibraryInput.localSnapshot(corrupt, ArtifactIdentity.content(changed).hex)
            val failure = assertFailsWith<LogicInputError> {
                CompilationSession(listOf(wrong)).use { it.checkLibraryFor("twophase.run") }
            }
            assertContains(failure.message.orEmpty(), "program correspondence")
            assertContains(failure.message.orEmpty(), if (observes) "computation motive" else "at the SIR operation")
        }
        mismatch(observes = false, dependent = true)
        mismatch(observes = true, dependent = false)
    }

    @Test fun anOmittedEmptyArmNeedsTheFirstIndexToBeDisjoint() {
        val fixture = Path.of("../../tests/installed-toolchain/worker-evidence/indexed-match/nested/Receive.lym")
        val source = root.resolve("nested").createDirectories().resolve(fixture.fileName)
        val complete = Files.readString(fixture)
        val omitted = complete.replace("case Message.empty => 0", "")
        assertNotEquals(complete, omitted)
        Files.writeString(source, omitted)
        CompilationSession().use { session ->
            val selected = session.check(listOf(source), listOf(root)).selectExport("nested.caller")
            selected.owner.replay(selected.name)
            Files.writeString(source, omitted.replace("case empty: Message<A, false, Label.absent>",
                "case empty: Message<A, true, Label.at(0)>"))
            val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
            assertContains(error.message.orEmpty(), "missing constructor case 'nested.Message.empty'")
        }
    }

    @Test fun aRehashedWorkerCannotMoveAnotherConstructorIntoTheExcludedCases() {
        val fixture = Path.of("../../tests/installed-toolchain/worker-evidence/indexed-coverage/nested/Queue.lym")
        val source = Files.copy(fixture, root.resolve("nested").createDirectories().resolve(fixture.fileName))
        val archive = root.resolve("queue.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), archive) }
        Files.delete(source)
        val input = LogicLibraryInput.localSnapshot(archive, identity)
        val image = PublishedLogicLibrary.read(input).contents
        val publication = image.modules.getValue("nested")
        val name = publication.functionName("nested.take")
        CompilationSession(listOf(input)).use { compiler ->
            val selected = compiler.checkLibraryFor("nested.take").selectExport("nested.take")
            selected.owner.replay(name)
            assertEquals(emptySet(), selected.owner.axiomsOf(name))
        }
        fun corrupt(reason: String, edit: (List<SirEffectCase>) -> List<SirEffectCase>) {
            val steps = publication.steps.map { step ->
                val candidate = step.candidate
                if (candidate !is DeclarationCandidate.EffectProgram || candidate.sir.name != name) return@map step
                val sir = candidate.sir
                val blocks = sir.blocks.map blocks@ { block ->
                    val match = block.end as? SirEffectTerminator.Match ?: return@blocks block
                    assertEquals(listOf("nested.Queue.next", "nested.Queue.retry"), match.cases.map { it.constructor.value })
                    block.copy(end = SirEffectTerminator.Match(match.subject, match.subjectType, edit(match.cases), match.join))
                }
                val altered = SirEffectFunction(name, sir.parameterTypes, sir.returnType, blocks,
                    coreErrorType = sir.coreErrorType, staticCalls = sir.staticCalls)
                step.copy(candidate = candidate.copy(sir = altered))
            }
            val bytes = LogicLibraryCodec.encode(image.copy(modules = mapOf("nested" to publication.copy(steps = steps))))
            val forged = LogicLibraryInput.localSnapshot(Files.write(root.resolve("wrong.lymlib"), bytes), ArtifactIdentity.content(bytes).hex)
            val error = assertFailsWith<LogicInputError> {
                CompilationSession(listOf(forged)).use { it.checkLibraryFor("nested.take") }
            }
            assertContains(error.message.orEmpty(), "program correspondence")
            assertContains(error.message.orEmpty(), reason)
        }
        corrupt("excluded case must eliminate False") { it.dropLast(1) }
        corrupt("constructor cases") { it.reversed() }
    }

    @Test fun namedEffectArgumentsKeepTheirDeclaredUniverseConstraintPositions() {
        val file = root.resolve("Calls.lym")
        val prefix = """
            import lym.core.*
            universe u, v, w
            public inductive class Marker: Type u { case fresh: Marker }
            public fun pick(wide: Marker.{max(u, v)}, left: Marker.{u}): Nat #nothrow = 1
            public fun choose(a: Marker.{w}, b: Marker.{w + 1}): Nat #nothrow =
        """.trimIndent()
        CompilationSession().use { session ->
            fun check(call: String) {
                Files.writeString(file, "$prefix\n    $call\n")
                session.check(listOf(file))
            }
            check("pick(left = a, wide = b)")
            val bad = assertFailsWith<LogicDiagnostic> { check("pick(left = b, wide = a)") }
            assertContains(bad.message.orEmpty(), "incompatible universe arguments for 'pick'")
            assertContains(bad.message.orEmpty(), "argument 1 (Marker level 1) requires max(?1, ?2) = w")
            assertContains(bad.message.orEmpty(), "argument 2 (Marker level 1) requires ?1 = (w + 1)")
            val ambiguous = assertFailsWith<LogicDiagnostic> { check("pick(left = a, wide = a)") }
            assertContains(ambiguous.message.orEmpty(), "missing positions 2")
            check("pick.{w, 0}(left = a, wide = a)")
        }
    }

    @Test fun polymorphicCallsKeepTheActualPrecedingValueInLaterOperandTypes() {
        val providerRoot = root.resolve("provider")
        val source = providerRoot.resolve("indexed/Captured.lym")
        source.parent.createDirectories()
        Files.writeString(source, """
            package indexed
            import lym.core.*
            universe u
            public inductive class Captured<A: Type u, index: Nat>(value: A): Type u
            public fun read<A: Type u>(index: Nat, held: Captured<A,index>): A #nothrow = held.value
        """.trimIndent())
        val header = root.resolve("indexed.lymi")
        val publication = CompilationSession().use { it.publishInterface(listOf(source), listOf(providerRoot), header) }
        Files.delete(source)
        val input = LogicLibraryInput(header, publication.sha256)
        val clientRoot = root.resolve("customer")
        val client = clientRoot.resolve("consumer/Main.lym")
        client.parent.createDirectories()
        val customer = """
            package consumer
            import lym.core.*
            import indexed.*
            public fun extract(n: Nat, other: Nat, held: Captured<Nat,n>): Nat #nothrow =
                read(held = held, index = n)
        """.trimIndent()
        Files.writeString(client, customer)
        fun check() = CompilationSession(listOf(input)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = check().selectExport("consumer.extract")
        assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
        Files.writeString(client, customer.replace("index = n)", "index = other)"))
        val wrong = assertFailsWith<LogicDiagnostic> { check() }
        assertContains(wrong.message.orEmpty(), "type mismatch")
    }

    @Test fun anErasedSizeIndexDeterminesTheResultTypeAndCannotBeReturnedAsData() {
        val source = root.resolve("indexed/Keep.lym")
        source.parent.createDirectories()
        val program = """
            package indexed
            import lym.collections.array.Array
            import lym.core.*

            public fun keep<n: Size>(values: Array<Bool,n>): Array<Bool,n> #nothrow = values
            public fun relay<n: Size>(values: Array<Bool,n>): Array<Bool,n> #nothrow = keep(values)
            public fun forward(values: Array<Bool,2>): Array<Bool,2> #nothrow = keep<2>(values)
        """.trimIndent()
        Files.writeString(source, program)
        CompilationSession().use { compiler ->
            val module = compiler.check(listOf(source), listOf(root)).modules.single()
            val declared = source.functionNames()
            for (name in listOf("relay", "forward")) {
                val worker = assertNotNull(module.effectProgramOf(declared("indexed.$name")))
                val call = worker.blocks.mapNotNull { it.end as? SirEffectTerminator.Invoke }.single()
                assertEquals(declared("indexed.keep"), call.target)
                assertTrue(call.typeArguments.isEmpty())
                assertEquals(1, call.valueIndices.size)
                assertTrue(call.instance.packsValueIndices)
                assertEquals(1, call.arguments.size)
            }

            Files.writeString(source, program + "\npublic fun expose<n: Size>(): Size #nothrow = n\n")
            val rejected = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(source), listOf(root)) }
            assertContains(rejected.message.orEmpty(), "ghost")
        }
    }

    @Test fun aPureHelperInAnEffectCanReuseTheActualOrdinarySizeArgument() {
        val source = root.resolve("indexed/Length.lym")
        source.parent.createDirectories()
        Files.writeString(source, """
            package indexed
            private fun checkedLength<n: Size>(actual: Size): Size #total #transparent = n
            public fun correct(length: Size): Size #nothrow = checkedLength<length>(length)
            public fun different(length: Size, other: Size): Size #nothrow = checkedLength<length>(other)
        """.trimIndent())
        val checked = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        fun callFrom(name: String) = assertNotNull(checked.effectExecutionEntry("indexed.$name")).let { entry ->
            val call = entry.sir.blocks.mapNotNull { it.end as? SirEffectTerminator.Evaluate }
                .single { it.value is SirValue.Call }
            assertNotNull(entry.pureCallOf(call))
        }
        val call = callFrom("correct")
        assertEquals(listOf(1), call.target.runtimeParameters.map { it.sourceIndex })
        assertEquals(listOf(SirValue.Local(2)), call.arguments)
        val mismatch = assertFailsWith<CoreKernelException> { callFrom("different") }
        assertContains(mismatch.message.orEmpty(), "type index 'n' has no runtime value source")
    }

    @Test fun freezesHalfOpenSlotRangesAndReplaysTheirExactEvidence() {
        val providerRoot = root.resolve("range-provider")
        val provider = providerRoot.resolve("arrayrange/Worker.lym")
        provider.parent.createDirectories()
        val source = """
            package arrayrange
            import lym.collections.array.*
            import lym.core.*
            import lym.math.nat.order.natLe

            public class Box(var contents: Array<Nat,2>)

            public fun replaceThenRestore(box: Box, first: Index<2>, value: Nat): Unit
                #reads { box.contents[0..<2] } #modifies { box.contents[first..<2] } {
                val oldValue = box.contents.getIndexed(first)
                box.contents = box.contents.updatedIndexed(first, value)
                box.contents = box.contents.updatedIndexed(first, oldValue)
            }

            public fun forward(box: Box, lower: Nat, first: Index<2>, value: Nat): Unit
                #requires static (inside: natLe(lower,first.value.toNat))
                #reads { box.contents[0..<2] } #modifies { box.contents[lower..<2] } {
                replaceThenRestore(box, first, value)
            }
        """.trimIndent()
        Files.writeString(provider, source)
        val library = root.resolve("arrayrange.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), library) }

        Files.writeString(provider, source.replace("first..<2", "0..<1"))
        val outside = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(provider), listOf(providerRoot)) }
        }
        assertContains(outside.message.orEmpty(), "cannot prove the requested read/write permission")

        Files.writeString(provider, source.replace("first..<2", "first..<3"))
        val invalid = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(provider), listOf(providerRoot)) }
        }
        assertContains(invalid.message.orEmpty(), "lower <= upper <= array length")
        Files.delete(provider)

        val clientRoot = root.resolve("range-client")
        val client = clientRoot.resolve("use/Use.lymx")
        client.parent.createDirectories()
        Files.writeString(client, "package use\npublic import arrayrange.forward")
        val input = LogicLibraryInput.localSnapshot(library, digest)
        CompilationSession(listOf(input)).use {
            assertNotNull(it.check(listOf(client), listOf(clientRoot)).selectExport("use.forward"))
        }

        val image = PublishedLogicLibrary.read(input).contents
        val publication = image.modules.getValue("arrayrange")
        val entry = publication.functionName("arrayrange.replaceThenRestore")
        val steps = publication.steps.map { step ->
            val candidate = step.candidate
            if (candidate !is DeclarationCandidate.EffectProgram || candidate.sir.name != entry) return@map step
            val access = assertNotNull(candidate.access)
            val write = assertNotNull(access.modifies).single()
            val range = assertIs<SirAccessSelector.Range>(write.selector)
            assertEquals(SirAccessBound.Parameter(1), range.lower)
            assertEquals(SirAccessBound.Constant(BigInteger.TWO), range.upper)
            val changed = SirAccessPath(write.parameter, write.fields, range.copy(upper = SirAccessBound.Constant(BigInteger.ONE)))
            step.copy(candidate = candidate.copy(access = SirDeclaredAccess(access.reads, listOf(changed))))
        }
        val corrupt = root.resolve("changed-range.lymlib")
        val bytes = LogicLibraryCodec.encode(image.copy(modules = image.modules + ("arrayrange" to publication.copy(steps = steps))))
        Files.write(corrupt, bytes)
        val rejected = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(corrupt, ArtifactIdentity.content(bytes).hex))).use {
                it.check(listOf(client), listOf(clientRoot))
            }
        }
        assertContains(rejected.message.orEmpty(), "could not establish #reads/#modifies")
    }

    @Test fun replaysActualArraySlotRequestsAndRejectsReplacingTheirIndex() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("arraybox/Entry.lym")
        provider.parent.createDirectories()
        val source = """
            package arraybox
            import lym.collections.array.*
            import lym.core.*
            import lym.math.nat.order.Lt
            universe u

            public class Box<A: Type u, n: Size>(var contents: Array<A,n>)
            public class Holder<A: Type u, n: Size>(var current: Box<A,n>)

            public fun set<A: Type u, n: Size>(box: Box<A,n>, first: Index<n>, second: Index<n>, value: A): Unit
                #nothrow #reads {} #modifies { box.contents[first] } {
                box.contents = box.contents.updatedIndexed(first, value)
            }

            public fun setVia<A: Type u, n: Size>(holder: Holder<A,n>, first: Index<n>, second: Index<n>, value: A): Unit
                #nothrow #reads { holder.current } #modifies { holder.current.contents[first] } =
                set(holder.current, first, second, value)

            public fun get<A: Type u, n: Size>(box: Box<A,n>, index: Size): A
                #nothrow #requires static (valid: Lt<index.toNat, n.toNat>)
                #reads { box.contents[index] } #modifies {} =
                box.contents.getIndexed(Index<n>(index, valid))

            public fun getLifted<A: Type u, n: Size>(box: Box<Nat,n>, index: Index<n>, tag: A): A
                #nothrow #reads { box.contents[index] } #modifies {} {
                val slot = box.contents.getIndexed(index)
                return tag
            }

            public fun change(xs: Array<Nat,2>, first: Index<2>, second: Index<2>, value: Nat): Pair<Nat,Nat> #nothrow {
                val box = Box<Nat,2>(xs)
                box.contents = box.contents.updatedIndexed(first, value)
                return (box.contents.getIndexed(first), box.contents.getIndexed(second))
            }
        """.trimIndent()
        Files.writeString(provider, source)
        val library = root.resolve("arraybox.lymlib")
        val surface = root.resolve("arraybox-interface.lymlib")
        val (identity, published) = CompilationSession().use {
            it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), library) to
                it.publishInterface(listOf(provider), listOf(providerRoot), surface)
        }
        Files.writeString(provider, source.replace("box.contents.updatedIndexed(first, value)", "box.contents.updatedIndexed(second, value)"))
        val outside = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(provider), listOf(providerRoot)) }
        }
        assertContains(outside.message.orEmpty(), "could not establish #reads/#modifies")
        Files.delete(provider)
        val input = LogicLibraryInput.localSnapshot(library, identity)
        val image = PublishedLogicLibrary.read(input).contents
        val publication = image.modules.getValue("arraybox")
        val entry = publication.functionName("arraybox.change")
        val steps = publication.steps.map { step ->
            val candidate = step.candidate
            if (candidate !is DeclarationCandidate.EffectProgram || candidate.sir.name != entry) return@map step
            val sir = candidate.sir
            val second = sir.blocks.mapNotNull { it.end as? SirEffectTerminator.ReadArraySlot }.last()
            val blocks = sir.blocks.map { block ->
                val update = block.end as? SirEffectTerminator.WriteArraySlot
                if (update == null) block else block.copy(end = update.copy(index = second.index))
            }
            val changed = SirEffectFunction(entry, sir.parameterTypes, sir.returnType, blocks)
            step.copy(candidate = candidate.copy(sir = changed))
        }
        val changed = LogicLibraryCodec.encode(image.copy(modules = image.modules + ("arraybox" to publication.copy(steps = steps))))
        val corrupt = root.resolve("different-slot.lymlib")
        Files.write(corrupt, changed)
        val clientRoot = root.resolve("consumer")
        val client = clientRoot.resolve("use/Main.lymx")
        client.parent.createDirectories()
        Files.writeString(client, "package use\npublic import arraybox.change\npublic import arraybox.set\npublic import arraybox.get")
        val rejected = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(corrupt, ArtifactIdentity.content(changed).hex))).use {
                it.check(listOf(client), listOf(clientRoot))
            }
        }
        assertContains(rejected.message.orEmpty(), "request changes the checked array receiver, field or slot")

        CompilationSession(listOf(input)).use { session ->
            val selected = session.check(listOf(client), listOf(clientRoot)).selectExport("use.change")
            val program = assertNotNull(selected.owner.effectProgramOf(entry))
            val reads = program.blocks.mapNotNull { it.end as? SirEffectTerminator.ReadArraySlot }
            assertEquals(2, reads.size)
            val wide = assertNotNull(selected.owner.effectProgramOf(publication.functionName("arraybox.getLifted")))
            assertEquals(1, wide.blocks.count { it.end is SirEffectTerminator.ReadArraySlot })
            assertEquals(1, wide.universeParameters.size)
            val execution = assertNotNull(selected.owner.effectExecutionEntryOf(entry))
            val retainedIndex = assertNotNull(execution.arrayIndexOf(reads.first()))
            assertEquals(0, retainedIndex.valueSlot)
            val detached = reads.first().copy()
            assertNull(execution.fieldOf(detached))
            assertNull(execution.arrayIndexOf(detached))
            assertEquals(1, assertNotNull(retainedIndex.type.record).fields.size)
            val write = program.blocks.mapNotNull { it.end as? SirEffectTerminator.WriteArraySlot }.single()
            assertEquals(reads.first().index, write.index)
            assertNotEquals(reads.last().index, write.index)
        }

        val forward = clientRoot.resolve("use/Forward.lym")
        val caller = """
            package use
            import arraybox.*
            import lym.collections.array.Index
            import lym.core.*
            universe u, v
            public fun forward<A: Type v, B: Type u, n: Size>(
                holder: Holder<A,n>, first: Index<n>, second: Index<n>, value: A, tag: B
            ): B #nothrow #reads { holder.current } #modifies { holder.current.contents[first] } {
                setVia(holder, first, second, value)
                return tag
            }
        """.trimIndent()
        Files.writeString(forward, caller)
        CompilationSession(listOf(LogicLibraryInput(surface, published.sha256))).use { session ->
            session.check(listOf(forward), listOf(clientRoot))
            Files.writeString(forward, caller.replace("setVia(holder, first, second, value)", "setVia(holder, second, first, value)"))
            val wrongSlot = assertFailsWith<IllegalArgumentException> { session.check(listOf(forward), listOf(clientRoot)) }
            assertContains(wrongSlot.message.orEmpty(), "callee #modifies is not contained")
        }
    }
}
