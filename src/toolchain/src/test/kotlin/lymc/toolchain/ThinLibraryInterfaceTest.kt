package lymc.toolchain

import java.io.IOException
import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.core.CoreInterfaceEntry
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.prop
import lymc.core.termDependencies
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.elab.sourceDeclarationSpelling
import lymc.installation.CheckedExecutable
import lymc.installation.CheckedExternalEffectTarget
import lymc.installation.ImportedPureRuntimeFunction
import lymc.installation.PublishedModuleInterface
import lymc.installation.RuntimeArray
import lymc.installation.RuntimeArrayLength
import lymc.installation.RuntimeDataType
import lymc.installation.RuntimeNominalType
import lymc.installation.RuntimeParameter
import lymc.installation.RuntimeTypeParameter
import lymc.signature.NominalFieldName
import lymc.signature.RuntimeDecisionArgument
import lymc.signature.RuntimeRequirementArgument
import lymc.signature.preludeName
import lymc.sir.CallableContract
import lymc.sir.EffectEntryPath
import lymc.sir.NominalStorage
import lymc.sir.RuntimeGuardCallee
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectRegion
import lymc.sir.SirEffectTerminator
import lymc.sir.SirHeapPhase
import lymc.sir.SirHeapPost
import lymc.sir.SirHeapProjection
import lymc.sir.SirHeapReceiver
import lymc.sir.SirValue
import lymc.sir.SirValuePost
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class ThinLibraryInterfaceTest {
    @TempDir lateinit var root: Path

    @Test fun interfaceDependenciesDoNotDependOnWhichPrivateBodyImportsAPackageFirst() {
        val dir = root.resolve("ordered").createDirectories()
        val entry = dir.resolve("Api.lym")
        val helper = dir.resolve("Math.lym")
        helper.writeText("""
            package ordered
            import lym.math.nat.*
            private fun twice(n: Nat): Nat #total = plus(n,n)
        """.trimIndent())
        fun publish(name: String, extra: String, claim: String = "result == n"): LogicLibraryInput {
            entry.writeText("""
                package ordered
                $extra
                import lym.collections.array.*
                public fun id(n: Nat): Nat #total #ensures { $claim } = n
            """.trimIndent())
            val archive = root.resolve("$name.lymlib")
            return CompilationSession().use { publisher ->
                LogicLibraryInput(archive, publisher.publishInterface(listOf(entry, helper), listOf(root), archive).sha256)
            }
        }
        val original = publish("original", "")
        val moved = publish("moved", "import lym.math.nat.*")
        val weaker = publish("weaker", "", "result == result")
        assertEquals(original.sha256, moved.sha256)
        assertContentEquals(Files.readAllBytes(original.file), Files.readAllBytes(moved.file))
        assertFalse(Files.readAllBytes(original.file).contentEquals(Files.readAllBytes(weaker.file)))
        Files.delete(entry)
        Files.delete(helper)
        CompilationSession(listOf(moved)).use { it.checkLibraryFor("ordered.id") }
    }

    @Test fun publishingAnOpaqueRepresentationDoesNotDependOnTheBuildDirectory() {
        fun publish(dir: String, kind: String): ByteArray {
            val provider = root.resolve(dir)
            val source = provider.resolve("boxes").createDirectories().resolve("Box.lym")
            source.writeText("""
                package boxes
                import lym.core.*
                private class Cell<A: Type>(var item: A, val tag: $kind)
                public inductive class Box<A: Type>: Type {
                    private case pack(cell: Cell<A>): Box<A>
                }
            """.trimIndent())
            val archive = provider.resolve("interface.lymlib")
            CompilationSession().use { it.publishInterface(listOf(source), listOf(provider), archive) }
            return Files.readAllBytes(archive)
        }

        val original = publish("original", "Nat")
        assertContentEquals(original, publish("elsewhere/release", "Nat"))
        assertFalse(original.contentEquals(publish("different", "Bool")))
    }

    @Test fun privateSymbolsOfTwoRootsWithTheSameFilenameRemainDistinctAfterSnapshotReplay() {
        val roots = listOf("first", "second").map { root.resolve(it) }
        val providers = roots.mapIndexed { i, dir ->
            dir.resolve("cells").createDirectories().resolve("Cell.lymx").also { source ->
                source.writeText("""
                    package cells
                    private fun hidden(): Nat #transparent = $i
                    public fun read$i(): Nat #transparent = hidden()
                """.trimIndent())
            }
        }
        val archive = root.resolve("cells.snapshot")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(providers, roots, archive) }
        providers.forEach { Files.delete(it) }
        val clientRoot = root.resolve("consumer")
        val client = clientRoot.resolve("use").createDirectories().resolve("Client.lymx")
        val source = """
            package use
            import cells.*
            public theorem first(): read0() == 0 by proof { @exact(refl) }
            public theorem second(): read1() == 1 by proof { @exact(refl) }
        """.trimIndent()
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(archive, digest))).use { compiler ->
            client.writeText(source)
            val claim = compiler.check(listOf(client), listOf(clientRoot)).selectExport("use.second")
            claim.owner.replay(claim.name)
            client.writeText(source.replace("read1() == 1", "read0() == 1"))
            assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
        }
    }

    @Test fun publishedCurriedFunctionsKeepDistinctParameterGroupsAcrossAnAlias() {
        val provider = root.resolve("api/Choose.lymx")
        provider.parent.createDirectories()
        provider.writeText("""
            package api
            public fun together(x: Nat)(y: Nat, z: Nat): Nat = z
            public fun separately(x: Nat)(y: Nat)(z: Nat): Nat = z
        """.trimIndent())
        val archive = root.resolve("choose.lymlib")
        val input = CompilationSession().use { publisher ->
            LogicLibraryInput(archive, publisher.publishInterface(listOf(provider), listOf(root), archive).sha256)
        }
        Files.delete(provider)

        val client = root.resolve("use/Main.lymx")
        client.parent.createDirectories()
        val source = """
            package use
            import api.together as choose
            import api.separately
            public fun first(): Nat = choose(0)(1, 2)
            public fun second(): Nat = separately(0)(1)(2)
        """.trimIndent()
        CompilationSession(listOf(input)).use { compiler ->
            client.writeText(source)
            compiler.check(listOf(client), listOf(root))
            // Both types have the same nested Pi structure. Only the source interface distinguishes these calls.
            val regrouped = listOf(
                "choose(0)(1, 2)" to "choose(0)(1)(2)",
                "separately(0)(1)(2)" to "separately(0)(1, 2)",
            )
            for ((before, after) in regrouped) {
                client.writeText(source.replace(before, after))
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
                assertContains(failure.message.orEmpty(), "parameter group")
            }
        }
    }

    @Test fun importedFunctionTypeAliasesRetainTheirGroupingAcrossRenames() {
        val provider = root.resolve("api/Functions.lymx")
        provider.parent.createDirectories()
        provider.writeText("""
            package api
            public type Curried = Nat -> Nat -> Nat
            public type Together<A> = (A, A) -> A
        """.trimIndent())
        val archive = root.resolve("functions.lymlib")
        val input = CompilationSession().use { publisher ->
            LogicLibraryInput(archive, publisher.publishInterface(listOf(provider), listOf(root), archive).sha256)
        }
        Files.delete(provider)
        val client = root.resolve("use/Main.lymx")
        client.parent.createDirectories()
        val source = """
            package use
            import api.Curried
            import api.Together as Both
            public fun first(f: Curried): Nat = f(1)(2)
            public fun second(g: Both<Nat>): Nat = g(1, 2)
            public fun saved(g: Both<Nat>): Nat { val h: Curried = { x -> { y -> g(x, y) } }; return h(1)(2) }
        """.trimIndent()
        CompilationSession(listOf(input)).use { compiler ->
            client.writeText(source)
            compiler.check(listOf(client), listOf(root))
            for ((before, after) in listOf(
                "f(1)(2)" to "f(1, 2)", "g(1, 2)" to "g(1)(2)", "h(1)(2)" to "h(1, 2)",
                "val h: Curried = { x -> { y -> g(x, y) } }" to "val h: Curried = g",
            )) {
                client.writeText(source.replace(before, after))
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
                assertContains(failure.message.orEmpty(), "parameter group")
            }
        }
    }

    @Test fun publishingUsesThePreviouslyCheckedImplementation() {
        val source = root.resolve("api/Inc.lym")
        Files.createDirectories(source.parent)
        Files.writeString(source, "package api\npublic fun id(n: Nat): Nat #total = n")
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root)).selectExport("api.id")
            val output = root.resolve("inc.lymi")
            val (digest, after) = session.publishExecutables(listOf(source), listOf(root), output, entries = listOf("api.id")) { targets ->
                assertIs<CheckedExecutable.Pure>(targets.programs.getValue(checked.name.value)).program
            }
            val before = assertIs<CheckedExecutable.Pure>(checked.executable()).program
            assertSame(before.sir, after.sir)
            val publishedBytes = Files.readAllBytes(output)
            val repeated = session.publishInterface(listOf(source), listOf(root), output)
            assertEquals(digest, repeated.sha256)
            assertContentEquals(publishedBytes, Files.readAllBytes(output))
        }
    }

    @Test fun indexedConstructorsKeepOrdinaryFieldsAndEraseTheirAuthoredIndicesAfterPublication() {
        val provider = root.resolve("api/Series.lym")
        provider.parent.createDirectories()
        provider.writeText("""
            package api
            import lym.core.*
            universe u
            public inductive class Series<A: Type u, size: Nat>: Type u {
                case empty: Series<A, Nat.Zero>
                case push<n: Nat>(item: A, rest: Series<A,n>): Series<A, Nat.Succ(n)>
                case marked(stamp: Nat): Series<A,stamp>
            }
        """.trimIndent())
        val archive = root.resolve("series.lymi")
        val input = CompilationSession().use { publisher ->
            LogicLibraryInput(archive, publisher.publishInterface(listOf(provider), listOf(root), archive).sha256)
        }
        Files.delete(provider)
        val client = root.resolve("use/Main.lym")
        client.parent.createDirectories()
        val source = """
            package use
            import api.Series
            public fun sample(n: Nat): Series<Nat,1> #total = Series.push<Nat,0>(n,Series.empty<Nat>)
        """.trimIndent()
        client.writeText(source)
        CompilationSession(listOf(input)).use { compiler ->
            val checked = compiler.check(listOf(client), listOf(root)).selectExport("use.sample")
            val function = assertNotNull(checked.owner.programOf(checked.name)).prepare().function
            val layout = assertNotNull(assertIs<RuntimeDataType>(function.resultType).variant)
            val push = layout.constructors.single { it.name == LName("api.Series.push") }
            assertEquals(1, push.staticFieldCount)
            assertEquals(listOf(1, 2), push.fields.map { it.sourceIndex })
            assertEquals(listOf(0), layout.constructors.single { it.name == LName("api.Series.marked") }.fields.map { it.sourceIndex })
            val created = function.construction(assertIs<SirValue.Constructor>(function.sir.returned), function.valueScope)
            assertEquals(2, created.operands.size)
            client.writeText(source.replace("Series<Nat,1>", "Series<Nat,2>"))
            assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
        }
    }

    @Test fun importedTransparentEquationsRetainHiddenSupportWithoutExportingItsNames() {
        val provider = root.resolve("api/Rules.lymx")
        provider.parent.createDirectories()
        provider.writeText("""
            package api
            import lym.core.*
            import lym.logic.And
            private ghost fun witness(n: Nat): Prop #transparent = n == n
            internal ghost fun premise(n: Nat): Prop #transparent = And<witness(n),True>
            public ghost fun allowed(n: Nat): Prop #transparent = premise(n)
            internal ghost fun separate(n: Nat): Prop #transparent = n == 1
            public ghost fun other(n: Nat): Prop #transparent = separate(n)
        """.trimIndent())
        val archive = root.resolve("rules.lymlib")

        val client = root.resolve("use/Main.lymx")
        client.parent.createDirectories()
        val source = """
            package use
            import lym.core.*
            import lym.logic.And
            import api.allowed
            public theorem accepted(n: Nat): allowed(n) by proof { @exact(And(eqRefl(n),True.intro)) }
            public ghost fun view(n: Nat): Prop #transparent = allowed(n)
        """.trimIndent()
        client.writeText(source)
        val providerInput = CompilationSession().use { publisher ->
            val accepted = publisher.check(listOf(client, provider), listOf(root)).selectExport("use.accepted")
            accepted.owner.replay(accepted.name)
            LogicLibraryInput(archive, publisher.publishInterface(listOf(provider), listOf(root), archive).sha256)
        }
        Files.delete(provider)

        val clientArchive = root.resolve("client.lymlib")
        val published = CompilationSession(listOf(providerInput)).use { compiler ->
            val accepted = compiler.check(listOf(client), listOf(root)).selectExport("use.accepted")
            accepted.owner.replay(accepted.name)
            assertEquals(emptySet(), accepted.owner.axiomsOf(accepted.name))
            for (hidden in listOf("premise", "api.premise", "witness", "api.witness")) {
                client.writeText(source.replace("allowed(n)", "$hidden(n)"))
                val rejected = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
                assertContains(rejected.message.orEmpty(), "unknown logical name")
            }
            client.writeText(source)
            LogicLibraryInput(clientArchive, compiler.publishInterface(listOf(client), listOf(root), clientArchive).sha256)
        }
        val contents = PublishedLogicLibrary.read(published).contents
        val module = contents.modules.getValue("use")
        val surface = assertNotNull(module.surface)
        val view = surface.core.filterIsInstance<CoreInterfaceEntry.Definition>()
            .single { it.declaration.name == LName("use.view") }
        val forged = LymTerm.Let(view.declaration.type, LymTerm.Const(LName("api.allowed")), LymTerm.Const(LName("api.separate")))
        val invalidSurface = PublishedModuleInterface(
            surface.core.map { if (it === view) CoreInterfaceEntry.Definition(view.declaration.copy(value = forged)) else it },
            surface.effects, surface.signatures, surface.accessors, surface.ghostParameters, surface.nominalClasses,
            surface.pureNominalOwners, surface.purePostconditions)
        val invalid = root.resolve("invisible-support.lymlib")
        Files.write(invalid, LogicLibraryCodec.encode(contents.copy(modules = mapOf("use" to module.copy(surface = invalidSurface)))))
        CompilationSession(listOf(providerInput, LogicLibraryInput(invalid, ArtifactIdentity.file(invalid).hex))).use { compiler ->
            val rejected = assertFailsWith<LogicInputError> { compiler.checkLibraryFor("use.view") }
            assertContains(rejected.message.orEmpty(), "declaration 'api.separate' is not visible")
        }
    }

    @Test fun rewritingInsideAnArgumentDoesNotExposeTheWrappersPrivateProof() {
        val provider = root.resolve("api/Observed.lymx")
        provider.parent.createDirectories()
        provider.writeText("""
            package api

            import lym.core.*

            private theorem stamp(n: Nat): n == n by proof { @exact(refl) }

            public ghost fun retain(n: Nat, h: n == n): Nat = n
            public ghost fun observed(n: Nat): Nat #transparent = retain(n, stamp(n))
            public ghost fun read(n: Nat): Nat = n
        """.trimIndent())
        val client = root.resolve("client/Example.lymx")
        client.parent.createDirectories()
        val source = """
            package client

            import lym.core.*
            import api.observed
            import api.read

            public theorem forward(x: Nat, y: Nat, h: read(x) == y): observed(read(x)) == observed(y) by proof {
                @rewrite(h)
                @exact(refl)
            }
            public theorem backward(x: Nat, y: Nat, h: read(y) == read(x)): observed(read(x)) == observed(read(y)) by proof {
                @rewriteBack(h)
                @exact(refl)
            }
        """.trimIndent()
        client.writeText(source)
        val archive = root.resolve("observations.lymlib")
        val input = CompilationSession().use { publisher ->
            val checked = publisher.check(listOf(client, provider), listOf(root))
            for (name in listOf("client.forward", "client.backward")) {
                val theorem = checked.selectExport(name)
                theorem.owner.replay(theorem.name)
            }
            LogicLibraryInput(archive, publisher.publishInterface(listOf(provider), listOf(root), archive).sha256)
        }
        Files.delete(provider)
        CompilationSession(listOf(input)).use { compiler ->
            val checked = compiler.check(listOf(client), listOf(root))
            for (name in listOf("client.forward", "client.backward")) {
                val theorem = checked.selectExport(name)
                theorem.owner.replay(theorem.name)
                assertEquals(emptySet(), theorem.owner.axiomsOf(theorem.name))
            }
            client.writeText(source.replaceFirst("@exact(refl)", "@exact(api.stamp(observed(y)))"))
            val hidden = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
            assertContains(hidden.message.orEmpty(), "unknown logical name")
            client.writeText(source.replaceFirst("observed(y)", "observed(x)"))
            assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
        }
    }

    @Test fun dependentPublicEquationsReduceRecordFieldsAfterPublication() {
        val provider = root.resolve("api/Pairing.lymx")
        provider.parent.createDirectories()
        provider.writeText("""
            package api
            import lym.core.*
            public inductive class Selected(chosen: Nat, other: Nat)
            public ghost fun choose(x: Selected): Nat #transparent = x.chosen
            public ghost fun evidence(value: Nat): choose(Selected(value,0)) == value #transparent = eqRefl(value)
        """.trimIndent())
        val archive = root.resolve("pairing.lymi")
        val input = CompilationSession().use { publisher ->
            LogicLibraryInput(archive, publisher.publishInterface(listOf(provider), listOf(root), archive).sha256)
        }
        Files.delete(provider)

        val client = root.resolve("use/Main.lymx")
        client.parent.createDirectories()
        val source = """
            package use
            import lym.core.*
            import api.*
            public theorem accepted(value: Nat): choose(Selected(value,0)) == value by proof { @exact(refl) }
        """.trimIndent()
        client.writeText(source)
        CompilationSession(listOf(input)).use { compiler ->
            val accepted = compiler.check(listOf(client), listOf(root)).selectExport("use.accepted")
            assertEquals(emptySet(), accepted.owner.replayDependencies(accepted.name).axioms)
            client.writeText(source.replace("choose(Selected(value,0))", "Selected(value,0).other"))
            assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
        }
    }

    @Test fun anOverrideAndBothCallFormsUseTheThinSlotsStaticPremise() {
        val provider = root.resolve("api/Counter.lym")
        provider.parent.createDirectories()
        provider.writeText("""
            package api
            public ghost fun agrees(left: Nat, right: Nat): Prop #transparent = left == right
            public open class Counter(val marker: Nat) {
                public open fun keep(first: Nat, second: Nat): Nat #nothrow
                    #requires static { equal: agrees(first, second) } = first
            }
        """.trimIndent())
        val archive = root.resolve("counter.lymlib")
        val digest = CompilationSession().use { it.publishInterface(listOf(provider), listOf(root), archive).sha256 }
        Files.delete(provider)

        val client = root.resolve("use/Main.lym")
        client.parent.createDirectories()
        val source = """
            package use
            import api.Counter
            public class Child(mark: Nat) : Counter(mark) {
                public override fun keep(equal: Nat, chosen: Nat): Nat #nothrow {
                    check { equal == chosen }
                    return chosen
                }
            }
            public fun direct(counter: Child, x: Nat, y: Nat): Nat
                #requires static { directEvidence: x == y } = counter.keep(x, y)
            public fun bound(counter: Counter, x: Nat, y: Nat): Nat
                #requires static { boundEvidence: x == y } {
                val captured = counter.keep
                return captured(x, y)
            }
            public fun allocated(n: Nat): Nat #nothrow {
                val counter: Counter = Child(0)
                val captured = counter.keep
                val direct = counter.keep(n, n)
                return captured(n, n)
            }
            public fun imported(n: Nat): Nat #nothrow {
                val counter = Counter(n)
                val captured = counter.keep
                val direct = counter.keep(n, n)
                return captured(direct, direct)
            }
            public fun onlyBind(counter: Counter, n: Nat): Nat #nothrow #reads {} #modifies {} {
                val captured = counter.keep
                return n
            }
        """.trimIndent()
        CompilationSession(listOf(LogicLibraryInput(archive, digest))).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(root))
            val child = checked.selectExport("use.Child.keep")
            val signature = assertNotNull(child.owner.effectInterfaceOf(child.name))
            assertEquals(listOf("this", "equal", "chosen"), signature.parameterNames)
            assertEquals(listOf("equal"), signature.callSignature.requirements.map { it.name })
            for (name in listOf("allocated", "imported", "onlyBind")) {
                val entry = checked.selectExport("use.$name")
                entry.owner.replay(entry.name)
            }

            for (evidence in listOf("directEvidence", "boundEvidence")) {
                client.writeText(source.replace("#requires static { $evidence: x == y } ", ""))
                val rejected = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
                assertContains(rejected.message.orEmpty(), "missing static evidence for precondition 'equal' of 'api.Counter.keep'")
            }
            client.writeText(source.replace("chosen: Nat): Nat #nothrow {",
                "chosen: Nat): Nat #nothrow #requires static { chosen == 0 } {"))
            val stronger = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
            assertContains(stronger.message.orEmpty(), "a virtual override inherits the slot's checked preconditions")
            client.writeText(source.replace("return n\n}", "return captured(n, n)\n}"))
            val withoutSlotAccess = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
            val message = withoutSlotAccess.message.orEmpty()
            assertContains(message, "program '${client.functionName("use.onlyBind")}' could not establish #reads/#modifies")
            assertContains(message, "virtual slot 'api.Counter.keep' needs signed direct #reads and #modifies ranges")
        }
    }

    @Test fun aPublishedMutableFieldCanReferToItsOwnClass() {
        val provider = root.resolve("api/Links.lym")
        provider.parent.createDirectories()
        provider.writeText("""
            package api
            import lym.core.*
            public class Link(var next: Option<Link>)
            public fun make(): Link #nothrow = Link(Option.none<Link>)
        """.trimIndent())
        val archive = root.resolve("links.lymlib")
        val digest = CompilationSession().use { publisher ->
            publisher.publishInterface(listOf(provider), listOf(root), archive).sha256
        }
        Files.delete(provider)

        val client = root.resolve("use/Main.lym")
        client.parent.createDirectories()
        client.writeText("""
            package use
            import lym.core.*
            import api.Link
            import api.make
            public fun cycle(): Bool #nothrow {
                val link = make()
                link.next = Option.some<Link>(link)
                when (link.next) {
                    case Option.none => { return false }
                    case Option.some(node) => { return sameRef(node,link) }
                }
            }
        """.trimIndent())
        CompilationSession(listOf(LogicLibraryInput(archive, digest))).use { compiler ->
            val checked = compiler.check(listOf(client), listOf(root))
            val link = LName("api.Link")
            val published = compiler.checkLibraryFor(link.value).modules.single { link in it.exports }
            val layout = assertNotNull(published.nominalClassOf(link))
            val field = layout.fields.single()
            assertEquals("next", field.spelling)
            assertContains(termDependencies(field.type, null), link)
            val cycle = checked.selectExport("use.cycle")
            cycle.owner.replay(cycle.name)
            assertEquals(emptySet(), cycle.owner.axiomsOf(cycle.name))
        }
    }

    @Test fun aPublishedHeapPostUsesTheActualReturnedReceiver() {
        val provider = root.resolve("api/Cells.lym")
        provider.parent.createDirectories()
        val source = """
            package api
            import lym.core.*
            public class Cell(var payload: Nat)
            public fun make(value: Nat): Cell #nothrow #ensures { result.payload == value } = Cell(value)
        """.trimIndent()
        val archive = root.resolve("cells.lymlib")
        val input = CompilationSession().use { publisher ->
            provider.writeText(source.replace("= Cell(value)", "= Cell(0)"))
            val wrong = assertFailsWith<LogicDiagnostic> { publisher.check(listOf(provider), listOf(root)) }
            assertContains(wrong.message.orEmpty(), "could not establish #ensures")
            provider.writeText(source)
            LogicLibraryInput(archive, publisher.publishInterface(listOf(provider), listOf(root), archive).sha256)
        }
        Files.delete(provider)

        val client = root.resolve("use/Main.lym")
        client.parent.createDirectories()
        client.writeText("""
            package use
            import lym.core.*
            import api.Cell
            import api.make
            public fun forward(value: Nat): Cell #nothrow #ensures { result.payload == value } = make(value)
        """.trimIndent())
        CompilationSession(listOf(input)).use { compiler ->
            val forward = compiler.check(listOf(client), listOf(root)).selectExport("use.forward")
            forward.owner.replay(forward.name)
            assertEquals(emptySet(), forward.owner.axiomsOf(forward.name))
        }

        val contents = PublishedLogicLibrary.read(input).contents
        val module = contents.modules.getValue("api")
        val surface = assertNotNull(module.surface)
        val make = surface.effects.single()
        val contract = make.contract
        val post = assertIs<SirHeapPost>(contract.postconditions.single())
        val observation = post.observations.single()
        assertEquals(SirHeapReceiver.Result, observation.receiver)
        val forged = post.copy(observations = listOf(observation.copy(phase = SirHeapPhase.ENTRY)))
        val altered = make.copy(contract = CallableContract.effect(contract.type, contract.signature, contract.guarantees,
            contract.access, listOf(forged), contract.exceptions, contract.entryObservations))
        val invalidSurface = PublishedModuleInterface(surface.core, listOf(altered), surface.signatures, surface.accessors,
            surface.ghostParameters, surface.nominalClasses, surface.pureNominalOwners, surface.purePostconditions)
        val invalid = root.resolve("entry-result.lymlib")
        Files.write(invalid, LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to module.copy(surface = invalidSurface)))))
        CompilationSession(listOf(LogicLibraryInput(invalid, ArtifactIdentity.file(invalid).hex))).use { compiler ->
            val rejected = assertFailsWith<LogicInputError> { compiler.checkLibraryFor("api.make") }
            assertContains(rejected.message.orEmpty(), "result heap observations require the normal exit")
        }
    }

    @Test fun aLocalSnapshotIsCheckedAtItsHeapWithoutPublishingTermination() {
        val source = root.resolve("api/Snapshot.lym")
        source.parent.createDirectories()
        val program = """
            package api
            import lym.core.*
            public class Cell(var payload: Nat)
            public fun make(value: Nat): Cell #nothrow {
                val cell = Cell(value)
                ghost val saved = cell.payload
                cell.payload = 0
                check { saved == value } by proof { @exact(refl) }
                return cell
            }
        """.trimIndent()
        val archive = root.resolve("local.lymlib")
        val name = source.functionName("api.make", program)
        val input = CompilationSession().use { publisher ->
            source.writeText(program.replace("ghost val saved = cell.payload\n    cell.payload = 0", "cell.payload = 0\n    ghost val saved = cell.payload"))
            val wrong = assertFailsWith<LogicDiagnostic> { publisher.check(listOf(source), listOf(root)) }
            assertContains(wrong.message.orEmpty(), "heap reflexivity failed for the actual observations")
            source.writeText(program)
            val checked = publisher.check(listOf(source), listOf(root)).selectExport(name.value)
            val body = assertNotNull(checked.owner.effectProgramOf(name))
            assertTrue(effectTerminators(body.blocks).none { it is SirEffectTerminator.ReadField })
            assertFalse(assertNotNull(checked.owner.effectInterfaceOf(name)).terminating)
            val digest = publisher.writeLocalBuildSnapshot(listOf(source), listOf(root), archive)
            LogicLibraryInput.localSnapshot(archive, digest)
        }
        Files.delete(source)

        CompilationSession(listOf(input)).use { compiler ->
            val checked = compiler.checkLibraryFor(name.value).selectExport(name.value)
            assertFalse(assertNotNull(checked.owner.effectInterfaceOf(name)).terminating)
            val replay = checked.owner.replayDependencies(name)
            assertTrue(name.child("\$heapProof") in replay.certificates)
            assertTrue(replay.axioms.isEmpty())
        }
    }

    @Test fun publicVirtualAdmissionsFollowTheThinSignatureAcrossWorkerReplacement() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("api")).resolve("Base.lym")
        val authored = """
            package api
            public open class Base(val marker: Nat, var value: Nat) {
                public open fun left(): Nat #nothrow = this.value
                public open fun right(): Nat #nothrow = this.marker
            }
            public fun forward(receiver: Base): Nat #nothrow {
                val alias = receiver
                val captured = alias.left
                return captured()
            }
        """.trimIndent()
        val forward = provider.functionName("api.forward", authored)
        val archives = listOf(root.resolve("original.lymi"), root.resolve("replacement.lymi"))
        val digests = CompilationSession().use { session ->
            val publications = archives.zip(listOf(authored, authored.replace("alias.left", "alias.right"))).map { (archive, program) ->
                provider.writeText(program)
                val entry = session.check(listOf(provider), listOf(providerRoot)).selectExport(forward.value)
                val normal = assertNotNull(entry.owner.localDeclarationEvidence(forward.child("\$normalExits")))
                val publication = session.publishInterface(listOf(provider), listOf(providerRoot), archive)
                normal.type to publication.sha256
            }
            assertEquals(publications[0], publications[1])
            publications.map { (_, digest) -> digest }
        }
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        client.writeText("""
            package use
            import api.Base
            import api.forward

            public fun allocated(n: Nat): Nat #nothrow {
                val receiver = Base(n,0)
                return forward(receiver)
            }
            public fun fromParameter(receiver: Base): Nat #nothrow {
                val alias = receiver
                return forward(alias)
            }
            public fun ordinary(receiver: Base): Nat = forward(receiver)
        """.trimIndent())
        for ((archive, digest) in archives.zip(digests)) {
            CompilationSession(listOf(LogicLibraryInput(archive, digest))).use { session ->
                val checked = session.check(listOf(client), listOf(clientRoot))
                for (spelling in listOf("allocated", "fromParameter")) {
                    val entry = checked.selectExport("use.$spelling")
                    val replay = entry.owner.replayDependencies(entry.name)
                    assertContains(replay.certificates.keys, entry.name.child("\$normalExits"))
                    assertNull(replay.certificates[forward.child("\$normalExits")])
                    assertTrue(replay.axioms.isEmpty())
                }
            }
        }
    }

    @Test fun explicitValuePostProofUsesTheActualNormalReply() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("api")).resolve("Stored.lym")
        val source = """
            package api
            import lym.core.*
            public inductive class Stored<n: Nat>(value: Nat, same: value == n): Type
            public fun preserve<n: Nat>(input: Stored<n>, unrelated: Nat, early: Bool): Stored<n> #nothrow
                #ensures {result.value == n} by proof { @exact(result.same) } {
                if (early) { return input }
                return input
            }
        """.trimIndent()
        val archive = root.resolve("stored.lymi")
        val input = CompilationSession().use { session ->
            provider.writeText(source.replace("@exact(result.same)", "@exact(eqRefl(unrelated))"))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(provider), listOf(providerRoot)) }
            provider.writeText(source)
            val stored = session.check(listOf(provider), listOf(providerRoot)).selectExport("api.preserve")
            val replay = stored.owner.replayDependencies(stored.name)
            assertContains(replay.certificates.keys, stored.name.child("\$valuePost\$0"))
            LogicLibraryInput(archive, session.publishInterface(listOf(provider), listOf(providerRoot), archive).sha256)
        }
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Main.lym")
        client.writeText("""
            package use
            import lym.core.*
            import api.*
            public fun relay(input: Stored<Nat.Zero>, unrelated: Nat): Stored<Nat.Zero> #nothrow
                #ensures {result.value == Nat.Zero} = preserve<Nat.Zero>(input,unrelated,true)
        """.trimIndent())
        CompilationSession(listOf(input)).use { compiler ->
            val relay = compiler.check(listOf(client), listOf(clientRoot)).selectExport("use.relay")
            val replay = relay.owner.replayDependencies(relay.name)
            assertContains(replay.certificates.keys, relay.name.child("\$valuePost\$0"))
            assertTrue(replay.axioms.isEmpty())
        }
    }

    @Test fun wholeReceiverFootprintsUseThePublishedAllocationAddress() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("api")).resolve("Box.lym")
        provider.writeText("""
            package api
            import lym.core.*
            public class Box<A: Type>(var value: A)
            public fun keep<A: Type>(box: Box<A>, value: A): A #nothrow
                #reads {box} #modifies {box} #ensures {box.value == result} {
                box.value = value
                return box.value
            }
        """.trimIndent())
        val archive = root.resolve("box.lymi")
        val input = CompilationSession().use { session ->
            LogicLibraryInput(archive, session.publishInterface(listOf(provider), listOf(providerRoot), archive).sha256)
        }
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Main.lym")
        val source = """
            package use
            import lym.core.*
            import api.*
            public fun relay<A: Type>(left: Box<A>, right: Box<A>, value: A): A #nothrow
                #reads {left,right} #modifies {left,right} #ensures {left.value == result} = keep(left, value)
        """.trimIndent()
        CompilationSession(listOf(input)).use { compiler ->
            client.writeText(source)
            val entry = compiler.check(listOf(client), listOf(clientRoot)).selectExport("use.relay")
            val replay = entry.owner.replayDependencies(entry.name)
            assertContains(replay.certificates.keys, entry.name.child("\$dataAccess"))
            assertTrue(replay.axioms.isEmpty())
            for (writes in listOf("left.value,right", "right")) {
                client.writeText(source.replace("#modifies {left,right}", "#modifies {$writes}"))
                val denied = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
                assertContains(denied.message.orEmpty(), "callee #modifies is not contained")
            }
            client.writeText("""
                package use
                import lym.core.*
                import api.*
                public fun relay<A: Type>(outer: Box<Box<A>>, value: A): A #nothrow
                    #reads {outer} #modifies {outer} = keep(outer.value, value)
            """.trimIndent())
            val escaped = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(escaped.message.orEmpty(), "callee #reads is not contained")
        }
    }

    @Test fun virtualRepliesKeepTheirActualArgumentAfterPublication() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("api")).resolve("Slot.lym")
        provider.writeText("""
            package api
            import lym.core.*
            public inductive class Stored<n: Nat>(value: Nat, same: value == n): Type
            public open class Slot(val marker: Nat) {
                public open fun store(n: Nat): Stored<n> #nothrow #terminating = Stored<n>(n,eqRefl(n))
            }
        """.trimIndent())
        val archive = root.resolve("slot.lymi")
        val input = CompilationSession().use { session ->
            LogicLibraryInput(archive, session.publishInterface(listOf(provider), listOf(providerRoot), archive).sha256)
        }
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Main.lym")
        val source = """
            package use
            import lym.core.*
            import api.*
            public fun direct(view: Slot,n: Nat): Stored<n> #nothrow #terminating = view.store(n)
            public fun bound(view: Slot,n: Nat): Stored<n> #nothrow #terminating {
                val captured: fun(x: Nat): Stored<x> #nothrow = view.store
                return captured(n)
            }
            public fun observed(view: Slot,n: Nat): Stored<n> #nothrow #terminating
                #ensures {result.value == n} by proof { @exact(result.same) } {
                val captured: fun(x: Nat): Stored<x> #nothrow = view.store
                return captured(n)
            }
        """.trimIndent()
        CompilationSession(listOf(input)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            for (name in listOf("direct", "bound", "observed")) {
                val entry = checked.selectExport("use.$name")
                val replay = entry.owner.replayDependencies(entry.name)
                assertContains(replay.certificates.keys, entry.name.child("\$termination"))
                if (name == "observed") assertContains(replay.certificates.keys, entry.name.child("\$valuePost\$0"))
                assertTrue(replay.axioms.isEmpty())
            }
            client.writeText(source.replace("Stored<x> #nothrow", "Stored<Nat.Zero> #nothrow"))
            val changedAnnotation = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(changedAnnotation.message.orEmpty(), "type mismatch")
        }
    }

    @Test fun anOverrideChecksTheAppliedThinSlotAccessAndResultContract() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("api")).resolve("Slot.lym")
        provider.writeText("""
            package api
            import lym.core.*
            universe u
            public open class Slot<A: Type u>(var current: A) {
                public open fun store(next: A): A #terminating #nothrow #reads {this} #modifies {this.current}
                    #ensures {result == next} {
                    this.current = next
                    return next
                }
            }
        """.trimIndent())
        val archive = root.resolve("slot.lymi")
        val input = CompilationSession().use { session ->
            LogicLibraryInput(archive, session.publishInterface(listOf(provider), listOf(providerRoot), archive).sha256)
        }
        Files.delete(provider)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Main.lym")
        val source = """
            package use
            import lym.core.*
            import api.*
            public class Marked(initial: Nat, var other: Nat): Slot<Nat>(initial) {
                public override fun store(next: Nat): Nat #terminating #nothrow #reads {} #modifies {this.current}
                    #ensures {result == next} {
                    this.current = next
                    return next
                }
            }
            public fun relay(view: Slot<Nat>, next: Nat): Nat #terminating #nothrow {
                val saved: fun(n: Nat): Nat #nothrow = view.store
                return saved(next)
            }
            public fun run(next: Nat): Nat #nothrow {
                val installed = Marked(5, 11)
                val view: Slot<Nat> = installed
                return relay(view,next)
            }
        """.trimIndent()
        CompilationSession(listOf(input)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            val member = checked.selectExport("use.Marked.store")
            assertTrue(member.owner.replayDependencies(member.name).axioms.isEmpty())
            val relay = checked.selectExport("use.relay")
            val replay = relay.owner.replayDependencies(relay.name)
            assertContains(replay.certificates.keys, relay.name.child("\$termination"))
            assertTrue(replay.axioms.isEmpty())

            client.writeText(source.replace("#modifies {this.current}", "#modifies {this.current,this.other}"))
            val wider = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(wider.message.orEmpty(), "cannot widen the declared modifies range")

            client.writeText(source.replace("#ensures {result == next}", "#ensures {result == Nat.Zero}")
                .replace("return next", "return Nat.Zero"))
            val weaker = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(weaker.message.orEmpty(), "cannot prove virtual result satisfies the public ensures")

            client.writeText(source.replace("val view: Slot<Nat> = installed", "val view: Slot<Bool> = installed"))
            val wrongParent = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(wrongParent.message.orEmpty(), "type mismatch")
        }
    }

    @Test fun aPublicVirtualRequirementUsesTheActualStableReceiver() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("api")).resolve("Gate.lym")
        provider.writeText("""
            package api
            import lym.core.*
            universe u
            public open class Gate<A: Type u>(val accepted: A, var latest: A) {
                public open fun submit(next: A): A #terminating #nothrow #reads {} #modifies {this}
                    #requires static {next == this.accepted} {
                    this.latest = next
                    return next
                }
            }
        """.trimIndent())
        val archive = root.resolve("gate.lymi")
        val input = CompilationSession().use { session ->
            LogicLibraryInput(archive, session.publishInterface(listOf(provider), listOf(providerRoot), archive).sha256)
        }
        Files.delete(provider)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Main.lym")
        val source = """
            package use
            import lym.core.*
            import api.*
            public class Journal(initial: Nat, var visits: Nat): Gate<Nat>(initial,initial) {
                public override fun submit(next: Nat): Nat #terminating #nothrow #reads {} #modifies {this.latest}
                    #requires static {next == next} {
                    this.latest = next
                    return next
                }
            }
            public fun admit(view: Gate<Nat>, other: Gate<Nat>): Nat #terminating #nothrow = view.submit(view.accepted)
            public fun arbitrary(view: Journal, next: Nat): Nat #terminating #nothrow = view.submit(next)
            public fun bounded(view: Gate<Nat>, other: Gate<Nat>): Nat #nothrow
                #reads {view} #modifies {view} {
                val accepted = view.accepted
                return view.submit(accepted)
            }
        """.trimIndent()
        CompilationSession(listOf(input)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            for (name in listOf("admit", "arbitrary")) {
                val entry = checked.selectExport("use.$name")
                val replay = entry.owner.replayDependencies(entry.name)
                assertContains(replay.certificates.keys, entry.name.child("\$termination"))
                assertTrue(replay.axioms.isEmpty())
            }
            val bounded = checked.selectExport("use.bounded")
            val access = bounded.owner.replayDependencies(bounded.name)
            assertContains(access.certificates.keys, bounded.name.child("\$dataAccess"))
            assertTrue(access.axioms.isEmpty())

            for (writes in listOf("other", "view.latest")) {
                client.writeText(source.replace("#modifies {view}", "#modifies {$writes}"))
                val denied = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
                assertContains(denied.message.orEmpty(), "cannot prove callee #modifies is contained")
            }
            client.writeText(source.replace("val accepted = view.accepted", "val accepted = other.accepted"))
            val savedFromWrongObject = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(savedFromWrongObject.message.orEmpty(), "missing static evidence for precondition")

            client.writeText(source.replace("view.submit(view.accepted)", "view.submit(other.accepted)"))
            val wrongReceiver = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(wrongReceiver.message.orEmpty(), "missing static evidence for precondition")

            client.writeText(source.replace("= view.submit(view.accepted)", "{ val saved = view.submit; return saved(view.accepted) }"))
            val unqualifiedHandle = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(unqualifiedHandle.message.orEmpty(), "function type carrying its preconditions")

            client.writeText(source.replace("next == next", "next == Nat.Zero"))
            val stronger = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(stronger.message.orEmpty(), "implementation requires a premise unavailable from the public slot")
        }
    }

    @Test fun virtualRuntimePremiseUsesTheThinSlotAndEvaluatedOperands() {
        val provider = root.resolve("api/Counter.lym")
        provider.parent.createDirectories()
        provider.writeText("""
            package api
            import lym.logic.Decidable
            import lym.logic.bool.boolDecidableEq

            public fun allowed(ready: Bool, expected: Bool): Prop #total #transparent = ready == expected
            @decisionFor(allowed)
            public fun decideAllowed(ready: Bool, expected: Bool): Decidable<allowed(ready, expected)> #total =
                boolDecidableEq(ready, expected)

            public class Cell(var flag: Bool)
            public open class Counter(val marker: Nat) {
                public open fun keep(cell: Cell, ready: Bool, expected: Bool): Bool #nothrow
                    #requires static { ready == ready }
                    #requires { approved: allowed(ready, expected) }
                    #requires { current: cell.flag == expected } = ready
            }
        """.trimIndent())
        val archive = root.resolve("counter.lymlib")
        val digest = CompilationSession().use { it.publishInterface(listOf(provider), listOf(root), archive).sha256 }
        Files.delete(provider)

        val client = root.resolve("use/Main.lym")
        client.parent.createDirectories()
        client.writeText("""
            package use
            import api.Cell
            import api.Counter

            public class Child(mark: Nat) : Counter(mark) {
                public override fun keep(target: Cell, received: Bool, wanted: Bool): Bool #nothrow {
                    check { received == wanted }
                    return wanted
                }
            }
            private fun stage(cell: Cell, other: Cell, supplied: Bool): Bool #nothrow {
                cell.flag = supplied
                other.flag = false
                return supplied
            }
            public fun direct(counter: Child, cell: Cell, other: Cell, supplied: Bool, expected: Bool): Bool =
                counter.keep(cell, stage(cell, other, supplied), expected)
            public fun bound(counter: Child, cell: Cell, other: Cell, supplied: Bool, expected: Bool): Bool {
                val captured = counter.keep
                return captured(cell, stage(cell, other, supplied), expected)
            }
            public fun proved(counter: Child, cell: Cell, ready: Bool, expected: Bool): Bool
                #requires static { same: ready == expected } = counter.keep(cell, ready, expected) using (approved = same)
        """.trimIndent())
        val input = LogicLibraryInput(archive, digest)
        CompilationSession(listOf(input)).use { compiler ->
            val checked = compiler.check(listOf(client), listOf(root))
            val child = checked.selectExport("use.Child.keep")
            val childSignature = assertNotNull(child.owner.effectInterfaceOf(child.name))
            assertEquals(listOf("this", "target", "received", "wanted"), childSignature.parameterNames)
            val slot = LName("api.Counter.keep")
            assertTrue(slot.value in checked.libraryOrigins)
            val surface = assertNotNull(PublishedLogicLibrary.read(input).contents.packageModules.getValue("api").surface)
            val contract = surface.effects.single { it.name == slot }.contract
            assertEquals(contract.signature.requirements, childSignature.callSignature.requirements)
            val field = NominalFieldName(LName("api.Cell"), "flag")
            assertEquals(listOf(EffectEntryPath(1, SirHeapProjection.Field(field))), contract.entryObservations)
            assertEquals(contract.entryObservations, childSignature.contract.entryObservations)

            for (name in listOf("direct", "bound")) {
                val owner = checked.selectExport("use.$name")
                val sir = assertNotNull(owner.owner.effectProgramOf(owner.name))
                val sites = effectTerminators(sir.blocks).toList()
                val guards = sites.filterIsInstance<SirEffectTerminator.Decide>().filter { it.runtimeGuard != null }
                assertEquals(listOf(1, 2), guards.map { guard ->
                    val site = assertNotNull(guard.runtimeGuard)
                    assertEquals(slot, assertIs<RuntimeGuardCallee.Effect>(site.target).instance.target)
                    site.requirementIndex
                })
                val (ordinaryGuard, heapGuard) = guards

                val stage = sites.filterIsInstance<SirEffectTerminator.Invoke>().single()
                assertEquals(client.functionName("use.stage"), stage.target)
                assertTrue(sites.indexOf(stage) < sites.indexOf(ordinaryGuard))
                val decision = assertIs<SirValue.Call>(ordinaryGuard.decision)
                assertEquals(LName("api.decideAllowed"), decision.name)
                val observed = ordinaryGuard.whenTrue.blocks.mapNotNull { it.end as? SirEffectTerminator.ReadField }.single()
                assertTrue(sites.indexOf(ordinaryGuard) < sites.indexOf(observed))
                assertTrue(sites.indexOf(observed) < sites.indexOf(heapGuard))
                assertEquals(field, observed.field)
                val observation = assertNotNull(observed.observation)
                assertEquals(0, observation.position)
                assertEquals(heapGuard.runtimeGuard, observation.guard)
                val call = effectTerminators(heapGuard.whenTrue.blocks).filterIsInstance<SirEffectTerminator.Invocation>().single()
                if (name == "direct") assertEquals(slot, assertIs<SirEffectTerminator.InvokeVirtual>(call).slot)
                else assertIs<SirEffectTerminator.InvokeBound>(call)
                assertEquals(child.name, call.target)
                assertEquals(call.arguments.drop(1), decision.arguments)
                assertEquals(call.arguments.first(), observed.receiver)
                assertEquals(stage.arguments.first(), observed.receiver)
                val staged = assertIs<SirValue.Local>(decision.arguments.first())
                assertTrue(staged.index >= sir.firstValueSlot + sir.parameterTypes.size)
                val heapDecision = assertIs<SirValue.Call>(heapGuard.decision)
                assertEquals(preludeName("lym.logic.bool.boolDecidableEq"), heapDecision.name)
                assertEquals(call.arguments.last(), heapDecision.arguments.last())
                assertTrue(assertIs<SirValue.Local>(heapDecision.arguments.first()).index > staged.index)
                for (guard in guards) {
                    val failure = effectTerminators(guard.whenFalse.blocks).toList()
                    assertTrue(failure.none { it is SirEffectTerminator.Invocation || it is SirEffectTerminator.ReadField })
                    assertEquals(1, failure.count { it is SirEffectTerminator.Raise })
                }
            }
            val proved = checked.selectExport("use.proved")
            val provedSites = effectTerminators(assertNotNull(proved.owner.effectProgramOf(proved.name)).blocks).toList()
            assertEquals(listOf(2), provedSites.filterIsInstance<SirEffectTerminator.Decide>().mapNotNull { it.runtimeGuard?.requirementIndex })
            assertEquals(slot, provedSites.filterIsInstance<SirEffectTerminator.InvokeVirtual>().single().slot)

            val snapshot = root.resolve("virtual-observation.snapshot")
            val localDigest = compiler.writeLocalBuildSnapshot(listOf(client), listOf(root), snapshot)
            Files.delete(client)
            rejectsChangedEntryRead(compiler, input, LogicLibraryInput.localSnapshot(snapshot, localDigest), "use",
                checked.declarationName("use.bound"), "changes the checked receiver") { original ->
                val other = SirValue.Local(original.firstValueSlot + 2)
                original.blocks.map { block ->
                    val guard = block.end as? SirEffectTerminator.Decide
                    if (guard?.runtimeGuard?.requirementIndex != 1) block else {
                        val changed = guard.whenTrue.blocks.map { nested ->
                            val read = nested.end as? SirEffectTerminator.ReadField
                            if (read?.observation == null) nested else nested.copy(end = read.copy(receiver = other))
                        }
                        block.copy(end = guard.copy(whenTrue = SirEffectRegion(changed)))
                    }
                }
            }
        }
    }

    @Test fun runtimePremiseKeepsItsCanonicalLiteralAndActualArgument() {
        val provider = Files.createDirectories(root.resolve("api")).resolve("Keep.lym")
        provider.writeText("""
            package api
            public class GuardFailure(var marker: Nat, var retryable: Bool): RuntimeException("guard failed")
            public fun keep(actual: Nat): Nat #nothrow
                #requires { approved: actual == 4 } else throw GuardFailure(17, true) {
                return actual
            }
        """.trimIndent())
        val declared = provider.functionNames()
        val archive = root.resolve("keep.lymlib")
        val digest = CompilationSession().use { it.publishInterface(listOf(provider), listOf(root), archive).sha256 }
        Files.delete(provider)

        val input = LogicLibraryInput(archive, digest)
        val keep = declared("api.keep")
        val guardFailure = LName("api.GuardFailure")
        val equality = preludeName("lym.math.nat.compare.natDecidableEq")
        val four = 4.toBigInteger()
        val payload = 17.toBigInteger()
        val trueConstructor = CorePrelude.BOOL.child("true")
        val surface = assertNotNull(PublishedLogicLibrary.read(input).contents.packageModules.getValue("api").surface)
        val requirement = assertNotNull(surface.effects.single { it.name == keep }.contract.signature.requirements.single().runtime)
        assertEquals(equality, requirement.decisionHead.name)
        assertEquals(listOf(RuntimeDecisionArgument.Parameter(0), RuntimeDecisionArgument.Literal(CorePrelude.natLiteral(four))),
            requirement.decisionArguments)
        assertEquals(guardFailure.value, requirement.failure.owner)
        assertEquals(listOf(RuntimeRequirementArgument.Literal(CorePrelude.natLiteral(payload)),
            RuntimeRequirementArgument.Literal(LymTerm.Const(trueConstructor))), requirement.failure.arguments)

        val client = Files.createDirectories(root.resolve("use")).resolve("Main.lym")
        client.writeText("""
            package use
            import api.keep
            public fun guarded(other: Nat, actual: Nat): Nat = keep(actual)
            public fun proved(actual: Nat): Nat #nothrow #requires static { same: actual == 4 } =
                keep(actual) using (approved = same)
            public fun combined(actual: Nat, otherFailure: Bool): Nat #throws RuntimeException {
                if (otherFailure) { throw RuntimeException("another failure") }
                return keep(actual)
            }
            public fun handled(actual: Nat): Nat #nothrow = try { combined(actual, false) }
                catch { case issue: RuntimeException => 99 }
            public fun handledDirectly(actual: Nat): Nat #nothrow = try { keep(actual) }
                catch { case issue: RuntimeException => 99 }
            public fun handledAfterCleanup(actual: Nat): Nat #nothrow {
                var fallback: Nat = 17
                return try { try { keep(actual) } finally { fallback = 99 } }
                    catch { case issue: RuntimeException => fallback }
            }
        """.trimIndent())
        CompilationSession(listOf(input)).use { compiler ->
            val checked = compiler.check(listOf(client), listOf(root))
            val guarded = checked.selectExport("use.guarded")
            val program = assertNotNull(guarded.owner.effectProgramOf(guarded.name))
            val guard = effectTerminators(program.blocks).filterIsInstance<SirEffectTerminator.Decide>()
                .single { it.runtimeGuard != null }
            val site = assertNotNull(guard.runtimeGuard)
            assertEquals(keep, assertIs<RuntimeGuardCallee.Effect>(site.target).instance.target)
            assertEquals(0, site.requirementIndex)
            val actual = SirValue.Local(program.firstValueSlot + 1)
            val decision = assertIs<SirValue.Call>(guard.decision)
            assertEquals(equality, decision.name)
            assertEquals(listOf(actual, SirValue.Natural(four)), decision.arguments)
            val call = effectTerminators(guard.whenTrue.blocks).filterIsInstance<SirEffectTerminator.Invoke>().single()
            assertEquals(keep, call.target)
            assertEquals(listOf(actual), call.arguments)
            val failure = effectTerminators(guard.whenFalse.blocks).filterIsInstance<SirEffectTerminator.AllocateObject>().single()
            assertEquals(guardFailure, failure.owner)
            val (marker, retryable) = failure.arguments
            assertEquals(2, failure.arguments.size)
            assertEquals(SirValue.Natural(payload), marker)
            val value = assertIs<SirValue.Constructor>(retryable)
            assertEquals(CorePrelude.BOOL, value.family)
            assertEquals(trueConstructor, value.name)
            assertTrue(value.fields.isEmpty())

            val proved = checked.selectExport("use.proved")
            val provedSites = effectTerminators(assertNotNull(proved.owner.effectProgramOf(proved.name)).blocks).toList()
            assertTrue(provedSites.none { it is SirEffectTerminator.Decide && it.runtimeGuard != null })
            assertEquals(keep, provedSites.filterIsInstance<SirEffectTerminator.Invoke>().single().target)

            val combined = checked.selectExport("use.combined")
            val combinedProgram = assertNotNull(combined.owner.effectProgramOf(combined.name))
            val carrier = preludeName("lym.core.RuntimeException")
            assertEquals(LymTerm.Const(carrier), combinedProgram.coreErrorType)
            assertEquals(carrier, assertNotNull(combined.owner.effectInterfaceOf(combined.name)).errorBound)
            val combinedGuard = effectTerminators(combinedProgram.blocks).filterIsInstance<SirEffectTerminator.Decide>()
                .single { it.runtimeGuard != null }
            assertEquals(guardFailure, effectTerminators(combinedGuard.whenFalse.blocks)
                .filterIsInstance<SirEffectTerminator.AllocateObject>().single().owner)

            val handled = checked.selectExport("use.handled")
            assertTrue(assertNotNull(handled.owner.effectInterfaceOf(handled.name)).noThrow)
            val handler = effectTerminators(assertNotNull(handled.owner.effectProgramOf(handled.name)).blocks)
                .filterIsInstance<SirEffectTerminator.Handling>().single()
            assertEquals(LymTerm.Const(carrier), handler.caughtType)

            val direct = checked.selectExport("use.handledDirectly")
            val directProgram = assertNotNull(direct.owner.effectProgramOf(direct.name))
            val directHandler = effectTerminators(directProgram.blocks).filterIsInstance<SirEffectTerminator.Handling>().single()
            val view = effectTerminators(directHandler.handler.blocks).filterIsInstance<SirEffectTerminator.UpcastException>().single()
            assertEquals(LymTerm.Const(guardFailure), directHandler.caughtType)
            assertEquals(directHandler.caughtType, view.sourceType)
            assertEquals(SirValue.Local(directProgram.firstBodySlot), view.subject)
            assertEquals(LymTerm.Const(carrier), view.targetType)
            assertTrue(assertNotNull(direct.owner.effectInterfaceOf(direct.name)).noThrow)

            val afterCleanup = checked.selectExport("use.handledAfterCleanup")
            val cleanupProgram = assertNotNull(afterCleanup.owner.effectProgramOf(afterCleanup.name))
            val cleanupHandler = effectTerminators(cleanupProgram.blocks).filterIsInstance<SirEffectTerminator.Handling>().single()
            assertEquals(LymTerm.Const(guardFailure), cleanupHandler.caughtType)
            val resumed = effectTerminators(cleanupHandler.handler.blocks).filterIsInstance<SirEffectTerminator.UpcastException>().single()
            assertEquals(LymTerm.Const(carrier), resumed.targetType)
            assertTrue(assertNotNull(afterCleanup.owner.effectInterfaceOf(afterCleanup.name)).noThrow)
        }
    }

    @Test fun runtimePremisesSharePublishedEntryObservations() {
        val provider = Files.createDirectories(root.resolve("api")).resolve("Inspect.lym")
        val source = """
            package api
            public class Cell(var value: Nat, var limit: Nat)
            public class GuardFailure(val marker: Nat): RuntimeException("guard failed")
            public fun inspect(cell: Cell, expected: Nat): Nat #nothrow
                #reads {cell.value, cell.limit} #modifies {}
                #requires { matches: cell.value == expected } else throw GuardFailure(17)
                #requires { bounded: cell.value == cell.limit } else throw GuardFailure(23) {
                return expected
            }
        """.trimIndent()
        provider.writeText(source)
        val archive = root.resolve("inspect.lymlib")
        val input = CompilationSession().use { session ->
            val digest = session.publishInterface(listOf(provider), listOf(root), archive).sha256
            provider.writeText(source.replace("#reads {cell.value, cell.limit}", "#reads {cell.value}"))
            val rejected = assertFailsWith<LogicDiagnostic> { session.check(listOf(provider), listOf(root)) }
            assertContains(rejected.message.orEmpty(), "entry heap observation is outside #reads")
            LogicLibraryInput(archive, digest)
        }
        Files.delete(provider)

        val caller = Files.createDirectories(root.resolve("consumer")).resolve("Forward.lym")
        caller.writeText("""
            package consumer
            import api.Cell
            import api.inspect
            public fun forward(cell: Cell, other: Cell, replacement: Nat, expected: Nat): Nat {
                val stale = other.value
                cell.value = replacement
                return inspect(cell, expected)
            }
        """.trimIndent())
        val forward = caller.functionName("consumer.forward")
        val recorded = root.resolve("forward.snapshot")
        CompilationSession(listOf(input)).use { session ->
            val entry = session.checkLibraryFor("api.inspect").selectExport("api.inspect")
            val signature = assertNotNull(entry.owner.effectInterfaceOf(entry.name))
            val cell = LName("api.Cell")
            val expectedPaths = listOf("value", "limit").map { field ->
                EffectEntryPath(0, SirHeapProjection.Field(NominalFieldName(cell, field)))
            }
            assertEquals(expectedPaths, signature.contract.entryObservations)
            assertEquals(expectedPaths, signature.arguments.entryObservations.map { EffectEntryPath(it.parameter, it.projection) })
            assertEquals(listOf("cell", "expected"), signature.parameterNames)
            assertEquals(2, signature.callSignature.explicitParameterCount)
            assertEquals(2, signature.arguments.parameterTypes.size)
            assertEquals(listOf("matches", "bounded"), signature.callSignature.requirements.map { it.name })
            val requirements = signature.callSignature.requirements.map { assertNotNull(it.runtime) }
            val equality = preludeName("lym.math.nat.compare.natDecidableEq")
            assertEquals(listOf(equality, equality), requirements.map { it.decisionHead.name })
            assertEquals(listOf(
                listOf(RuntimeDecisionArgument.Observation(0), RuntimeDecisionArgument.Parameter(1)),
                listOf(RuntimeDecisionArgument.Observation(0), RuntimeDecisionArgument.Observation(1)),
            ), requirements.map { it.decisionArguments })
            assertEquals(listOf(17, 23).map { marker ->
                listOf(RuntimeRequirementArgument.Literal(CorePrelude.natLiteral(marker.toBigInteger())))
            }, requirements.map { it.failure.arguments })
            assertNull(entry.owner.effectExecutionEntryOf(entry.name))

            val client = session.check(listOf(caller), listOf(root)).selectExport(forward.value)
            val sir = assertNotNull(client.owner.effectProgramOf(forward))
            val prefix = sir.blocks.map { it.end }
            val (stale, value) = prefix.filterIsInstance<SirEffectTerminator.ReadField>()
            assertNull(stale.observation)
            assertEquals(SirValue.Local(sir.firstValueSlot + 1), stale.receiver)
            assertEquals(SirValue.Local(sir.firstValueSlot), value.receiver)
            val write = prefix.filterIsInstance<SirEffectTerminator.WriteField>().single()
            assertTrue(prefix.indexOf(stale) < prefix.indexOf(write))
            assertTrue(prefix.indexOf(write) < prefix.indexOf(value))
            val first = prefix.filterIsInstance<SirEffectTerminator.Decide>().single()
            assertEquals(first.runtimeGuard, assertNotNull(value.observation).guard)
            assertEquals(0, assertNotNull(value.observation).position)
            val second = first.whenTrue.blocks.map { it.end }.filterIsInstance<SirEffectTerminator.Decide>().single()
            val limit = first.whenTrue.blocks.map { it.end }.filterIsInstance<SirEffectTerminator.ReadField>().single()
            assertEquals(second.runtimeGuard, assertNotNull(limit.observation).guard)
            assertEquals(1, assertNotNull(limit.observation).position)
            assertEquals("limit", limit.field.spelling)
            assertEquals(value.receiver, limit.receiver)
            assertTrue(effectTerminators(first.whenFalse.blocks).none { it is SirEffectTerminator.ReadField || it is SirEffectTerminator.Invoke })
            assertEquals(2, effectTerminators(second.whenTrue.blocks).filterIsInstance<SirEffectTerminator.Invoke>().single().arguments.size)
            val digest = session.writeLocalBuildSnapshot(listOf(caller), listOf(root), recorded)
            val valid = LogicLibraryInput.localSnapshot(recorded, digest)
            Files.delete(caller)
            rejectsUnmarkedEntryRead(session, input, valid, "consumer", forward)
        }
    }

    @Test fun boundHeapPremiseReadsTheCapturedReceiverAfterEvaluatingTheArgument() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("api")).resolve("Cell.lym")
        provider.writeText("""
            package api
            public class Cell(var value: Nat) {
                public fun inspect(expected: Nat): Nat #nothrow #reads {this.value} #modifies {}
                    #requires {this.value == expected} = expected
            }
        """.trimIndent())
        val archive = root.resolve("cell.lymlib")
        val digest = CompilationSession().use { it.publishInterface(listOf(provider), listOf(providerRoot), archive).sha256 }
        Files.delete(provider)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("consumer")).resolve("Bound.lym")
        client.writeText("""
            package consumer
            import api.Cell

            private fun stage(first: Cell, other: Cell, expected: Nat): Nat #nothrow {
                first.value = expected
                other.value = Nat.Succ(expected)
                return expected
            }
            public fun run(first: Cell, other: Cell, expected: Nat): Nat {
                var receiver = first
                val captured = receiver.inspect
                receiver = other
                return captured(stage(first, receiver, expected))
            }
        """.trimIndent())
        val input = LogicLibraryInput(archive, digest)
        val declared = client.functionNames()
        val name = declared("consumer.run")
        val recorded = root.resolve("bound.snapshot")
        CompilationSession(listOf(input)).use { session ->
            val checked = session.check(listOf(client), listOf(clientRoot))
            val exported = checked.selectExport(name.value)
            val sir = assertNotNull(exported.owner.effectProgramOf(exported.name))
            val prefix = sir.blocks.map { it.end }
            val binding = prefix.filterIsInstance<SirEffectTerminator.BindMethod>().single()
            val stage = prefix.filterIsInstance<SirEffectTerminator.Invoke>().single()
            assertEquals(declared("consumer.stage"), stage.target)
            assertTrue(stage.arguments[1] != binding.receiver)
            val observed = prefix.filterIsInstance<SirEffectTerminator.ReadField>().single()
            val guard = prefix.filterIsInstance<SirEffectTerminator.Decide>().single()
            assertTrue(prefix.indexOf(binding) < prefix.indexOf(stage))
            assertTrue(prefix.indexOf(stage) < prefix.indexOf(observed))
            assertTrue(prefix.indexOf(observed) < prefix.indexOf(guard))
            assertEquals(binding.receiver, observed.receiver)
            assertEquals(NominalFieldName(LName("api.Cell"), "value"), observed.field)
            val observation = assertNotNull(observed.observation)
            assertEquals(guard.runtimeGuard, observation.guard)
            assertEquals(0, observation.position)
            val call = effectTerminators(guard.whenTrue.blocks).filterIsInstance<SirEffectTerminator.InvokeBound>().single()
            assertEquals(binding.target, call.target)
            assertEquals(1, call.arguments.size)

            val snapshot = session.writeLocalBuildSnapshot(listOf(client), listOf(clientRoot), recorded)
            Files.delete(client)
            rejectsUnmarkedEntryRead(session, input, LogicLibraryInput.localSnapshot(recorded, snapshot), "consumer", name)
        }
    }

    private fun rejectsUnmarkedEntryRead(
        session: CompilationSession, provider: LogicLibraryInput, valid: LogicLibraryInput, moduleName: String, export: LName,
    ) = rejectsChangedEntryRead(session, provider, valid, moduleName, export, "observation") { original ->
        val read = original.blocks.mapNotNull { it.end as? SirEffectTerminator.ReadField }.single { it.observation != null }
        original.blocks.map { block ->
            if (block.end === read) block.copy(end = read.copy(observation = null)) else block
        }
    }

    private fun rejectsChangedEntryRead(
        session: CompilationSession, provider: LogicLibraryInput, valid: LogicLibraryInput, moduleName: String, export: LName,
        diagnostic: String, changedBlocks: (SirEffectFunction) -> List<SirEffectBlock>,
    ) {
        session.replaceLibraries(listOf(provider, valid))
        session.checkLibraryFor(export.value).selectExport(export.value)
        val contents = PublishedLogicLibrary.read(valid).contents
        val module = contents.modules.getValue(moduleName)
        val step = module.steps.single { it.candidate.replayName == export }
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        val original = candidate.sir
        val changed = SirEffectFunction(original.name, original.parameterTypes, original.returnType, changedBlocks(original),
            original.errorType, original.arguments.requirements, original.pure, original.coreErrorType,
            original.partialLoopSignatures, original.arguments.callSignature.contextParameters, original.arguments.typeParameters,
            original.universeParameters, original.arguments.parameterSorts, original.measure, original.declaredExceptions,
            original.arguments.entryObservations, original.staticCalls, original.virtualEntryRequirements)
        val damaged = module.copy(steps = module.steps.map {
            if (it === step) it.copy(candidate = candidate.copy(sir = changed)) else it
        })
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + (moduleName to damaged)))
        val corrupt = Files.write(root.resolve("changed-observation.snapshot"), bytes)
        session.replaceLibraries(listOf(provider, LogicLibraryInput.localSnapshot(corrupt, ArtifactIdentity.content(bytes).hex)))
        val rejected = assertFailsWith<LogicInputError> { session.checkLibraryFor(export.value) }
        assertContains(rejected.message.orEmpty(), diagnostic)
    }

    @Test fun checksTwoEffectCallInstancesFromTheThinSignature() {
        val source = root.resolve("api/Keep.lym")
        source.parent.createDirectories()
        source.writeText("""
            package api
            public class Cell(var value: Nat)
            public fun keep<A: Type>(cell: Cell, value: A, mirror: A): A #nothrow
                #requires static { same: value == mirror }
                #reads {cell.value} #modifies {} #ensures {cell.value == old(cell.value)} {
                val before = cell.value
                return value
            }
        """.trimIndent())
        val declared = source.functionNames()
        val archive = root.resolve("api.lymlib")
        CompilationSession().use { session ->
            val publication = session.publishInterface(listOf(source), listOf(root), archive)
            Files.delete(source)
            session.replaceLibraries(listOf(LogicLibraryInput(archive, publication.sha256)))
            val name = declared("api.keep")
            val installed = session.checkLibraryFor(name.value).modules.single { name in it.exports }
            val signature = installed.publicationInterface().effects.single()
            val convention = signature.contract.signature
            assertEquals(1, convention.genericParameterCount)
            assertEquals(4, convention.explicitParameterCount)
            val telescope = assertIs<LymTerm.Pi>(signature.type)
            val cell = assertIs<LymTerm.Pi>(telescope.codomain)
            val value = assertIs<LymTerm.Pi>(cell.codomain)
            val mirror = assertIs<LymTerm.Pi>(value.codomain)
            val proof = assertIs<LymTerm.Pi>(mirror.codomain)
            assertEquals(LymTerm.BVar(1), value.domain)
            assertEquals(LymTerm.BVar(4), proof.codomain)
            assertTrue(signature.contract.guarantees.noThrow)
            assertNull(installed.localDeclarationEvidence(name))
            assertNull(installed.effectExecutionEntryOf(name))

            val client = root.resolve("use/Main.lym")
            client.parent.createDirectories()
            val clientSource = """
                package use
                import api.Cell
                import api.keep as sharedKeep
                public class Token(val payload: Nat)
                public fun forward(cell: Cell, token: Token, backup: Token): Token #nothrow
                    #requires static { selected: token == backup }
                    #reads {cell.value} #modifies {} #ensures {cell.value == old(cell.value)} {
                    val flag = sharedKeep<Bool>(cell, true, true)
                    return sharedKeep(cell, token, backup) using (same = selected)
                }
            """.trimIndent()
            client.writeText(clientSource.replace("true, true", "true, false"))
            val rejected = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(root)) }
            assertContains(rejected.message.orEmpty(), "missing static evidence for precondition 'same'")
            client.writeText(clientSource)
            val forward = client.functionName("use.forward")
            val publicationInput = LogicLibraryInput(archive, publication.sha256)
            val snapshotPath = root.resolve("client.lymlib")
            val snapshot = LogicLibraryInput.localSnapshot(snapshotPath,
                session.writeLocalBuildSnapshot(listOf(client), listOf(root), snapshotPath))
            Files.delete(client)
            session.replaceLibraries(listOf(publicationInput, snapshot))
            val replayed = session.checkLibraryFor(forward.value)
            val owner = replayed.modules.single { forward in it.exports }
            val body = assertIs<CheckedExecutable.Effect>(owner.libraryExecutablesOf(listOf(forward)).getValue(forward)).entry
            val calls = effectTerminators(body.sir.blocks).filterIsInstance<SirEffectTerminator.Invoke>().toList()
            assertEquals(listOf(listOf(LymTerm.Const(CorePrelude.BOOL)), listOf(LymTerm.Const(LName("use.Token")))),
                calls.map { it.typeArguments })
            assertTrue(calls.all { assertIs<CheckedExternalEffectTarget>(body.invocationOf(it)?.target).name == name })
            val proofs = owner.replayDependencies(forward).certificates
            assertSame(owner, proofs[forward.child("\$normalExits")])
            assertSame(owner, proofs[forward.child("\$dataAccess")])
            assertSame(owner, proofs[forward.child("\$ensures\$0")])
        }
    }

    @Test fun provesTheProtectedReplyFromThePublishedNormalContract() {
        val provider = root.resolve("api/Advance.lym")
        provider.parent.createDirectories()
        provider.writeText("""
            package api
            import lym.logic.bool.boolDecidableEq

            public ghost fun approved(n: Nat): Prop #transparent = n == n
            private class Cell(var value: Nat)
            public fun advance(value: Nat, ready: Bool, expected: Bool): Nat #nothrow
                #requires {ready == expected} #ensures { approved(result) } {
                val cell = Cell(value)
                cell.value = Nat.Succ(cell.value)
                return cell.value
            }
            private fun local(value: Nat, issue: RuntimeException): Nat #nothrow =
                try { advance(value, true, true) } catch { case _ => throw issue }
        """.trimIndent())
        val client = root.resolve("use/Main.lym")
        client.parent.createDirectories()
        val source = """
            package use
            import api.advance
            public fun entry(value: Nat, ready: Bool, issue: RuntimeException): Nat #nothrow =
                try { advance(value, true, true) } catch { case _ => throw issue }
        """.trimIndent()
        val declared = provider.functionNames()
        val archive = root.resolve("api.lymlib")
        val library = CompilationSession().use { session ->
            val publication = session.publishInterface(listOf(provider), listOf(root), archive)
            LogicLibraryInput(archive, publication.sha256)
        }
        Files.delete(provider)

        val clientSnapshot = root.resolve("client.lymlib")
        val snapshot = CompilationSession(listOf(library)).use { session ->
            client.writeText(source)
            val digest = session.writeLocalBuildSnapshot(listOf(client), listOf(root), clientSnapshot)

            client.writeText(source.replace("advance(value, true, true)", "advance(value, ready, true)"))
            val rejected = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(root)) }
            assertContains(rejected.message.orEmpty(), "could not establish #nothrow")
            LogicLibraryInput.localSnapshot(clientSnapshot, digest)
        }
        Files.delete(client)

        CompilationSession(listOf(library, snapshot)).use { session ->
            val checked = session.checkLibraryFor("use.entry")
            val entry = checked.selectExport("use.entry")
            val body = assertNotNull(checked.effectExecutionEntry(entry.name.value))
            val call = effectTerminators(body.sir.blocks).filterIsInstance<SirEffectTerminator.Invoke>().single()
            val imported = assertIs<CheckedExternalEffectTarget>(body.invocationOf(call)?.target)
            assertEquals(declared("api.advance"), imported.name)
            assertTrue(imported.sourceInterface.noThrow)
            val post = assertIs<SirValuePost>(imported.sourceInterface.postconditions.single())
            assertContains(termDependencies(post.proposition, null), LName("api.approved"))
            val replay = entry.owner.replayDependencies(entry.name)
            assertSame(entry.owner, replay.certificates[entry.name.child("\$normalExits")])
            assertNull(replay.certificates[imported.name.child("\$normalExits")])
        }

        val contents = PublishedLogicLibrary.read(library).contents
        val module = contents.modules.getValue("api")
        val surface = assertNotNull(module.surface)
        val hidden = LName("api.UnlistedPost")
        val effect = surface.effects.single()
        val contract = effect.contract
        val altered = effect.copy(contract = CallableContract.effect(contract.type, contract.signature, contract.guarantees,
            contract.access, listOf(SirValuePost(LymTerm.Const(hidden))), contract.exceptions))
        val invalidSurface = PublishedModuleInterface(
            surface.core + CoreInterfaceEntry.Signature(hidden, prop(), emptyList(), theorem = false, axioms = emptySet()),
            listOf(altered), surface.signatures, surface.accessors, surface.ghostParameters, surface.nominalClasses,
            surface.pureNominalOwners, surface.purePostconditions)
        val invalid = root.resolve("hidden-post.lymi")
        Files.write(invalid, LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to module.copy(surface = invalidSurface)))))
        val rejected = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput(invalid, ArtifactIdentity.file(invalid).hex))).use {
                it.checkLibraryFor("api.advance")
            }
        }
        assertContains(rejected.message.orEmpty(), "public contract '${declared("api.advance")}' exposes private declaration '$hidden'")
    }

    @Test fun genericCallsUseTheThinLibrarySignatureForBothClientTypes() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("api/Identity.lym")
        provider.parent.createDirectories()
        provider.writeText("""
            package api
            public fun identity<A: Type>(marker: Nat, x: A): A #total #ensures { result == x } = x
        """.trimIndent())
        val clientRoot = root.resolve("consumer")
        val client = clientRoot.resolve("use/Main.lym")
        client.parent.createDirectories()
        client.writeText("""
            package use
            import api.identity as sharedIdentity
            public class Cell(var value: Nat)
            public fun bit(x: Bool): Bool #total #ensures { result == x } = sharedIdentity<Bool>(0, x)
            public fun objectValue(cell: Cell): Cell #total
                #ensures { result == cell } by proof { @assumption() } = sharedIdentity<Cell>(0, cell)
        """.trimIndent())

        val archive = root.resolve("identity.lymlib")
        val identity = provider.functionName("api.identity")
        CompilationSession().use { session ->
            val (digest, expectedTarget) = session.publishExecutables(listOf(provider), listOf(providerRoot), archive) { targets ->
                val exported = assertIs<CheckedExecutable.Pure>(targets.programs.getValue(identity.value)).libraryFunction
                assertEquals(identity, exported.name)
                assertEquals(listOf(RuntimeParameter(1, RuntimeDataType(CorePrelude.NAT)),
                    RuntimeParameter(2, RuntimeTypeParameter(0))), exported.runtimeParameters)
                assertEquals(RuntimeTypeParameter(0), exported.resultType)
                exported.resultType
            }
            Files.delete(provider)
            val input = LogicLibraryInput(archive, digest)
            val archived = PublishedLogicLibrary.read(input).contents.modules.getValue("api")
            assertTrue(archived.steps.isEmpty())
            val surface = assertNotNull(archived.surface)
            val postcondition = identity.child("\$ensures")
            assertEquals(mapOf(identity to postcondition), surface.purePostconditions)
            assertEquals(mapOf(identity to false, postcondition to true),
                surface.core.map { assertIs<CoreInterfaceEntry.Signature>(it) }.associate { it.name to it.theorem })

            session.replaceLibraries(listOf(input))
            val checked = session.check(listOf(client), listOf(clientRoot))
            for (name in listOf("use.bit", "use.objectValue")) {
                val entry = checked.selectExport(name)
                val replay = entry.owner.replayDependencies(entry.name)
                assertContains(replay.opaqueTheorems, postcondition)
                assertNull(replay.certificates[postcondition])
            }
            fun invocation(name: String) = checked.program(name).prepare().function.let { function ->
                function.runtimeCall(assertIs<SirValue.Call>(function.sir.returned))
            }
            val scalar = invocation("use.bit")
            val reference = invocation("use.objectValue")
            val target = assertIs<ImportedPureRuntimeFunction>(scalar.target)
            assertEquals(identity, target.name)
            assertEquals(target, reference.target)
            assertEquals(expectedTarget, target.resultType)
            assertEquals(RuntimeDataType(CorePrelude.BOOL), scalar.typeArguments.getValue(0))
            assertEquals(scalar.typeArguments.getValue(0), scalar.resultType)
            val cell = assertIs<RuntimeNominalType>(reference.typeArguments.getValue(0))
            assertEquals(LName("use.Cell"), cell.name)
            assertEquals(cell, reference.resultType)
        }
    }

    @Test fun restoresPublicGenericConstructorAndStableSlotsFromTheirCheckedTelescope() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("api/Box.lym")
        provider.parent.createDirectories()
        provider.writeText("""
            package api
            universe u
            public class Box<A: Type u, selected: A>(val first: A, val second: A)
            public fun number(): Box.{0}<Nat, 7> #nothrow = Box.{0}<Nat, 7>(17, 23)
        """.trimIndent())
        val declared = provider.functionNames()
        val archive = root.resolve("box.lymlib")
        val publication = CompilationSession().use { session ->
            session.publishInterface(listOf(provider), listOf(providerRoot), archive)
        }
        Files.delete(provider)
        val input = LogicLibraryInput(archive, publication.sha256)
        val published = PublishedLogicLibrary.read(input).contents.modules.getValue("api")
        assertTrue(published.steps.isEmpty())
        val layout = assertNotNull(published.surface).nominalClasses.single()
        assertEquals(1, layout.universeParameters.size)
        assertEquals(listOf("A", "selected"), layout.typeParameters.map { it.nameHint })
        assertEquals(LymTerm.BVar(0), layout.typeParameters[1].type)
        assertEquals(listOf("first", "second"), layout.fields.map { it.spelling })
        assertEquals(listOf(LymTerm.BVar(1), LymTerm.BVar(1)), layout.fields.map { it.type })

        val clientRoot = root.resolve("consumer")
        val client = clientRoot.resolve("use/Main.lym")
        client.parent.createDirectories()
        client.writeText("""
            package use
            import api.Box
            import api.number
            public fun read(): Pair<Nat, Bool> #nothrow {
                val count = number()
                val flag = Box.{0}<Bool, false>(second = true, first = false)
                return (count.first, flag.second)
            }
        """.trimIndent())
        val checked = CompilationSession(listOf(input)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(checked.effectExecutionEntry("use.read"))
        assertIs<CheckedExternalEffectTarget>(entry.targetOf(declared("api.number")))
        val reads = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.Evaluate>()
            .filter { it.value is SirValue.StableField }.map { assertNotNull(entry.stableFieldOf(it)) }.toList()
        assertEquals(listOf(0, 1), reads.map { it.storageSlot })
        assertEquals(listOf(RuntimeDataType(CorePrelude.NAT), RuntimeDataType(CorePrelude.BOOL)),
            reads.map { it.storageOwner.stableFieldType(it.storageSlot) })
    }

    @Test fun restoresAConstructorOwnedByTheProviderWithoutItsPrivateLayout() {
        val source = root.resolve("api/Vault.lym")
        source.parent.createDirectories()
        source.writeText("""
            package api
            public class Vault(private var left: Nat, private var right: Nat) {
                public fun current(): Nat #nothrow = this.left
            }
        """.trimIndent())
        val archive = root.resolve("vault.lymlib")
        val digest = CompilationSession().use { it.publishInterface(listOf(source), listOf(root), archive).sha256 }
        Files.delete(source)

        val vault = LName("api.Vault")
        val constructor = vault.child("\$construct")
        val input = LogicLibraryInput(archive, digest)
        val surface = assertNotNull(PublishedLogicLibrary.read(input).contents.modules.getValue("api").surface)
        val header = surface.nominalClasses.single()
        assertEquals(constructor, header.opaqueConstructor)
        assertEquals(listOf("left", "right"), header.fields.map { it.spelling })
        assertTrue(header.fields.all { it.storage == NominalStorage.ARGUMENT })
        assertTrue(surface.effects.single { it.name == constructor }.contract.guarantees.noThrow)

        val client = root.resolve("use/Main.lym")
        client.parent.createDirectories()
        val program = """
            package use
            import api.Vault as Safe
            public fun check(): Nat #nothrow {
                val vault = Safe(right = 31, left = 2)
                return vault.current()
            }
        """.trimIndent()
        client.writeText(program)
        CompilationSession(listOf(input)).use { compiler ->
            val checked = compiler.check(listOf(client), listOf(root))
            val imported = compiler.checkLibraryFor(vault.value).modules.single { vault in it.exports }
            assertNull(imported.typeOf(vault.child("\$body")))
            assertNull(imported.typeOf(vault.child("\$descriptor")))
            assertNull(imported.effectProgramOf(constructor))
            val entry = checked.selectExport("use.check")
            val sir = assertNotNull(entry.owner.effectProgramOf(entry.name))
            val calls = effectTerminators(sir.blocks).toList()
            assertEquals(listOf(constructor, vault.child("current")), calls.filterIsInstance<SirEffectTerminator.Invoke>().map { it.target })
            assertTrue(calls.none { it is SirEffectTerminator.AllocateObject })

            client.writeText(program.replace("vault.current()", "vault.left"))
            val error = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
            assertContains(error.message.orEmpty(), "left")
        }
    }

    @Test fun restoresAnOpenUniverseConstructorWithoutItsPrivateLayout() {
        val source = root.resolve("api/Holder.lym")
        source.parent.createDirectories()
        source.writeText("""
            package api
            import lym.collections.array.Array
            universe u
            public class Holder<A: Type u, n: Size>(private var stored: Array<A,n>)
        """.trimIndent())
        val holder = LName("api.Holder")
        val constructor = holder.child("\$construct")
        val archive = root.resolve("holder.lymlib")
        val digest = CompilationSession().use { compiler ->
            val provider = compiler.check(listOf(source), listOf(root)).modules.single()
            val entries = provider.libraryExecutablesOf(listOf(holder), includeNominalConstructors = true)
            val worker = assertIs<CheckedExecutable.Effect>(entries[constructor]).entry
            assertEquals(1, worker.sir.universeParameters.size)
            val array = assertIs<RuntimeDataType>(worker.runtimeParameterTypeOf(0))
            assertEquals(RuntimeTypeParameter(0), assertIs<RuntimeArray>(array.shape).element)
            val result = assertIs<RuntimeNominalType>(worker.runtimeReturnType())
            assertNotNull(result.erasedStorage)
            assertEquals(array, result.argumentType(0))
            compiler.publishInterface(listOf(source), listOf(root), archive).sha256
        }
        Files.delete(source)
        val input = LogicLibraryInput(archive, digest)
        val client = root.resolve("use/Main.lym")
        client.parent.createDirectories()
        client.writeText("""
            package use
            import api.Holder
            import lym.collections.array.Array
            public fun make(value: Array<Nat,2>): Holder.{0}<Nat,2> #nothrow = Holder.{0}<Nat,2>(value)
        """.trimIndent())
        CompilationSession(listOf(input)).use { compiler ->
            val checked = compiler.check(listOf(client), listOf(root))
            val imported = compiler.checkLibraryFor(holder.value).modules.single { holder in it.exports }
            assertNull(imported.typeOf(holder.child("\$descriptor")))
            assertNull(imported.effectProgramOf(constructor))
            val entry = assertNotNull(checked.effectExecutionEntry("use.make"))
            val target = assertIs<CheckedExternalEffectTarget>(entry.targetOf(constructor))
            assertEquals(1, target.sourceInterface.universeParameters.size)
            assertTrue(assertIs<RuntimeNominalType>(target.runtimeReturnType()).referenceOnly)
            val call = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.Invoke>().single()
            assertEquals(constructor, call.target)
        }
    }

    @Test fun recoversTheActualIndexFromAnImportedStableArrayField() {
        val source = root.resolve("api/Holder.lym")
        source.parent.createDirectories()
        source.writeText("""
            package api
            import lym.collections.array.Array
            public class Holder<n: Size, m: Size>(val left: Array<Nat,m>, val right: Array<Nat,n>)
        """.trimIndent())
        val archive = root.resolve("holder.lymlib")
        val digest = CompilationSession().use { it.publishInterface(listOf(source), listOf(root), archive).sha256 }
        Files.delete(source)

        val client = root.resolve("use/Main.lym")
        client.parent.createDirectories()
        client.writeText("""
            package use
            import api.Holder
            public fun length<n: Size, m: Size, k: Size>(other: Holder<k,m>, actual: Holder<n,m>): Size #total #transparent = n
        """.trimIndent())
        CompilationSession(listOf(LogicLibraryInput(archive, digest))).use { compiler ->
            val checked = compiler.check(listOf(client), listOf(root))
            val executable = assertIs<CheckedExecutable.Pure>(checked.executable("use.length"))
            val function = executable.libraryFunction
            assertEquals(listOf(3, 4), function.runtimeParameters.map { it.sourceIndex })
            val index = assertIs<SirValue.IndexUse>(function.returned)
            val length = assertIs<RuntimeArrayLength>(function.runtimeIndex(index))
            assertEquals(SirValue.Local(4), length.receiver)
            val field = assertNotNull(length.projection)
            assertEquals(LName("api.Holder"), field.storageOwner.name)
            assertEquals(1, field.storageSlot)
        }
    }

    @Test fun privateReplacementPreservesThePublicInterfaceAndTheCheckedClient() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("api/Provider.lym")
        provider.parent.createDirectories()
        val sibling = providerRoot.resolve("sibling/Names.lym")
        sibling.parent.createDirectories()
        sibling.writeText("""
            package sibling
            public type SelectedNat = Nat
            public type UnselectedNat = Nat
        """.trimIndent())
        fun publish(session: CompilationSession, suffix: String, stored: Int, archive: Path): Pair<String, LibraryTargets> {
            provider.writeText("""
                trusted package api
                public import sibling.SelectedNat
                private axiom assurance(n: Nat): n == n
                private class Storage$suffix(var value: Nat)
                private fun worker$suffix(initial: Nat): Nat #nothrow #requires static { valid: initial == initial } {
                    val storage = Storage$suffix(initial)
                    storage.value = $stored
                    return storage.value
                }
                public fun read(initial: Nat): Nat #nothrow #requires static { valid: initial == 37 } =
                    worker$suffix(initial) using (valid = assurance(initial))
                public class Counter(var count: Nat, var armed: Bool) {
                    public fun echo(value: Nat): Nat #total = value
                }
                public open class Root(val marker: Nat)
                public fun current(context counter: Counter): Nat #nothrow = counter.count

                public fun preserve(n: Nat): Nat #total #transparent = n
                private fun identity(n: Nat): Nat #total = n
                public fun left(n: Nat): Nat #total #transparent = identity(n)
                public fun right(n: Nat): Nat #total #transparent = identity(n)
                private theorem proof$suffix(n: Nat): n == n by proof { @exact(refl) }
                public theorem known(n: Nat): n == n by proof { @exact(proof$suffix(n)) }
            """.trimIndent())
            return session.publishExecutables(listOf(provider, sibling), listOf(providerRoot), archive,
                entries = listOf("api.read"), module = "api") { it }
        }

        val original = root.resolve("original.lymlib")
        val replacement = root.resolve("replacement.lymlib")
        val (before, after) = CompilationSession().use { publisher ->
            val first = publish(publisher, "Before", 17, original)
            val beforePrelude = publisher.checkPrelude()
            assertEquals(listOf("<prelude>"), beforePrelude.reusedModules)
            assertEquals(ModuleCheckWork(0, 0, 0), beforePrelude.moduleWork.getValue("<prelude>"))

            val second = publish(publisher, "After", 29, replacement)
            val occupied = Files.createDirectory(root.resolve("occupied.lymlib"))
            val sentinel = Files.writeString(occupied.resolve("sentinel"), "previous contents")
            assertFailsWith<IOException> { publish(publisher, "Unpublished", 41, occupied) }
            assertEquals("previous contents", Files.readString(sentinel))
            assertSame(beforePrelude.modules.single(), publisher.checkPrelude().modules.single())
            first to second
        }
        val apiName = provider.functionNames()
        Files.delete(provider)
        Files.delete(sibling)
        val (originalDigest, originalTargets) = before
        val (replacementDigest, replacementTargets) = after
        assertEquals(originalDigest, replacementDigest)
        assertEquals(originalDigest, originalTargets.publicationId)
        assertEquals(originalTargets.publicationId, replacementTargets.publicationId)
        assertContentEquals(Files.readAllBytes(original), Files.readAllBytes(replacement))
        val read = apiName("api.read")
        val workers = listOf(originalTargets to "workerBefore", replacementTargets to "workerAfter").map { (targets, worker) ->
            val executable = assertIs<CheckedExecutable.Effect>(targets.programs.getValue(read.value))
            assertEquals(read, executable.name)
            val target = executable.entry.executionTargets.single()
            assertEquals(worker, target.sourceDeclarationSpelling().substringAfterLast('.'))
            target
        }

        val clientRoot = root.resolve("consumer")
        val client = clientRoot.resolve("client/Entry.lym")
        client.parent.createDirectories()
        client.writeText("""
            package client
            public import api.read
            public import api.known
            import api.preserve
            import api.Counter
            import api.current
            import api.SelectedNat
            import api.left
            import api.right
            public type PublicNat = SelectedNat
            public theorem checked(n: Nat): preserve(n) == n by proof { @exact(known(n)) }
            public theorem shared(n: Nat): left(n) == right(n) by proof { @exact(refl) }
            public fun entry(n: Nat): Nat #nothrow = read(37) using (valid = known(37))
            public fun inspect(n: Nat): Nat #nothrow {
                val counter = Counter(n, true)
                return withContext(counter) { current() }
            }
            public fun inspectAgain(counter: Counter): Nat #nothrow = current(counter)
            internal fun echo(this: Counter, value: Nat): Nat #total = Nat.Succ(value)
            public fun ordinary(counter: Counter, value: Nat): Nat #total = counter.echo(value)
        """.trimIndent())

        CompilationSession(listOf(LogicLibraryInput(original, originalDigest))).use { session ->
            val first = session.check(listOf(client), listOf(clientRoot))
            val imported = first.selectExport("client.read").owner
            assertTrue(first.moduleWork.getValue("client").elaborationAttempts > 0)
            assertTrue(first.moduleWork.getValue("client").generatedContractConditions > 0)
            assertTrue(assertNotNull(imported.effectInterfaceOf(read)).noThrow)
            val assurance = assertNotNull(imported.axiomsOf(read)).single()
            assertEquals("assurance", assurance.value.substringAfterLast('.'))
            assertNull(imported.typeOf(assurance))
            assertNull(imported.effectProgramOf(read))
            assertNull(imported.effectExecutionEntryOf(read))
            val counter = assertNotNull(imported.nominalClassOf(LName("api.Counter")))
            assertEquals(listOf("count", "armed"), counter.fields.map { it.spelling })
            val base = assertNotNull(imported.nominalClassOf(LName("api.Root")))
            assertTrue(base.constructor.open)
            val baseMarker = assertNotNull(base.stable).fields.single()
            assertEquals("marker", baseMarker.spelling)
            assertEquals(LymTerm.Const(preludeName("lym.core.Nat")), baseMarker.type)
            val member = first.selectExport("client.ordinary")
            val call = assertIs<SirValue.Call>(assertNotNull(member.owner.programOf(member.name)).sir.returned)
            assertEquals(LName("api.Counter.echo"), call.name)
            assertNull(imported.programOf(call.name))
            val inspect = assertNotNull(first.effectExecutionEntry("client.inspect"))
            val currentName = apiName("api.current")
            val current = assertIs<CheckedExternalEffectTarget>(inspect.targetOf(currentName))
            assertNull(inspect.calleeOf(currentName))
            assertNotNull(current.publicationIdentity)
            assertSame(imported.effectInterfaceOf(currentName), current.sourceInterface)
            assertEquals(listOf(0), current.sourceInterface.callSignature.contextParameters)
            assertSame(counter, assertNotNull(current.nominalParameterOf(0)).declaration)
            assertFailsWith<CoreKernelException> { imported.replayDependencies(currentName) }
            val inspectProof = first.selectExport("client.inspect").owner.replayDependencies(inspect.name)
            assertContains(inspectProof.certificates.keys, inspect.name.child("\$normalExits"))
            assertTrue(currentName.child("\$normalExits") !in inspectProof.certificates)
            val known = LName("api.known")
            assertNotNull(imported.typeOf(known))
            val reexported = first.selectExport("client.known")
            assertSame(imported, reexported.owner)
            assertEquals(known, reexported.name)
            assertFailsWith<CoreKernelException> { reexported.owner.replay(reexported.name) }
            val unavailable = assertFailsWith<CoreKernelException> { reexported.owner.replayDependencies(reexported.name) }
            assertEquals("no exported theorem certificate for '$known'", unavailable.message)
            val local = first.selectExport("client.checked")
            val replay = local.owner.replayDependencies(local.name)
            assertEquals(setOf(local.name), replay.certificates.keys)
            assertContains(replay.opaqueTheorems, known)
            for (name in workers) {
                assertNull(imported.typeOf(name))
                assertNull(imported.effectInterfaceOf(name))
                assertNull(first.origin(name))
                assertFailsWith<LogicInputError> { first.declarationName(name.value) }
            }
            for (spelling in listOf("StorageBefore", "StorageAfter", "workerBefore", "workerAfter", "proofBefore", "proofAfter")) {
                val name = LName("api.$spelling")
                assertNull(imported.typeOf(name))
                assertNull(first.origin(name))
            }

            session.replaceLibraries(listOf(LogicLibraryInput(replacement, replacementDigest)))
            assertFailsWith<LogicInputError> {
                session.replaceLibraries(listOf(
                    LogicLibraryInput(original, originalDigest),
                    LogicLibraryInput(replacement, "0".repeat(64)),
                ))
            }
            val second = session.check(listOf(client), listOf(clientRoot))
            assertSame(imported, second.selectExport("client.read").owner)
            assertSame(first.selectExport("client.entry").owner, second.selectExport("client.entry").owner)
            assertSame(local.owner, second.selectExport("client.checked").owner)
            assertTrue("client" in second.reusedModules)
            assertEquals(ModuleCheckWork(0, 0, 0), second.moduleWork.getValue("client"))
            assertTrue(assertNotNull(second.origin(read)).startsWith("${replacement.toRealPath()}!"))
            assertEquals(replacementTargets.logicSha256, second.libraryOrigins.getValue(read.value))

            val clientName = client.functionNames()
            val forwardingArchive = root.resolve("forwarding.lymlib")
            val (forwardingDigest, targets) = session.publishExecutables(listOf(client), listOf(clientRoot), forwardingArchive) { it }
            val programs = targets.programs
            assertEquals(listOf("entry", "inspect", "inspectAgain", "ordinary").map { clientName("client.$it").value }.toSet(),
                programs.keys)
            assertIs<CheckedExecutable.Pure>(programs.getValue(clientName("client.ordinary").value))
            val exportedInspect = assertIs<CheckedExecutable.Effect>(programs.getValue(clientName("client.inspect").value)).entry
            val exportedAgain = assertIs<CheckedExecutable.Effect>(programs.getValue(clientName("client.inspectAgain").value)).entry
            assertSame(assertIs<CheckedExternalEffectTarget>(exportedInspect.targetOf(currentName)),
                exportedAgain.targetOf(currentName))
            val allocation = effectTerminators(exportedInspect.sir.blocks).filterIsInstance<SirEffectTerminator.AllocateObject>().single()
            assertSame(assertNotNull(exportedInspect.allocationOf(allocation)), exportedAgain.nominalParameterOf(0))
            assertFailsWith<IllegalStateException> {
                session.publishExecutables(listOf(client), listOf(clientRoot), forwardingArchive, entries = listOf("client.inspect", "client.entry")) {
                    assertEquals(setOf(clientName("client.entry").value, clientName("client.inspect").value), it.programs.keys)
                    error("backend stopped")
                }
            }
            assertEquals(forwardingDigest, ArtifactIdentity.file(forwardingArchive).hex)
            val selectedApi = replacementTargets.logicSha256
            assertEquals(selectedApi, targets.libraryOrigins.getValue(read.value))
            val forwardingInput = LogicLibraryInput(forwardingArchive, forwardingDigest)
            val forwardingContents = PublishedLogicLibrary.read(forwardingInput).contents
            val forwardingClaim = forwardingContents.modules.getValue("client")
            val expectedApi = ArtifactIdentity.parse(replacementDigest)
            assertEquals(mapOf("api" to expectedApi, "sibling" to expectedApi), forwardingClaim.externalInterfaces)
            assertEquals(setOf("lym.core", "api"), forwardingClaim.interfaceImports)
            assertEquals(setOf("client"), forwardingContents.packageModules.keys)

            val incompatible = root.resolve("other-api.lymlib")
            val apiContents = PublishedLogicLibrary.read(LogicLibraryInput(replacement, replacementDigest)).contents
            val bootstrap = apiContents.bootstrap + ("lym.core" to ArtifactIdentity.content(byteArrayOf(2)))
            Files.write(incompatible, LogicLibraryCodec.encode(apiContents.copy(bootstrap = bootstrap)))

            session.replaceLibraries(listOf(forwardingInput))
            assertContains(assertFailsWith<LogicInputError> { session.checkLibraryFor("client.entry") }.message.orEmpty(),
                "missing external interface for dependency 'api'")
            session.replaceLibraries(listOf(forwardingInput, LogicLibraryInput(incompatible, ArtifactIdentity.file(incompatible).hex)))
            assertContains(assertFailsWith<LogicInputError> { session.checkLibraryFor("client.entry") }.message.orEmpty(),
                "external interface identity differs for dependency 'api'")
            session.replaceLibraries(listOf(forwardingInput, LogicLibraryInput(replacement, replacementDigest)))
            val installed = session.checkLibraryFor("client.entry")
            assertEquals("api", installed.selectExport("client.read").owner.name)
            assertEquals("client", installed.selectExport("client.entry").owner.name)
            assertEquals(setOf(assurance), installed.selectExport("client.entry").owner.axiomsOf(clientName("client.entry")))
            session.replaceLibraries(listOf(forwardingInput, LogicLibraryInput(original, originalDigest)))
            val reused = session.checkLibraryFor("client.entry")
            assertSame(installed.selectExport("client.entry").owner, reused.selectExport("client.entry").owner)
            assertTrue(assertNotNull(reused.origin(read)).startsWith("${original.toRealPath()}!"))

            val surface = assertNotNull(forwardingClaim.surface)
            val alias = surface.core.filterIsInstance<CoreInterfaceEntry.Definition>()
                .single { it.declaration.name == LName("client.PublicNat") }
            val changed = CoreInterfaceEntry.Definition(alias.declaration.copy(value = LymTerm.Const(LName("sibling.UnselectedNat"))))
            val alteredCore = surface.core.map { if (it === alias) changed else it }
            val altered = PublishedModuleInterface(alteredCore, surface.effects, surface.signatures, surface.accessors,
                surface.ghostParameters, surface.nominalClasses)
            val invalidScope = root.resolve("unselected-sibling.lymlib")
            Files.write(invalidScope, LogicLibraryCodec.encode(forwardingContents.copy(
                modules = mapOf("client" to forwardingClaim.copy(surface = altered)))))
            session.replaceLibraries(listOf(LogicLibraryInput(invalidScope, ArtifactIdentity.file(invalidScope).hex),
                LogicLibraryInput(original, originalDigest)))
            assertContains(assertFailsWith<LogicInputError> { session.checkLibraryFor("client.entry") }.message.orEmpty(),
                "declaration 'sibling.UnselectedNat' is not visible")

            session.replaceLibraries(listOf(LogicLibraryInput(original, originalDigest)))
            client.writeText("""
                package client
                import api.read
                public fun entry(n: Nat): Nat #nothrow = read(n)
            """.trimIndent())
            assertContains(assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(clientRoot)) }.message.orEmpty(),
                "missing static evidence for precondition 'valid' of '${read}'")

            val derivedRoot = root.resolve("derived")
            val childSource = derivedRoot.resolve("derived/Child.lym")
            childSource.parent.createDirectories()
            childSource.writeText("""
                package derived
                import api.Root
                public class Child(marker: Nat): Root(marker)
                public ghost fun saved(value: Child): Nat #transparent = value.marker
                public theorem savedMatchesMarker(value: Child): saved(value) == value.marker
                    by proof { @exact(refl) }
            """.trimIndent())
            val derived = session.check(listOf(childSource), listOf(derivedRoot))
            val selectedChild = derived.selectExport("derived.Child")
            val child = assertNotNull(selectedChild.owner.nominalClassOf(selectedChild.name))
            val stable = assertNotNull(child.stable)
            assertNotNull(stable.parentView)
            val inheritedMarker = stable.fields.single()
            assertEquals(baseMarker.spelling to baseMarker.type, inheritedMarker.spelling to inheritedMarker.type)
            val theorem = derived.selectExport("derived.savedMatchesMarker")
            val proposition = assertNotNull(theorem.owner.typeOf(theorem.name))
            assertContains(termDependencies(proposition, null), inheritedMarker.getter.name)
        }
    }
}
