package lymc.toolchain

import java.math.BigInteger
import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.termDependencies
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.installation.CheckedExecutable
import lymc.installation.RuntimeDataType
import lymc.installation.RuntimeNominalType
import lymc.signature.preludeName
import lymc.sir.SirFunction
import lymc.sir.SirValue
import org.junit.jupiter.api.io.TempDir

class LogicLibraryTest {
    @TempDir lateinit var root: Path

    @Test fun executableSelectionKeepsOriginalWorkersThroughReexportsAndLibraryReplay() {
        val provider = source("producer/lib/Execution.lym", """
            package lib
            public class Cell(var value: Nat)
            public fun keep(value: Nat): Nat #total = value
            public fun store(cell: Cell, value: Nat): Nat #nothrow {
                val next = keep(value)
                cell.value = next
                return cell.value
            }
            public fun gated(cell: Cell, value: Nat): Nat #nothrow #requires static { value == 37 } {
                return store(cell, value)
            }
            public theorem law(value: Nat): value == value by proof { @exact(refl) }
        """)
        val declared = provider.functionNames()
        val published = publish(provider)
        Files.delete(provider)
        val consumer = source("consumer/client/Api.lymx", """
            package client
            public import lib.keep as same
            public import lib.store as write
            public import lib.gated
            public import lib.law
        """)
        CompilationSession(listOf(published)).use { session ->
            val checked = session.check(listOf(consumer), listOf(root.resolve("consumer")))
            val pure = assertIs<CheckedExecutable.Pure>(checked.executable("client.same"))
            val effect = assertIs<CheckedExecutable.Effect>(checked.executable("client.write"))
            assertEquals(declared("lib.keep"), pure.name)
            assertEquals(declared("lib.store"), effect.entry.sir.name)
            val libraryPure = session.libraryExecutable("lib.keep")
            val libraryEffect = session.libraryExecutable("lib.store")
            assertEquals(pure.name, assertIs<CheckedExecutable.Pure>(libraryPure.executable).name)
            assertEquals(effect.name, assertIs<CheckedExecutable.Effect>(libraryEffect.executable).name)
            assertEquals(published.sha256, libraryPure.logicSha256)
            assertEquals(published.sha256, libraryEffect.logicSha256)

            for (select in listOf({ checked.executable("client.law") }, { session.libraryExecutable("lib.law") })) {
                assertContains(assertFailsWith<LogicInputError> { select() }.message.orEmpty(),
                    "'lib.law' is not an executable program declaration")
            }
            val gated = assertIs<CheckedExecutable.Effect>(checked.executable("client.gated"))
            val missing = assertFailsWith<CoreKernelException> { gated.entry }.message.orEmpty()
            assertContains(missing, "needs a checked source call supplying its static preconditions")
            assertEquals(missing, assertFailsWith<CoreKernelException> { session.libraryExecutable("lib.gated") }.message)
        }
    }

    @Test fun independentlyInstallsANominalClassFromACheckedRecipe() {
        val provider = source("producer/lib/Cell.lymx", """
            package lib
            public class Cell(var value: Nat, var spare: Nat)
        """)
        val client = source("consumer/client/Main.lymx", """
            package client
            public import lib.Cell
            public fun keep(cell: Cell): Cell = cell
        """)
        val published = publish(provider)
        val contents = PublishedLogicLibrary.read(published).contents
        val claim = contents.modules.getValue("lib")
        val step = claim.steps.single()
        val recipe = step.candidate as DeclarationCandidate.NominalClass
        val first = recipe.recipe.parameters.first()
        val duplicateField = DeclarationCandidate.NominalClass(recipe.name, List(2) { first.spelling to first.type }, recipe.exported)
        val broken = writeVariant(contents, claim.copy(steps = listOf(step.copy(candidate = duplicateField))))
        Files.delete(provider)

        assertContains(assertFailsWith<LogicInputError> { inspect(client, broken) }.message.orEmpty(),
            "invalid primary field names")
        val checked = inspect(client, published)
        val exported = checked.selectExport("client.Cell")
        assertEquals(recipe.name, exported.name)
        val layout = assertNotNull(exported.owner.nominalClassOf(exported.name))
        assertEquals(listOf("value", "spare"), layout.fields.map { it.spelling })
    }

    @Test fun genericPureNominalMembersReplayWithTheirOwnReceiverTelescope() {
        val provider = source("producer/lib/Box.lym", """
            package lib
            universe u
            public class Box<A: Type u, n: Size>(var stored: A) {
                public fun echo<B: Type u>(value: B): B #total #transparent = value
            }
        """)
        val input = publish(provider)
        val contents = PublishedLogicLibrary.read(input).contents
        val publication = contents.modules.getValue("lib")
        val step = publication.steps.single()
        val owner = assertIs<DeclarationCandidate.NominalClass>(step.candidate)
        val member = owner.members.single()
        val method = assertIs<DeclarationCandidate.Program>(member.program)
        val sir = method.sir
        assertEquals(3, sir.genericParameterCount)
        val types = sir.parameterTypes.toMutableList()
        val receiver = assertIs<LymTerm.App>(types[3])
        val family = assertIs<LymTerm.App>(receiver.function)
        // B has the same sort as A, but the authored receiver carries A.
        types[3] = receiver.copy(function = family.copy(argument = bound(0)))
        val wrongSir = SirFunction(sir.name, sir.universeParameters, types, sir.returnType, sir.returned, sir.genericParameterCount)
        val changed = DeclarationCandidate.NominalClass(owner.name, owner.recipe, owner.exported,
            listOf(member.copy(program = method.copy(sir = wrongSir))))
        val wrong = writeVariant(contents, publication.copy(steps = listOf(step.copy(candidate = changed))))
        Files.delete(provider)

        val client = source("consumer/use/Client.lym", """
            package use
            import lib.Box
            universe v
            public theorem keeps<A: Type v, n: Size>(box: Box<A, n>, value: A): box.echo<A>(value) == value by proof { @exact(refl) }
            public fun pass(box: Box<Bool, 2>, value: Nat): Nat #total #ensures { result == value } = box.echo<Nat>(value)
        """)
        val rejected = assertFailsWith<LogicInputError> { inspect(client, wrong) }
        assertContains(rejected.message.orEmpty(), "member 'lib.Box.echo' requires the declared owner 'lib.Box' as its receiver")
        val checked = inspect(client, input)
        val keeps = checked.selectExport("use.keeps")
        keeps.owner.replay(keeps.name)
        val pass = checked.selectExport("use.pass")
        pass.owner.replay(pass.name)
        val parameters = checked.program("use.pass").prepare().function.runtimeParameters
        assertEquals(listOf(0, 1), parameters.map { it.sourceIndex })
        val receiverLayout = assertIs<RuntimeNominalType>(parameters[0].type)
        assertEquals(LName("lib.Box"), receiverLayout.name)
        assertEquals(listOf(LymTerm.Const(preludeName("lym.core.Bool"))), receiverLayout.fieldTypes)
        assertEquals(RuntimeDataType(preludeName("lym.core.Nat")), parameters[1].type)
    }

    @Test fun independentlyInstallsPrivateEvidenceAndReexportsWithTheProviderSourcesGone() {
        val leaf = source("producer/leaf/Box.lymx", """
            package leaf
            public inductive class Box<A: Type>(item: A): Type
            public fun read<A: Type>(this: Box<A>): A #transparent = this.item
            public fun read<A: Type>(this: Box<A>, fallback: Bool): Bool #transparent = fallback
            public theorem reflexive(n: Nat): n == n by proof { @exact(hidden(n)) }
            private theorem hidden(n: Nat): n == n by proof { @exact(refl) }
        """)
        val facade = source("producer/api/Facade.lymx", """
            package api
            public import leaf.Box
            public import leaf.Box.read as get
            public import leaf.reflexive as sound
        """)
        val published = publish(facade)
        Files.delete(facade)
        Files.delete(leaf)
        val client = source("consumer/client/Main.lymx", """
            package client
            import api.Box
            import api.get
            import api.sound
            public theorem agrees(n: Nat): n == n by proof { @exact(sound(n = n)) }
            public fun entry(): Nat #ensures { result == 7 } = Box<Nat>(7).get()
            public fun flag(): Bool #ensures { result == false } = Box<Nat>(7).get(false)
        """)
        val declared = client.functionNames()
        CompilationSession(listOf(published)).use { session ->
            val checked = session.check(listOf(client), listOf(root.resolve("consumer")))
            assertEquals(listOf("leaf", "api"), checked.importedPackages)
            assertEquals(listOf("client"), checked.rebuiltModules.filterNot { it == "<prelude>" })
            assertTrue(assertNotNull(checked.origin(LName("leaf.reflexive"))).startsWith("${published.file.toRealPath()}!"))
            assertEquals(declared("client.entry"), checked.program("entry").sir.name)
            checked.modules.single().replay(LName("client.agrees"))
            checked.modules.single().replay(declared("client.entry"))
            checked.modules.single().replay(declared("client.flag"))
            val warm = session.check(listOf(client), listOf(root.resolve("consumer")))
            assertEquals(listOf("<prelude>", "leaf", "api", "client"), warm.reusedModules)
            assertTrue(warm.importedPackages.isEmpty())
        }
    }

    @Test fun publicationProtectsEverySuppliedArchiveEvenWhenTheirContentsMatch() {
        val provider = source("producer/lib/Value.lymx", "package lib\npublic fun value(): Nat = 7")
        val original = publish(provider)
        val duplicate = Files.copy(original.file, root.resolve("duplicate.lymlib"))
        val alias = Files.createSymbolicLink(root.resolve("alias.lymlib"), duplicate.fileName)
        val clientRoot = root.resolve("consumer")
        val client = source("consumer/client/Main.lymx", """
            package client
            import lib.value
            public fun entry(): Nat = value()
        """)
        val bytes = Files.readAllBytes(original.file)
        CompilationSession(listOf(original, LogicLibraryInput.localSnapshot(duplicate, original.sha256))).use { session ->
            for (output in listOf(duplicate, alias)) {
                val rejection = assertFailsWith<LogicInputError> { session.writeLocalBuildSnapshot(listOf(client), listOf(clientRoot), output) }
                assertContains(rejection.message.orEmpty(), "library output would overwrite an input")
            }
            assertContentEquals(bytes, Files.readAllBytes(duplicate))
            assertTrue(Files.isSymbolicLink(alias))

            val output = Files.writeString(root.resolve("client.lymlib"), "previous output")
            val digest = session.writeLocalBuildSnapshot(listOf(client), listOf(clientRoot), output)
            assertEquals(setOf("lib", "client"), PublishedLogicLibrary.read(LogicLibraryInput.localSnapshot(output, digest)).contents.modules.keys)
        }
    }

    @Test fun publicationProtectsAnAliasOfADiscoveredDependencySource() {
        val producerRoot = root.resolve("producer")
        val provider = source("producer/lib/Value.lymx", "package lib\npublic fun value(): Nat = 7")
        val client = source("producer/client/Main.lymx", """
            package client
            import lib.value
            public fun entry(): Nat = value()
        """)
        val output = Files.createSymbolicLink(root.resolve("client.lymlib"), root.relativize(provider))
        val bytes = Files.readAllBytes(provider)
        val rejection = assertFailsWith<LogicInputError> {
            CompilationSession().use { it.writeLocalBuildSnapshot(listOf(client), listOf(producerRoot), output) }
        }
        assertContains(rejection.message.orEmpty(), "library output would overwrite a dependency source")
        assertTrue(Files.isSymbolicLink(output))
        assertContentEquals(bytes, Files.readAllBytes(provider))
    }

    @Test fun anExplicitDigestCannotApproveAChangedProgramOrMissingCertificate() {
        val provider = source("producer/lib/Value.lymx", """
            package lib
            public fun entry(): Nat #ensures { result == 7 } = 7
        """)
        val declared = provider.functionNames()
        val client = source("consumer/client/Main.lymx", """
            package client
            public import lib.entry
        """)
        val good = publish(provider)
        val contents = PublishedLogicLibrary.read(good).contents
        val claim = contents.modules.getValue("lib")
        val step = claim.steps.single()
        val program = step.candidate as DeclarationCandidate.Program
        val sir = program.sir
        val different = SirFunction(
            sir.name, sir.universeParameters, sir.parameterTypes, sir.returnType,
            SirValue.Natural(BigInteger.valueOf(8)), sir.genericParameterCount, sir.postcondition,
        )
        val wrongBody = writeVariant(contents, claim.copy(steps = listOf(step.copy(candidate = program.copy(sir = different)))))
        val missingProof = writeVariant(contents, claim.copy(steps = listOf(step.copy(candidate = program.copy(certificate = null)))))
        Files.delete(provider)

        assertContains(assertFailsWith<LogicInputError> { inspect(client, wrongBody) }.message.orEmpty(), "cannot install 'lib'")
        assertContains(assertFailsWith<LogicInputError> { inspect(client, missingProof) }.message.orEmpty(), "missing certificate")
        assertContains(assertFailsWith<LogicInputError> { inspect(client, wrongBody.copy(sha256 = good.sha256)) }
            .message.orEmpty(), "SHA-256 does not match")
        assertEquals(declared("lib.entry"), inspect(client, good).program("entry").sir.name)
        val exported = CompilationSession(listOf(good)).use { it.libraryExecutable("lib.entry") }
        assertEquals(good.sha256, exported.logicSha256)
        assertEquals(declared("lib.entry"), assertIs<CheckedExecutable.Pure>(exported.executable).program.sir.name)
    }

    @Test fun aValidReplacementBodyAndProofCannotOverrideTheOriginalSource() {
        val providerText = """
            package lib
            import lym.core.*
            public fun identity<A: Type>(x: A): A #total #ensures { result == x } = x
            public fun seven(): Nat #total #ensures { result == 7 } = identity(7)
        """.trimIndent()
        val provider = source("producer/lib/Wrappers.lym", providerText)
        val declared = provider.functionNames()
        val client = source("consumer/client/Main.lym", "package client\npublic import lib.seven")
        val original = publish(provider)
        provider.writeText(providerText.replace("result == 7", "result == 8").replace("identity(7)", "identity(8)"))
        val alternateFile = root.resolve("alternate.lymlib")
        val alternateDigest = CompilationSession().use {
            it.writeLocalBuildSnapshot(listOf(provider), listOf(root.resolve("producer")), alternateFile)
        }
        val alternate = LogicLibraryInput.localSnapshot(alternateFile, alternateDigest)
        Files.delete(provider)

        for (input in listOf(original, alternate)) {
            val export = inspect(client, input).selectExport("client.seven")
            export.owner.replay(export.name)
            assertEquals(emptySet(), export.owner.axiomsOf(export.name))
        }

        val name = declared("lib.seven")
        val contents = PublishedLogicLibrary.read(original).contents
        val claim = contents.modules.getValue("lib")
        val step = claim.steps.single { it.candidate.replayName == name }
        val originalProgram = assertIs<DeclarationCandidate.Program>(step.candidate)
        val alternateModule = PublishedLogicLibrary.read(alternate).contents.modules.getValue("lib")
        val alternateStep = alternateModule.steps.single { it.candidate.replayName == name }
        val alternateProgram = assertIs<DeclarationCandidate.Program>(alternateStep.candidate)
        val alternateProof = assertNotNull(alternateProgram.certificate)
        assertEquals(originalProgram.definition.type, alternateProgram.definition.type)
        assertNotEquals(originalProgram.definition.value, alternateProgram.definition.value)
        assertNotEquals(assertNotNull(originalProgram.certificate).type, alternateProof.type)

        val replacement = step.copy(candidate = originalProgram.copy(
            definition = alternateProgram.definition, certificate = alternateProof))
        val changed = writeVariant(contents, claim.copy(steps = claim.steps.map { if (it === step) replacement else it }))
        val rejected = assertFailsWith<LogicInputError> { inspect(client, changed) }
        assertContains(rejected.message.orEmpty(), "checked body differs from the SIR natural literal")
    }

    @Test fun rechecksBootstrapIdentityAndTheFileImportGrants() {
        val provider = source("producer/lib/Value.lymx", "package lib\npublic fun entry(): Nat = 1")
        val client = source("consumer/client/Main.lymx", "package client\npublic import lib.entry")
        val good = publish(provider)
        val contents = PublishedLogicLibrary.read(good).contents
        val claim = contents.modules.getValue("lib")
        val pkg = claim.packages.getValue("lib")
        val file = pkg.files.single()
        val hiddenByPackage = preludeName("lym.math.nat.order.natLeBool")
        val outOfScope = writeVariant(contents, claim.copy(packages = mapOf("lib" to
            pkg.copy(files = listOf(file.copy(importedNames = file.importedNames + hiddenByPackage))))))
        val otherCore = writeVariant(contents.copy(bootstrap = contents.bootstrap + ("lym.core" to ArtifactIdentity.content(byteArrayOf(0)))), claim)
        Files.delete(provider)

        assertContains(assertFailsWith<LogicInputError> { inspect(client, outOfScope) }.message.orEmpty(), "unavailable import")
        assertContains(assertFailsWith<LogicInputError> { inspect(client, otherCore) }.message.orEmpty(), "bootstrap package 'lym.core' differs")
    }

    @Test fun preservesExplicitAxiomAuthorityAndTheClientsTransitiveTrustSummary() {
        val provider = source("producer/lib/Facts.lymx", """
            trusted package lib
            public axiom witnessed(n: Nat): n == n
        """)
        val client = source("consumer/client/Main.lymx", """
            package client
            import lib.witnessed
            public theorem uses(n: Nat): n == n by proof { @exact(witnessed(n)) }
        """)
        val published = publish(provider)
        val contents = PublishedLogicLibrary.read(published).contents
        val claim = contents.modules.getValue("lib")
        val pkg = claim.packages.getValue("lib")
        val missingGrant = writeVariant(contents, claim.copy(packages = mapOf("lib" to
            pkg.copy(files = pkg.files.map { it.copy(explicitAxioms = emptySet()) }))))
        Files.delete(provider)

        val module = inspect(client, published).modules.single()
        val theorem = LName("client.uses")
        module.replay(theorem)
        assertEquals(setOf(LName("lib.witnessed")), module.axiomsOf(theorem))
        assertContains(assertFailsWith<LogicInputError> { inspect(client, missingGrant) }.message.orEmpty(), "inconsistent explicit axioms")
    }

    @Test fun publishesAndReplaysOneModuleWithSeveralPackageScopes() {
        val api = source("producer/lib/api/Api.lymx", """
            package lib.api
            public import lib.impl.unpack
            public inductive class Box(item: Nat): Type
            public fun wrap(n: Nat): Nat #transparent = unpack(Box(n))
        """)
        val impl = source("producer/lib/impl/Implementation.lymx", """
            package lib.impl
            import lib.api.Box
            internal fun identity(n: Nat): Nat #transparent = n
            public fun unpack(box: Box): Nat #transparent = identity(box.item)
        """)
        val declared = impl.functionNames()
        val group = SourceModule("boxlib", listOf("lib.api", "lib.impl"))
        val published = publish(api, listOf(group))
        val contents = PublishedLogicLibrary.read(published).contents
        val claim = contents.modules.values.single()
        assertEquals("boxlib", claim.name)
        assertEquals(group.packages, claim.packages.keys.toList())
        assertEquals(listOf("lym.core", "lym.logic"), claim.imports)
        claim.imports.forEach { assertContains(contents.bootstrap.keys, it) }

        val apiScope = claim.packages.getValue("lib.api")
        val file = apiScope.files.single()
        val illegal = file.copy(importedNames = file.importedNames + declared("lib.impl.identity"))
        val wrongScope = writeVariant(contents, claim.copy(packages = claim.packages +
            (apiScope.name to apiScope.copy(files = listOf(illegal)))))
        Files.delete(api)
        Files.delete(impl)
        val client = source("consumer/client/Main.lymx", """
            package client
            import lib.api.Box
            public import lib.api.unpack
            import lib.api.wrap
            import lib.impl.unpack as direct
            public fun entry(): Nat #ensures { result == 7 } = wrap(unpack(Box(direct(Box(7)))))
        """)
        assertContains(assertFailsWith<LogicInputError> { inspect(client, wrongScope) }.message.orEmpty(), "unavailable import")
        CompilationSession(listOf(published)).use { session ->
            val checked = session.check(listOf(client), listOf(root.resolve("consumer")))
            assertEquals(group.packages, checked.importedPackages)
            assertEquals(listOf("client"), checked.rebuiltModules.filterNot { it == "<prelude>" })
            assertTrue(checked.moduleWork.getValue("client").elaborationAttempts > 0)
            assertEquals(ModuleCheckWork(0, 0, 0), checked.moduleWork.getValue(group.name))
            checked.modules.single().replay(client.functionName("client.entry"))
            val replacement = Files.copy(published.file, root.resolve("boxlib-copy.lymlib"))
            session.replaceLibraries(listOf(LogicLibraryInput.localSnapshot(replacement, published.sha256)))
            assertFailsWith<LogicInputError> {
                session.replaceLibraries(listOf(LogicLibraryInput.localSnapshot(published.file, "0".repeat(64))))
            }
            val warm = session.check(listOf(client), listOf(root.resolve("consumer")))
            assertEquals(listOf("<prelude>", group.name, "client"), warm.reusedModules)
            assertEquals(ModuleCheckWork(0, 0, 0), warm.moduleWork.getValue("client"))
            assertSame(checked.modules.single(), warm.modules.single())
            assertSame(checked.selectExport("client.unpack").owner, warm.selectExport("client.unpack").owner)
            assertTrue(assertNotNull(warm.origin(declared("lib.impl.unpack"))).startsWith("${replacement.toRealPath()}!"))
            val selected = session.libraryExecutable("lib.impl.unpack")
            assertIs<CheckedExecutable.Pure>(selected.executable)
            assertEquals(published.sha256, selected.logicSha256)
        }
    }

    @Test fun qualifiedExportsUseTheSamePackageInSourceAndArchive() {
        val base = source("producer/base/Names.lymx", """
            package base
            public inductive class Lane: Type {
                case pick: Lane
                case absent: Lane
            }
        """)
        val facade = source("producer/demo/Api.lymx", """
            package demo
            public import base.Lane
            public import base.Lane as Alternate
        """)
        val nested = source("producer/demo/Lane/Values.lymx", """
            package demo.Lane
            public fun pick(): Nat = 7
        """)
        val group = SourceModule("nested", listOf("demo", "demo.Lane"))
        val nestedPick = nested.functionName("demo.Lane.pick")
        fun assertQualifiedExports(select: (String) -> CheckedDeclaration) {
            assertEquals(nestedPick, select("demo.Lane.pick").name)
            assertEquals(LName("base.Lane.pick"), select("demo.Alternate.pick").name)
            val missing = assertFailsWith<LogicInputError> { select("demo.Lane.absent") }
            assertContains(missing.message.orEmpty(), "unknown exported declaration 'demo.Lane.absent'")
        }

        CompilationSession(emptyList(), listOf(group)).use { session ->
            val checked = session.check(listOf(facade, nested), listOf(root.resolve("producer")))
            assertQualifiedExports(checked::selectExport)
            assertEquals(LName("base.Lane.pick"), checked.selectExport("Lane.pick").name)
            assertEquals(nestedPick, checked.selectExport("pick").name)
        }

        val archive = publish(facade, listOf(group))
        listOf(base, facade, nested).forEach(Files::delete)
        CompilationSession(listOf(archive)).use { session ->
            assertQualifiedExports { symbol -> session.checkLibraryFor(symbol).selectExport(symbol) }
        }
    }

    @Test fun checksAndReplaysDefaultsThroughTheirVisibleAuthority() {
        val sourceRoot = root.resolve("producer")
        val app = source("producer/app/Entry.lymx", """
            package app
            import policy.Ready
            public fun entry(): Nat = if (Ready) 7 else 9
        """)
        val policy = source("producer/policy/Ready.lymx", """
            package policy
            import lym.logic.*
            public inductive class Ready: Prop { case ok: Ready }

            @decisionFor(Ready)
            public fun decideReady(): Decidable<Ready> = witness()

            private fun witness(): Decidable<Ready> = Decidable.isTrue<Ready>(Ready.ok)
        """)
        val clientRoot = root.resolve("consumer")
        val client = source("consumer/client/Entry.lymx", """
            package client
            import app.entry as published
            import policy.Ready
            public fun entry(): Nat = if (Ready) published() else 0
        """)
        val group = SourceModule("rules", listOf("app", "policy"))
        CompilationSession(emptyList(), listOf(group)).use { session ->
            val checked = session.check(listOf(app), listOf(sourceRoot))
            assertEquals(app.functionName("app.entry"), checked.program("entry").sir.name)
            val warm = session.check(listOf(app), listOf(sourceRoot))
            assertEquals(listOf("<prelude>", group.name), warm.reusedModules)
            val separate = session.check(listOf(client), listOf(sourceRoot, clientRoot))
            assertEquals(client.functionName("client.entry"), separate.program("entry").sir.name)

            val originalPolicy = Files.readString(policy)
            policy.writeText(originalPolicy + "\n@decisionFor(Ready)\npublic fun another(): Decidable<Ready> = witness()\n")
            val ambiguity = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(sourceRoot, clientRoot)) }
            assertContains(ambiguity.message.orEmpty(), "ambiguous default Decidable")
            policy.writeText(originalPolicy)
        }

        val published = publish(app, listOf(group))
        val contents = PublishedLogicLibrary.read(published).contents
        val claim = contents.modules.getValue(group.name)
        val name = LName("policy.decideReady")
        val appStep = claim.steps.single { it.candidate.replayName == app.functionName("app.entry") }
        val call = assertIs<DeclarationCandidate.Program>(appStep.candidate).definition
        assertTrue(name in termDependencies(call.type, call.value))
        val registration = claim.steps.single { it.candidate.replayName == name }
        val declared = assertIs<DeclarationCandidate.Program>(registration.candidate)
        val missing = writeVariant(contents, claim.copy(steps = claim.steps.map { step ->
            if (step === registration) step.copy(candidate = declared.copy(decision = null)) else step
        }))

        Files.delete(app)
        Files.delete(policy)
        val restored = inspect(client, published)
        assertEquals(group.packages, restored.importedPackages)
        assertEquals(client.functionName("client.entry"), restored.program("entry").sir.name)
        assertContains(assertFailsWith<LogicInputError> { inspect(client, missing) }.message.orEmpty(), "policy.decideReady")

        client.writeText("""
            package client
            import policy.Ready
            import lym.logic.Decidable
            public fun byName(): Decidable<Ready> = decideReady()
        """.trimIndent())
        assertContains(assertFailsWith<LogicDiagnostic> { inspect(client, published) }.message.orEmpty(), "decideReady")
    }

    private fun publish(source: Path, modules: List<SourceModule> = emptyList()): LogicLibraryInput {
        val file = root.resolve("provider.lymlib")
        val digest = CompilationSession(emptyList(), modules).use { it.writeLocalBuildSnapshot(listOf(source), listOf(root.resolve("producer")), file) }
        return LogicLibraryInput.localSnapshot(file, digest)
    }

    private fun writeVariant(contents: LogicLibraryContents, claim: PublishedLogicModule): LogicLibraryInput {
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + (claim.name to claim)))
        val path = Files.createTempFile(root, "variant-", ".lymlib")
        Files.write(path, bytes)
        return LogicLibraryInput.localSnapshot(path, ArtifactIdentity.content(bytes).hex)
    }

    private fun inspect(source: Path, input: LogicLibraryInput): CheckedCompilation =
        CompilationSession(listOf(input)).use { it.check(listOf(source), listOf(root.resolve("consumer"))) }

    private fun source(path: String, text: String): Path = root.resolve(path).also {
        it.parent.createDirectories()
        it.writeText(text.trimIndent())
    }
}
