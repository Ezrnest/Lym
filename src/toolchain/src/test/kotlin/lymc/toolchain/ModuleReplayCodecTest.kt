package lymc.toolchain

import java.io.ByteArrayOutputStream
import java.io.DataInputStream
import java.io.DataOutputStream
import java.io.IOException
import java.math.BigInteger
import java.nio.ByteBuffer
import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.core.CoreBinding
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.bound
import lymc.core.level
import lymc.core.universeParam
import lymc.elab.DeclarationCandidate
import lymc.elab.DeclarationShape
import lymc.elab.LogicSymbol
import lymc.frontend.SourceShape
import lymc.frontend.ast.Visibility
import lymc.frontend.spanOf
import lymc.installation.EffectNormalProof
import lymc.installation.EffectProofs
import lymc.installation.PreludeOrigin
import lymc.installation.PublishedEffectSignature
import lymc.installation.PublishedModuleInterface
import lymc.installation.PublishedVirtualAccessAdmission
import lymc.signature.CallPhase
import lymc.signature.CallRequirement
import lymc.signature.CallableSignature
import lymc.signature.NominalFieldName
import lymc.signature.RuntimeDecisionArgument
import lymc.signature.RuntimeRequirement
import lymc.signature.RuntimeRequirementArgument
import lymc.signature.RuntimeRequirementFailure
import lymc.sir.CallableContract
import lymc.sir.CallableGuarantees
import lymc.sir.EffectArgumentTelescope
import lymc.sir.EffectCallInstance
import lymc.sir.EffectEntryObservation
import lymc.sir.EffectEntryPath
import lymc.sir.EffectRequirement
import lymc.sir.EffectIterationResult
import lymc.sir.EffectRegionResult
import lymc.sir.PartialLoopWorkerCandidate
import lymc.sir.RuntimeGuardCallee
import lymc.sir.RuntimeGuardObservation
import lymc.sir.RuntimeGuardSite
import lymc.sir.SirCleanupTransfers
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectRegion
import lymc.sir.SirEffectTerminator
import lymc.sir.SirFunction
import lymc.sir.SirHeapProjection
import lymc.sir.SirLocalStateLayout
import lymc.sir.SirLoopControl
import lymc.sir.SirLoopCapture
import lymc.sir.SirLoopRefinement
import lymc.sir.SirNormalEdge
import lymc.sir.SirPartialLoopSignature
import lymc.sir.SirPreservedLocal
import lymc.sir.SirSourcePoint
import lymc.sir.SirStateProjection
import lymc.sir.SirValue
import org.junit.jupiter.api.io.TempDir

class ModuleReplayCodecTest {
    private fun archive(symbol: LogicSymbol): ByteArray {
        val file = ReplayFileScope("api", listOf(listOf(symbol)), emptySet(), emptySet())
        val pkg = PublishedLogicPackage("api", listOf(file), emptyList())
        val surface = PublishedModuleInterface(emptyList(), emptyList(), emptyMap(), emptyList(), emptyMap())
        val module = PublishedLogicModule("api", listOf("lym.core"), mapOf("api" to pkg), emptyList(), surface,
            interfaceImports = setOf("lym.core"))
        return LogicLibraryCodec.encode(LogicLibraryContents(mapOf("lym.core" to ArtifactIdentity.content(byteArrayOf())),
            mapOf("api" to module)))
    }

    private fun roundTrip(symbol: LogicSymbol) = DataInputStream(archive(symbol).inputStream()).use {
        LogicLibraryCodec.readContents(it).modules.getValue("api").files.single().declarations.single().single()
    }

    @Test fun groupedParameterMetadataDistinguishesArityFromGenericBinders() {
        fun read(groups: List<Int>, result: List<Int> = emptyList(), proofs: List<String?> = emptyList()): LogicSymbol {
            val widths = groups.ifEmpty { listOf(1) } + result
            val shape = widths.foldRight<Int, SourceShape.Function?>(null) { size, remaining ->
                SourceShape.Function(java.util.Collections.nCopies(size, null), remaining, isProgram = 0 in groups)
            }
            val count = if (groups.isEmpty()) 1 else groups.size.coerceAtLeast(2)
            return roundTrip(LogicSymbol("keep", LName("api.keep"), Visibility.PUBLIC, implicitParameters = 1,
                parameterNames = listOf("A", "x"), sourceShape = DeclarationShape.Function(checkNotNull(shape), count),
                finalRequirementNames = proofs))
        }
        for (groups in listOf(emptyList(), listOf(1, 0), listOf(1, 2), listOf(1, 1, 1))) {
            val symbol = read(groups)
            assertEquals(groups, symbol.parameterGroupSizes)
            assertEquals(listOf("A", "x"), symbol.parameterNames)
        }
        for (groups in listOf(emptyList(), listOf(1, 2))) {
            for (result in listOf(listOf(1, 1), listOf(2))) {
                val symbol = read(groups, result)
                assertEquals(groups, symbol.parameterGroupSizes)
                assertEquals(result, symbol.resultParameterGroups)
                if (groups.isEmpty()) continue
                val guarded = read(groups, result, listOf("same"))
                assertEquals(listOf<String?>("same"), guarded.finalRequirementNames)
                assertEquals(result, guarded.resultParameterGroups)
            }
        }
        for (invalid in listOf(listOf(0), listOf(1, Int.MAX_VALUE))) {
            val failure = assertFailsWith<IOException> { read(emptyList(), invalid) }
            assertContains(failure.message.orEmpty(), "invalid function groups")
        }
        for (groups in listOf(listOf(1), listOf(2, 1))) {
            val failure = assertFailsWith<IOException> { read(groups) }
            assertContains(failure.message.orEmpty(), "invalid parameter groups")
        }
    }

    @Test fun interfacesPreserveGenericShapesInBothArgumentsAndResults() {
        val type = SourceShape.Parameter(0)
        val pair = SourceShape.Function(listOf(type, type), type)
        val curry = SourceShape.Function(listOf(type), SourceShape.Function(listOf(type), type))
        val signature = SourceShape.Function(listOf(pair), SourceShape.Applied(listOf(null, type)))
        val symbol = LogicSymbol("apply", LName("api.apply"), Visibility.PUBLIC, implicitParameters = 1,
            parameterNames = listOf("A", "f"), sourceShape = DeclarationShape.Function(signature))
        assertEquals(symbol, roundTrip(symbol))
        val other = symbol.copy(sourceShape = DeclarationShape.Function(signature.copy(parameters = listOf(curry))))
        assertTrue(!archive(symbol).contentEquals(archive(other)))
        val alias = symbol.copy(sourceShape = DeclarationShape.Alias(pair))
        assertEquals(alias, roundTrip(alias))
        fun contracted(vararg labels: String?) = alias.copy(sourceShape = DeclarationShape.Alias(
            pair.copy(totalContract = SourceShape.TotalContract(labels.toList(), hasPostcondition = true))))
        val guarded = contracted(null, "valid")
        assertEquals(guarded, roundTrip(guarded))
        assertTrue(!archive(guarded).contentEquals(archive(contracted(null, "ready"))))
        assertFailsWith<IOException> { roundTrip(contracted("same", "same")) }
        assertFailsWith<IOException> { roundTrip(alias.copy(sourceShape = DeclarationShape.Alias(SourceShape.Parameter(1)))) }
        assertFailsWith<IOException> { roundTrip(alias.copy(sourceShape = DeclarationShape.Alias(SourceShape.Applied(listOf(null))))) }
        assertFailsWith<IOException> {
            roundTrip(symbol.copy(sourceShape = DeclarationShape.Function(signature.copy(
                parameters = java.util.Collections.nCopies(Int.MAX_VALUE, null)))))
        }
    }

    @Test fun bundledReplaySharesIdenticalTermsWhilePreservingBinderNamesAndDeclarationSlots() {
        val steps = listOf("x", "x", "y").mapIndexed { index, binder ->
            val nat = LymTerm.Const(CorePrelude.NAT)
            val declaration = UncheckedDeclaration(LName("fixture.id$index"), LymTerm.Pi(binder, nat, nat),
                LymTerm.Lam(binder, nat, LymTerm.BVar(0, binder)))
            ModuleReplayStep(0, index, DeclarationCandidate.Definition(declaration, exported = true))
        }
        val revision = LogicSourceRevision("fixture/File.lymx", ArtifactIdentity.content(byteArrayOf(1)).hex)
        val file = ReplayFileScope(revision.path, steps.mapIndexed { index, step ->
            listOf(LogicSymbol("id$index", step.candidate.replayName, Visibility.PUBLIC))
        }, linkedSetOf(CorePrelude.NAT, CorePrelude.BOOL), emptySet())
        val other = file.copy(origin = "fixture/Other.lymx", declarations = emptyList(), importedNames = setOf(CorePrelude.NAT))
        val pkg = PublishedLogicPackage("fixture", listOf(file, other), emptyList())
        val claim = PublishedLogicModule("<prelude>", emptyList(), mapOf(pkg.name to pkg), steps)
        val second = revision.copy(path = other.origin)
        val image = BundledPreludeReplay(listOf(revision, second), claim, listOf("rule"))
        val bytes = ByteArrayOutputStream()
        DataOutputStream(bytes).use(image::write)
        val payload = bytes.toByteArray()
        fun read(source: LogicSourceRevision) = DataInputStream(payload.inputStream()).use {
            BundledPreludeReplay.read(it, payload.size.toLong(), listOf(source, second), PreludeOrigin.SOURCE)
        }
        val decoded = read(revision)
        assertEquals(image.kernelRules, decoded.kernelRules)
        assertEquals(claim.packages, decoded.module.packages)
        val files = decoded.module.files
        assertSame(files.first().importedNames.first().value, files.last().importedNames.single().value)
        assertFailsWith<IOException> { read(revision.copy(digest = ArtifactIdentity.content(byteArrayOf(2)).hex)) }
        payload[payload.lastIndex] = (payload.last().toInt() xor 1).toByte()
        assertFailsWith<IOException> { read(revision) }
        val restored = decoded.module.steps
        assertEquals(steps, restored)
        assertContentEquals(ModuleReplayCodec.encode(steps), ModuleReplayCodec.encode(restored))
        assertContentEquals(ModuleReplayCodec.encodeBundled(steps), ModuleReplayCodec.encodeBundled(restored))
        val values = restored.map { assertIs<LymTerm.Lam>(assertIs<DeclarationCandidate.Definition>(it.candidate).declaration.value) }
        assertSame(values.first(), values[1])
        assertEquals(listOf("x", "x", "y"), values.map { it.nameHint })
        assertEquals(listOf("x", "x", "y"), values.map { assertIs<LymTerm.BVar>(it.body).nameHint })
    }

    @Test fun publicationSkipsTheoremBodiesButAuditRequiresEveryProofInOrder() {
        val nat = LymTerm.Const(CorePrelude.NAT)
        val definition = UncheckedDeclaration(LName("fixture.id"), LymTerm.Pi(nat, nat), LymTerm.Lam(nat, bound(0)))
        val theorem = UncheckedDeclaration(LName("fixture.same"), LymTerm.Pi(nat, nat), LymTerm.Lam("x", nat, bound(0)))
        val certificate = theorem.copy(name = LName("fixture.post"), value = LymTerm.Lam("result", nat, bound(0)))
        val program = DeclarationCandidate.Program(definition,
            SirFunction(definition.name, emptyList(), listOf(nat), nat, SirValue.Local(0), 0),
            certificate, spanOf("", 0, 0, "fixture"), true, false, null, null)
        val steps = listOf(ModuleReplayStep(0, 0, DeclarationCandidate.Theorem(theorem, true)), ModuleReplayStep(0, 1, program))
        val bytes = ModuleReplayCodec.encodeBundled(steps)
        fun read(bytes: ByteArray, origin: PreludeOrigin) = DataInputStream(bytes.inputStream()).use {
            ModuleReplayCodec.decodeBundled(it, bytes, origin)
        }
        val published = read(bytes, PreludeOrigin.PUBLICATION)
        assertEquals(theorem.copy(value = null), assertIs<DeclarationCandidate.Theorem>(published[0].candidate).declaration)
        val imported = assertIs<DeclarationCandidate.Program>(published[1].candidate)
        assertEquals(definition, imported.definition)
        assertEquals(certificate.copy(value = null), imported.certificate)
        val checked = read(bytes, PreludeOrigin.SOURCE)
        assertEquals(theorem, assertIs<DeclarationCandidate.Theorem>(checked[0].candidate).declaration)
        assertEquals(certificate, assertIs<DeclarationCandidate.Program>(checked[1].candidate).certificate)

        val start = Int.SIZE_BYTES + ByteBuffer.wrap(bytes).int
        // Neither graph can borrow bytes from the next section.
        for (offset in listOf(0, start + Int.SIZE_BYTES)) {
            val truncated = bytes.copyOf()
            ByteBuffer.wrap(truncated).putInt(offset, bytes.size - offset)
            for (origin in PreludeOrigin.entries) assertFailsWith<IOException> { read(truncated, origin) }
        }

        // Replace just the evidence section with a well-formed graph of the wrong arity.
        for (size in listOf(1, 3)) {
            val graph = lymc.artifact.CoreTermCodec().encode(List(size) { nat })
            val altered = ByteBuffer.allocate(Int.SIZE_BYTES + graph.size + bytes.size - start)
                .putInt(graph.size).put(graph).put(bytes, start, bytes.size - start).array()
            assertFailsWith<IOException> { read(altered, PreludeOrigin.SOURCE) }
        }
    }

    private fun effectModule(name: String, admissions: List<PublishedVirtualAccessAdmission> = emptyList()): PublishedLogicModule {
        val contract = CallableContract.effect(LymTerm.Const(CorePrelude.NAT), CallableSignature(CallPhase.EFFECTFUL, 0, 0, emptyList()),
            CallableGuarantees(false, true, false), access = null, postconditions = emptyList())
        val effect = PublishedEffectSignature(LName("$name.run"), contract, null, emptySet(), virtualAccessAdmissions = admissions)
        val surface = PublishedModuleInterface(emptyList(), listOf(effect), emptyMap(), emptyList(), emptyMap())
        return PublishedLogicModule(name, listOf("lym.core"), mapOf(name to PublishedLogicPackage(name, emptyList(), emptyList())),
            emptyList(), surface, interfaceImports = setOf("lym.core"))
    }

    private fun effectArchive(vararg modules: PublishedLogicModule): ByteArray = LogicLibraryCodec.encode(
        LogicLibraryContents(mapOf("lym.core" to ArtifactIdentity.content(byteArrayOf())), modules.associateBy { it.name }))

    @Test fun ordinaryInterfacesKeepTheirIdentityInAnArchiveWithVirtualAccess() {
        val need = PublishedVirtualAccessAdmission(0, LName("caller.Gate.submit"))
        val plain = effectModule("ordinary")
        val caller = effectModule("caller", listOf(need))
        fun read(bytes: ByteArray) = DataInputStream(bytes.inputStream()).use { LogicLibraryCodec.readContents(it) }
        val individual = effectArchive(plain)
        assertEquals(0x4C594D35, ByteBuffer.wrap(individual).int)
        // 0x4C594D33 identifies a local snapshot and has its own CLI rejection test.
        for (version in (0x4C594D2B..0x4C594D32) + 0x4C594D34) {
            val oldFormat = individual.copyOf()
            ByteBuffer.wrap(oldFormat).putInt(version)
            val failure = assertFailsWith<IOException>(version.toString(16)) { read(oldFormat) }
            assertContains(failure.message.orEmpty(), "unsupported logic library format; republish with this toolchain")
        }
        val combined = effectArchive(plain, caller)
        assertEquals(0x4C594D35, ByteBuffer.wrap(combined).int)
        val restored = read(combined).modules
        assertEquals(listOf(need), restored.getValue(caller.name).surface!!.effects.single().virtualAccessAdmissions)
        assertEquals(LogicLibraryCodec.interfaceIdentity(read(individual).modules.getValue(plain.name)),
            LogicLibraryCodec.interfaceIdentity(restored.getValue(plain.name)))
    }

    @Test fun jvmNamesChangeOnlyTheFileDigestAndRequireAnOwnedExport(@TempDir root: Path) {
        val plain = effectModule("ordinary")
        val individual = effectArchive(plain)
        val names = mapOf("ordinary.run" to ("run" to "runDirect"))
        val named = LogicLibraryCodec.withJvmNames(individual, plain.name, names)
        val file = root.resolve("ordinary.lymlib")
        fun read(bytes: ByteArray) = PublishedLogicLibrary.read(
            LogicLibraryInput(Files.write(file, bytes), ArtifactIdentity.content(bytes).hex))
        val library = read(named)
        assertEquals(ArtifactIdentity.content(individual), library.publication)
        assertEquals(ArtifactIdentity.content(named), library.fileIdentity)
        assertNotEquals(library.publication, library.fileIdentity)
        assertEquals(names, library.jvmNames(plain.name))
        assertFailsWith<LogicInputError> { PublishedLogicLibrary.forProofAudit(file, library.publication, named) }

        // Pin each malformed file so rejection must come from the name table itself.
        assertFailsWith<LogicInputError> { read(LogicLibraryCodec.withJvmNames(individual, "other", names)) }
        assertFailsWith<LogicInputError> {
            read(LogicLibraryCodec.withJvmNames(individual, plain.name, mapOf("ordinary.missing" to ("run" to null))))
        }
        assertFailsWith<LogicInputError> { read(named.copyOf(named.size - 1)) }
    }

    @Test fun preservesEffectUniverseBindersAndCallInstances() {
        val name = LName("fixture.forward")
        val sort = universeParam(0)
        val invocation = SirEffectTerminator.Invoke(LName("fixture.target"), listOf(SirValue.Local(3)), SirNormalEdge(1),
            typeArguments = listOf(bound(0)), universeArguments = listOf(sort))
        val sir = SirEffectFunction(name, listOf(bound(0)), bound(1),
            listOf(SirEffectBlock(null, invocation), SirEffectBlock(bound(1), SirEffectTerminator.Return(SirValue.Local(4)))),
            typeParameters = listOf(CoreBinding("A", LymTerm.Sort(sort))), universeParameters = listOf(0),
            parameterSorts = listOf(sort))
        val definition = UncheckedDeclaration(name, LymTerm.Sort(sort), universeParameters = listOf(0))
        val candidate = DeclarationCandidate.EffectProgram(sir, definition, true, noThrow = true)
        val normal = EffectNormalProof(LymTerm.Sort(sort), usesUnprunedHandlers = true)
        val step = ModuleReplayStep(0, 0, candidate, EffectProofs(normal, null, emptyList()))
        val restored = DataInputStream(ModuleReplayCodec.encode(listOf(step)).inputStream()).use(ModuleReplayCodec::decode)
        val effect = assertIs<DeclarationCandidate.EffectProgram>(restored.single().candidate)
        assertEquals(normal, restored.single().effectProofs?.normalExits)
        assertEquals(sir.universeParameters, effect.sir.universeParameters)
        assertEquals(sir.arguments.parameterSorts, effect.sir.arguments.parameterSorts)
        assertEquals(invocation.instance, assertIs<SirEffectTerminator.Invoke>(effect.sir.blocks.first().end).instance)
    }

    @Test fun preservesOrderedEntryObservationsInReplayAndThePublicContract() {
        val name = LName("fixture.observe")
        val cell = LName("fixture.Cell")
        val sort = universeParam(0)
        val nat = LymTerm.Const(CorePrelude.NAT)
        val receiver = LymTerm.App(LymTerm.Const(cell, listOf(sort)), bound(1))
        val observations = listOf(
            EffectEntryObservation(1, SirHeapProjection.Field(NominalFieldName(cell, "stamp")), nat, level(1)),
            EffectEntryObservation(1, SirHeapProjection.Field(NominalFieldName(cell, "payload")), bound(3), sort),
        )
        val runtime = RuntimeRequirement("fixture.decide", listOf(
            RuntimeDecisionArgument.Observation(0),
            RuntimeDecisionArgument.Parameter(1),
            RuntimeDecisionArgument.Observation(1, listOf(LName("fixture.Box.value"), LName("fixture.Value.size"))),
        ), RuntimeRequirementFailure("fixture.Bounds", emptyList()))
        val premise = CorePrelude.eqType(nat, bound(1), bound(3), level(1))
        val guard = RuntimeGuardSite(RuntimeGuardCallee.Effect(EffectCallInstance(
            LName("fixture.target"), listOf(bound(0)), listOf(sort), packsValueIndices = true)), requirementIndex = 2)
        val observed = SirEffectTerminator.ReadField(NominalFieldName(cell, "payload"), SirValue.Local(4), SirNormalEdge(1),
            RuntimeGuardObservation(guard, position = 1))
        val ordinary = observed.copy(field = NominalFieldName(cell, "stamp"), next = SirNormalEdge(2), observation = null)
        val sir = SirEffectFunction(name, listOf(nat, receiver), nat,
            listOf(SirEffectBlock(null, observed), SirEffectBlock(nat, ordinary),
                SirEffectBlock(nat, SirEffectTerminator.Return(SirValue.Local(3)))),
            requirements = listOf(EffectRequirement("matches", premise, runtime)),
            typeParameters = listOf(CoreBinding("A", LymTerm.Sort(sort))), universeParameters = listOf(0),
            parameterSorts = listOf(level(1), sort), entryObservations = observations)
        val type = listOf(LymTerm.Sort(sort), nat, receiver, nat, bound(3), premise).foldRight(nat as LymTerm, LymTerm::Pi)
        val definition = UncheckedDeclaration(name, type, universeParameters = listOf(0))
        val candidate = DeclarationCandidate.EffectProgram(sir, definition, exported = true, noThrow = true)
        val replay = ModuleReplayCodec.encode(listOf(ModuleReplayStep(0, 0, candidate, EffectProofs(null, null, emptyList()))))
        val step = DataInputStream(replay.inputStream()).use(ModuleReplayCodec::decode).single()
        val restored = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        assertEquals(observations, restored.sir.arguments.entryObservations)
        assertEquals(runtime, restored.sir.arguments.requirements.single().runtime)
        assertEquals(listOf(observed, ordinary), restored.sir.blocks.take(2).map { it.end })

        val paths = observations.map { EffectEntryPath(it.parameter, it.projection) }
        val contract = CallableContract.effect(type, sir.arguments.callSignature, CallableGuarantees(false, true, false),
            access = null, postconditions = emptyList(), entryObservations = paths)
        val effect = PublishedEffectSignature(name, contract, null, emptySet(), universeParameters = listOf(0))
        val surface = PublishedModuleInterface(emptyList(), listOf(effect), emptyMap(), emptyList(), emptyMap())
        val published = LibraryInterfaceCodec.encode(surface)
        val decoded = DataInputStream(published.inputStream()).use(LibraryInterfaceCodec::decode).effects.single()
        assertEquals(type, decoded.type)
        assertEquals(paths, decoded.contract.entryObservations)
        assertEquals(runtime, decoded.contract.signature.requirements.single().runtime)
    }

    @Test fun findsOnlyTheObservationSlotsUsedByTheSelectedRequirement() {
        val nat = LymTerm.Const(CorePrelude.NAT)
        val observations = (0 until 4).map { position ->
            EffectEntryObservation(0, SirHeapProjection.Field(NominalFieldName(LName("fixture.Cell"), "field$position")), nat, level(1))
        }
        val first = EffectRequirement("first", CorePrelude.eqType(nat, bound(4), bound(4), level(1)))
        val runtime = RuntimeRequirement("fixture.decide", listOf(RuntimeDecisionArgument.Observation(2)),
            RuntimeRequirementFailure("fixture.Bounds", emptyList()),
            decisionStaticArguments = listOf(LymTerm.Lam(nat, bound(4)), bound(0)))
        val premise = CorePrelude.eqType(nat, bound(4), bound(5), level(1))
        val requirements = listOf(first, EffectRequirement("selected", premise, runtime))
        for (prefix in listOf(emptyList(), listOf(CoreBinding("A", LymTerm.Sort(universeParam(0)))))) {
            val telescope = EffectArgumentTelescope(listOf(nat), requirements, typeParameters = prefix, entryObservations = observations)
            assertTrue(telescope.observationPositionsForRequirement(0).isEmpty())
            assertEquals(setOf(0, 1, 2), telescope.observationPositionsForRequirement(1))
        }
    }

    @Test fun onlyLocalReplayRetainsSourcePathsOfProgramSpansAndIndexUses() {
        val name = LName("fixture.select")
        val nat = LymTerm.Const(CorePrelude.NAT)
        val location = "sources/fixture/Select.lym"
        val span = spanOf("index", 1, 4, location)
        val point = SirSourcePoint(location, 1, 2)
        val sir = SirFunction(name, emptyList(), listOf(nat), nat, SirValue.IndexUse(0, "index", point), 0)
        val declaration = UncheckedDeclaration(name, LymTerm.Pi(nat, nat), LymTerm.Lam(nat, bound(0)))
        val candidate = DeclarationCandidate.Program(declaration, sir, null, span, false, false, null, null)
        val steps = listOf(ModuleReplayStep(0, 0, candidate))
        fun restored(bytes: ByteArray) = assertIs<DeclarationCandidate.Program>(
            DataInputStream(bytes.inputStream()).use(ModuleReplayCodec::decode).single().candidate)
        val local = restored(ModuleReplayCodec.encodeLocal(steps))
        assertEquals(span, local.postconditionSpan)
        assertEquals(point, assertIs<SirValue.IndexUse>(local.sir.returned).point)
        val worker = restored(ModuleReplayCodec.encodeWorker(steps))
        assertNull(worker.postconditionSpan.sourcePath)
        assertEquals(span.start.offset, worker.postconditionSpan.start.offset)
        assertEquals(point.copy(path = null), assertIs<SirValue.IndexUse>(worker.sir.returned).point)
    }

    @Test fun preservesPureGhostSlotsInReplayAndThePublicSignature() {
        val name = LName("fixture.select")
        val nat = LymTerm.Const(CorePrelude.NAT)
        val sir = SirFunction(name, emptyList(), listOf(nat, nat, nat), nat, SirValue.Local(2), 0,
            contextParameters = listOf(0), ghostParameters = listOf(1))
        val declaration = UncheckedDeclaration(name, LymTerm.Pi(nat, LymTerm.Pi(nat, LymTerm.Pi(nat, nat))),
            LymTerm.Lam(nat, LymTerm.Lam(nat, LymTerm.Lam(nat, bound(0)))))
        val candidate = DeclarationCandidate.Program(declaration, sir, null, spanOf("", 0, 0, "fixture"),
            exported = true, exportEquation = false, intrinsic = null, decision = null)
        val replay = ModuleReplayCodec.encode(listOf(ModuleReplayStep(0, 0, candidate)))
        val restored = DataInputStream(replay.inputStream()).use(ModuleReplayCodec::decode).single()
        val restoredSir = assertIs<DeclarationCandidate.Program>(restored.candidate).sir
        assertEquals(listOf(0), restoredSir.contextParameters)
        assertEquals(listOf(1), restoredSir.ghostParameters)

        val surface = PublishedModuleInterface(emptyList(), emptyList(), mapOf(name to sir.callSignature), emptyList(), emptyMap())
        val published = LibraryInterfaceCodec.encode(surface)
        val signature = DataInputStream(published.inputStream()).use(LibraryInterfaceCodec::decode).signatures.getValue(name)
        assertEquals(listOf(0), signature.contextParameters)
        assertEquals(listOf(1), signature.ghostParameters)
    }

    @Test fun preservesRuntimePreconditionOperandsInReplayAndThePublicSignature() {
        val name = LName("fixture.select")
        val nat = LymTerm.Const(CorePrelude.NAT)
        val direct = RuntimeDecisionArgument.Parameter(1)
        val projected = RuntimeDecisionArgument.Parameter(0, listOf(LName("fixture.Buffer.window"), LName("fixture.Window.size")))
        val literal = RuntimeDecisionArgument.Literal(CorePrelude.natLiteral(BigInteger.valueOf(4)))
        val failure = RuntimeRequirementFailure("fixture.Bounds", listOf(
            RuntimeRequirementArgument.Literal(CorePrelude.natLiteral(BigInteger.valueOf(17))),
            RuntimeRequirementArgument.Parameter(1),
            RuntimeRequirementArgument.Literal(CorePrelude.textLiteral("out of bounds")),
            RuntimeRequirementArgument.SourceText(" \uD800"),
        ))

        for (arguments in listOf(listOf(direct), listOf(direct, projected), listOf(projected, literal, direct))) {
            val projections = arguments.any { it == projected }
            val requirement = RuntimeRequirement("fixture.decide", arguments, failure,
                decisionUniverses = if (projections) listOf(level(0)) else emptyList(),
                decisionStaticArguments = if (projections) listOf(nat) else emptyList())
            val signature = CallableSignature(CallPhase.PROGRAM, 0, 2, listOf(CallRequirement("valid", false, requirement)))
            val candidate = DeclarationCandidate.Definition(UncheckedDeclaration(name, nat, null), true, callSignature = signature)
            val bytes = ModuleReplayCodec.encode(listOf(ModuleReplayStep(0, 0, candidate)))
            assertEquals(ModuleReplayCodec.formatVersion, DataInputStream(bytes.inputStream()).use { it.readInt() })
            val restored = DataInputStream(bytes.inputStream()).use(ModuleReplayCodec::decode).single()
            assertEquals(requirement, assertIs<DeclarationCandidate.Definition>(restored.candidate)
                .callSignature?.requirements?.single()?.runtime)

            val surface = PublishedModuleInterface(emptyList(), emptyList(), mapOf(name to signature), emptyList(), emptyMap())
            val published = LibraryInterfaceCodec.encode(surface)
            val decoded = DataInputStream(published.inputStream()).use(LibraryInterfaceCodec::decode)
            assertEquals(requirement, decoded.signatures.getValue(name).requirements.single().runtime)

            val obsolete = bytes.copyOf()
            ByteBuffer.wrap(obsolete).putInt(ModuleReplayCodec.formatVersion - 1)
            assertContains(assertFailsWith<IOException> {
                DataInputStream(obsolete.inputStream()).use(ModuleReplayCodec::decode)
            }.message.orEmpty(), "unknown module replay format")
        }
    }

    @Test fun preservesOnlyContiguousEffectGroupMembersFromOneFile() {
        fun member(spelling: String, slot: Int, count: Int = 0): ModuleReplayStep {
            val name = LName("fixture.$spelling")
            val nat = LymTerm.Const(CorePrelude.NAT)
            val sir = SirEffectFunction(name, listOf(nat), nat,
                listOf(SirEffectBlock(null, SirEffectTerminator.Return(SirValue.Local(2)))), contextParameters = listOf(0))
            val candidate = DeclarationCandidate.EffectProgram(sir, UncheckedDeclaration(name, nat, null), true)
            return ModuleReplayStep(0, slot, candidate, EffectProofs(null, null, emptyList()), recursiveMemberCount = count)
        }

        fun roundTrip(steps: List<ModuleReplayStep>) =
            DataInputStream(ModuleReplayCodec.encode(steps).inputStream()).use(ModuleReplayCodec::decode)

        val first = member("first", 2, count = 2)
        val second = member("second", 3)
        val singleton = member("third", 4, count = 1)
        val decoded = roundTrip(listOf(first, second, singleton))
        assertEquals(listOf(2, 0, 1), decoded.map { it.recursiveMemberCount })
        assertEquals(listOf(first, second, singleton).map { it.candidate.replayName }, decoded.map { it.candidate.replayName })
        assertEquals(List(3) { listOf(0) }, decoded.map { step ->
            assertIs<DeclarationCandidate.EffectProgram>(step.candidate).sir.arguments.callSignature.contextParameters
        })
        assertContains(assertFailsWith<IOException> { roundTrip(listOf(first)) }.message.orEmpty(),
            "incomplete recursive effect group")
        for (invalid in listOf(second.copy(file = 1), second.copy(declaration = 4), second.copy(recursiveMemberCount = 1))) {
            assertContains(assertFailsWith<IOException> { roundTrip(listOf(first, invalid)) }.message.orEmpty(),
                "invalid recursive effect group member")
        }
    }

    @Test fun preservesPartialLoopWorkersAndTheirOperands() {
        val name = LName("fixture.repeat")
        val nat = LymTerm.Const(CorePrelude.NAT)
        val bool = CorePrelude.boolType()
        val captures = listOf(SirValue.Local(2), SirValue.Local(3))
        val types = listOf(bool, nat)
        val action = EffectIterationResult(nat, EffectRegionResult(nat)).type
        val back = listOf(SirValue.Local(5))
        val control = SirLoopControl.Partial(0)
        val signature = SirPartialLoopSignature(captures, types, action)
        val loop = SirEffectTerminator.Loop(
            listOf(nat), listOf(SirValue.Local(4)), control,
            SirEffectRegion(listOf(SirEffectBlock(null, SirEffectTerminator.LoopBack(back, null)))),
            SirNormalEdge(1),
        )
        val sir = SirEffectFunction(name, types + nat, nat,
            listOf(SirEffectBlock(null, loop), SirEffectBlock(nat, SirEffectTerminator.Return(SirValue.Local(5)))),
            pure = true, partialLoopSignatures = mapOf(control.ordinal to signature))
        val worker = PartialLoopWorkerCandidate(0, LymTerm.Lam(bool, LymTerm.Lam(nat, LymTerm.Lam(nat, bound(0)))))
        val candidate = DeclarationCandidate.EffectProgram(sir, UncheckedDeclaration(name, nat, null), true,
            loopWorkers = listOf(worker))
        val step = ModuleReplayStep(0, 0, candidate, EffectProofs(null, null, emptyList()))
        fun roundTrip(step: ModuleReplayStep) = DataInputStream(ModuleReplayCodec.encode(listOf(step)).inputStream()).use {
            ModuleReplayCodec.decode(it).single()
        }

        val decoded = assertIs<DeclarationCandidate.EffectProgram>(roundTrip(step).candidate)
        assertTrue(decoded.sir.pure)
        assertEquals(listOf(worker), decoded.loopWorkers)
        val decodedLoop = assertIs<SirEffectTerminator.Loop>(decoded.sir.blocks.first().end)
        assertEquals(loop.initial, decodedLoop.initial)
        assertEquals(loop.normal.target, decodedLoop.normal.target)
        val partial = assertIs<SirLoopControl.Partial>(decodedLoop.control)
        assertEquals(control.ordinal, partial.ordinal)
        assertEquals(setOf(partial.ordinal), decoded.sir.partialLoopSignatures.keys)
        val decodedSignature = decoded.sir.partialLoopSignatures.getValue(partial.ordinal)
        assertEquals(captures, decodedSignature.captures)
        assertEquals(types, decodedSignature.captureTypes)
        assertEquals(action, decodedSignature.actionType)
        val decodedBack = assertIs<SirEffectTerminator.LoopBack>(decodedLoop.iteration.blocks.single().end)
        assertEquals(back, decodedBack.values)
        assertNull(decodedBack.proof)

        val proposition = CorePrelude.eqType(nat, bound(0), bound(0))
        val refinement = SirLoopRefinement(proposition, SirValue.Proof(CorePrelude.eqRefl(nat, bound(0))),
            listOf(SirLoopCapture(SirValue.Local(4), nat)))
        val refinedControl = control.copy(refinement = refinement)
        val refinedLoop = SirEffectTerminator.Loop(loop.carriedTypes, loop.initial, refinedControl, loop.iteration, loop.normal)
        val refinedSir = SirEffectFunction(name, types + nat, nat,
            listOf(SirEffectBlock(null, refinedLoop), sir.blocks.last()), partialLoopSignatures = sir.partialLoopSignatures)
        val refined = assertIs<DeclarationCandidate.EffectProgram>(roundTrip(step.copy(candidate = candidate.copy(sir = refinedSir))).candidate)
        assertEquals(refinedControl, assertIs<SirEffectTerminator.Loop>(refined.sir.blocks.first().end).control)

        val preserved = listOf(SirPreservedLocal(0, SirValue.Local(5)))
        val cleanup = SirEffectTerminator.Cleanup(
            SirEffectRegion(listOf(SirEffectBlock(null, SirEffectTerminator.PendingLoopBack(back)))),
            SirEffectRegion(listOf(SirEffectBlock(null, SirEffectTerminator.Return(back.single(), back)))),
            null, nat, null, SirLocalStateLayout(listOf(nat)),
            SirCleanupTransfers(loopBack = SirStateProjection(listOf(0)), preserved = preserved),
        )
        val cleanupLoop = SirEffectTerminator.Loop(loop.carriedTypes, loop.initial, control,
            SirEffectRegion(listOf(SirEffectBlock(null, cleanup))), loop.normal)
        val cleanupSir = SirEffectFunction(name, types + nat, nat,
            listOf(SirEffectBlock(null, cleanupLoop), sir.blocks.last()), partialLoopSignatures = sir.partialLoopSignatures)
        val restoredCleanup = assertIs<DeclarationCandidate.EffectProgram>(roundTrip(step.copy(candidate = candidate.copy(sir = cleanupSir))).candidate)
        val restoredLoop = assertIs<SirEffectTerminator.Loop>(restoredCleanup.sir.blocks.first().end)
        val restoredTransfers = assertIs<SirEffectTerminator.Cleanup>(restoredLoop.iteration.blocks.single().end).transfers
        assertEquals(preserved, restoredTransfers.preserved)
        assertEquals(listOf(0), restoredTransfers.loopBack?.outerState)

        val duplicate = step.copy(candidate = candidate.copy(loopWorkers = listOf(worker, worker)))
        assertContains(assertFailsWith<IOException> { roundTrip(duplicate) }.message.orEmpty(),
            "duplicate partial loop worker ordinal")
    }
}
