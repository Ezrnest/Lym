package lymc.toolchain

import java.math.BigInteger
import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.universeParam
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.installation.RuntimeConstant
import lymc.installation.RuntimeNominalType
import lymc.installation.RuntimeDataType
import lymc.installation.RuntimeParentArgument
import lymc.installation.RuntimeTypeParameter
import lymc.signature.preludeName
import lymc.sir.EffectCore
import lymc.sir.NominalClassRecipe
import lymc.sir.NominalParent
import lymc.signature.CallPhase
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import org.junit.jupiter.api.io.TempDir

class NominalEffectProgramTest {
    @TempDir lateinit var root: Path

    @Test fun productFieldsKeepTheirIndividualNominalTypes() {
        val source = source("producer/api/Nodes.lym", """
            package api
            import lym.core.*
            public class Left(var value: Nat)
            public class Right(var value: Nat)
            public fun make(): Pair<Left,Right> #nothrow = (Left(3),Right(7))
        """.trimIndent())
        CompilationSession().use { session ->
            val module = session.check(listOf(source), listOf(root.resolve("producer"))).selectExport("api.make")
            val entry = assertNotNull(module.owner.effectExecutionEntryOf(module.name))
            val result = assertIs<RuntimeDataType>(entry.runtimeReturnType())
            val fields = assertNotNull(result.record).fields.map { assertIs<RuntimeNominalType>(it.type).declaration.name }
            assertEquals(listOf(LName("api.Left"), LName("api.Right")), fields)
        }
    }

    @Test fun ordinaryFieldWriteAndReadUseTheSameCheckedStorage() {
        val source = provider()
        val replace = source.functionName("api.replace")
        CompilationSession().use { session ->
            val module = session.check(listOf(source), listOf(root.resolve("producer"))).modules.single()
            val entry = assertNotNull(module.effectExecutionEntryOf(replace))
            val program = entry.sir
            val cell = assertNotNull(module.nominalClassOf(LName("api.Cell")))
            assertNull(module.programOf(replace))
            assertNull(module.typeOf(cell.referenceConstructor.name))
            assertEquals(CallPhase.EFFECTFUL, assertNotNull(module.effectInterfaceOf(replace)).callSignature.phase)
            assertEquals(listOf(null, CorePrelude.unitType(), LymTerm.Const(CorePrelude.NAT)), program.blocks.map { it.replyType })
            val write = assertIs<SirEffectTerminator.WriteField>(program.blocks[0].end)
            val read = assertIs<SirEffectTerminator.ReadField>(program.blocks[1].end)
            assertEquals("value", write.field.spelling)
            assertEquals(write.field, read.field)
            assertEquals(write.receiver, read.receiver)
            assertEquals(0, assertNotNull(entry.fieldOf(write)).slot)
            assertEquals(0, assertNotNull(entry.fieldOf(read)).slot)
            assertEquals(SirValue.Local(5), assertIs<SirEffectTerminator.Return>(program.blocks[2].end).value)
        }
    }

    @Test fun aFalsePatternGuardPassesItsWrittenHeapToTheNextRow() {
        val text = """
            package api
            public class Cell(var value: Nat)
            private inductive class Trigger: Type { case ready: Trigger }

            public fun observe(cell: Cell, other: Cell): Nat #nothrow
                #ensures { cell.value == result } #ensures { cell.value == 37 } {
                cell.value = 0
                return when (Trigger.ready) {
                    case Trigger.ready if {
                        cell.value = 37
                        false
                    } => cell.value
                    case Trigger.ready => {
                        Cell(99)
                        cell.value
                    }
                }
            }
        """.trimIndent()
        val source = source("producer/api/Guard.lym", text)
        val roots = listOf(root.resolve("producer"))
        CompilationSession().use { session ->
            val entry = session.check(listOf(source), roots).selectExport("api.observe")
            val evidence = entry.owner.replayDependencies(entry.name)
            assertContains(evidence.certificates.keys, entry.name.child("\$normalExits"))
            assertContains(evidence.certificates.keys, entry.name.child("\$ensures\$0"))
            assertContains(evidence.certificates.keys, entry.name.child("\$heapPost\$1"))
            assertTrue(evidence.axioms.isEmpty())

            source.writeText(text.replace("Cell(99)\n            cell.value", "Cell(99)\n            0"))
            val rejected = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), roots) }
            assertContains(rejected.message.orEmpty(), "could not establish #ensures")

            source.writeText(text.replace("#ensures { cell.value == 37 }", "#ensures { other.value == 37 }"))
            val wrongReceiver = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), roots) }
            assertContains(wrongReceiver.message.orEmpty(), "could not establish #ensures")
        }
    }

    @Test fun checksPrivateArrayFieldOperationsAtTheDeclaredUniverse() {
        val source = source("producer/ranked/Holder.lym", """
            package ranked
            import lym.collections.array.Array
            universe u

            public class Holder<A: Type u, n: Size>(private var contents: Array<A,n>) {
                public fun replace(value: Array<A,n>): Array<A,n> #nothrow {
                    val previous = this.contents
                    this.contents = value
                    return previous
                }
            }
        """.trimIndent())
        val module = CompilationSession().use { session ->
            session.check(listOf(source), listOf(root.resolve("producer"))).modules.single()
        }
        val name = LName("ranked.Holder.replace")
        val worker = assertNotNull(module.effectProgramOf(name))
        val read = worker.blocks.mapNotNull { it.end as? SirEffectTerminator.ReadField }.single()
        val write = worker.blocks.mapNotNull { it.end as? SirEffectTerminator.WriteField }.single()
        assertEquals("contents", read.field.spelling)
        assertEquals(read.field, write.field)
        assertEquals(read.receiver, write.receiver)
        var result = assertNotNull(module.localDeclarationEvidence(name)).type
        while (result is LymTerm.Pi) result = result.codomain
        while (result is LymTerm.App) result = result.function
        assertEquals(LymTerm.Const(EffectCore.computation, listOf(universeParam(worker.universeParameters.single()))), result)
        assertTrue(assertNotNull(module.localDeclarationEvidence(name.child("\$normalExits"))).localProofAvailable)
    }

    @Test fun libraryReplayRechecksFieldIdentityAndPreservesEffectfulCallPhase() {
        val archive = root.resolve("provider.lymlib")
        val producer = provider()
        val replace = producer.functionName("api.replace")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(producer), listOf(root.resolve("producer")), archive) }
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val contents = PublishedLogicLibrary.read(input).contents
        val publication = contents.modules.getValue("api")
        val steps = publication.steps.map { step ->
            val item = step.candidate as? DeclarationCandidate.EffectProgram ?: return@map step
            val sir = item.sir
            val blocks = sir.blocks.toMutableList()
            val end = assertIs<SirEffectTerminator.WriteField>(blocks[0].end)
            blocks[0] = blocks[0].copy(end = end.copy(field = end.field.copy(spelling = "spare")))
            step.copy(candidate = item.copy(sir = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType, blocks)))
        }
        val altered = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to publication.copy(steps = steps))))
        val variant = root.resolve("wrong-field.lymlib")
        Files.write(variant, altered)
        Files.delete(producer)

        val clientRoot = root.resolve("consumer")
        val client = source("consumer/use/Main.lymx", "package use\npublic import api.replace")
        val wrong = LogicLibraryInput.localSnapshot(variant, ArtifactIdentity.content(altered).hex)
        val diagnostic = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(wrong)).use { it.check(listOf(client), listOf(clientRoot)) }
        }
        assertContains(diagnostic.message.orEmpty(), "changes the checked system, field type or key of 'spare'")

        CompilationSession(listOf(input)).use { session ->
            val exported = session.check(listOf(client), listOf(clientRoot)).selectExport("use.replace")
            assertNotNull(exported.owner.effectProgramOf(replace))
            client.writeText("""
                package use
                import api.Cell
                import api.replace
                public fun call(cell: Cell, v: Nat): Nat = replace(cell, v)
            """.trimIndent())
            val pure = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(clientRoot)) }
            assertContains(pure.message.orEmpty(), "effectful function 'replace' needs a checked computation call")
        }
    }

    @Test fun checkedAllocationBindsBothRequestsToItsStorageLayout() {
        val source = allocationProvider()
        CompilationSession().use { session ->
            val module = session.check(listOf(source), listOf(root.resolve("producer"))).modules.single()
            val name = source.functionName("api.allocateAndWrite")
            val entry = assertNotNull(module.effectExecutionEntryOf(name))
            val sir = entry.sir
            val allocation = assertIs<SirEffectTerminator.AllocateObject>(sir.blocks[1].end)
            assertEquals(listOf(SirValue.Natural(BigInteger.valueOf(9)), SirValue.Natural(BigInteger.valueOf(17))),
                allocation.arguments)
            val hidden = assertFailsWith<CoreKernelException> { module.computationOf(name) }
            assertContains(hidden.message.orEmpty(), "needs a checked source entry")
            val write = assertIs<SirEffectTerminator.WriteField>(sir.blocks[2].end)
            val read = assertIs<SirEffectTerminator.ReadField>(sir.blocks[3].end)
            assertEquals(write.receiver, read.receiver)
            assertSame(assertNotNull(entry.allocationOf(allocation)), assertNotNull(entry.fieldOf(write)).owner)
            assertEquals(0, assertNotNull(entry.fieldOf(write)).slot)
            assertEquals(1, assertNotNull(entry.fieldOf(read)).slot)
        }
    }

    @Test fun replayKeepsDistinctInstancesOfTheSameNominalAllocation() {
        val producerRoot = root.resolve("producer")
        val provider = source("producer/api/Box.lym", """
            package api
            import lym.collections.array.Index
            universe u
            public class Box<A: Type u, n: Size>(var value: A)

            public fun store(box: Box<Nat, 2>, value: Nat): Nat #nothrow
                #reads {box.value} #modifies {box.value} #ensures {box.value == result} {
                box.value = value
                return box.value
            }

            public fun callStore(box: Box<Nat, 2>, value: Nat): Nat #nothrow
                #reads {box.value} #modifies {box.value} {
                return store(box, value)
            }

            public fun <A: Type, n: Size> storeOpen(box: Box.{0}<A, n>, value: A): A #nothrow {
                box.value = value
                return box.value
            }

            public fun <n: Size, m: Size> storeIndexed(left: Box<Index<n>, 2>, right: Box<Index<m>, 2>,
                first: Index<n>, second: Index<m>): Index<n> #nothrow {
                left.value = first
                right.value = second
                return left.value
            }

            public fun allocateBoth(flag: Bool, update: Nat): Nat {
                val count: Box<Nat, 2> = Box<Nat, 2>(9)
                val toggle = Box.{0}<Bool, 3>(flag)
                toggle.value = flag
                count.value = update
                return count.value
            }
        """)
        val declared = provider.functionNames()
        val archive = root.resolve("instances.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(producerRoot), archive) }
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val contents = PublishedLogicLibrary.read(input).contents
        val publication = contents.modules.getValue("api")
        val entry = declared("api.allocateBoth")
        val steps = publication.steps.map { step ->
            val item = step.candidate as? DeclarationCandidate.EffectProgram ?: return@map step
            if (item.sir.name != entry) return@map step
            val blocks = item.sir.blocks.toMutableList()
            val first = assertIs<SirEffectTerminator.AllocateObject>(blocks[0].end)
            val second = assertIs<SirEffectTerminator.AllocateObject>(blocks[1].end)
            assertEquals(LName("api.Box"), first.owner)
            assertEquals(first.owner, second.owner)
            assertNotEquals(first.nominalType, second.nominalType)
            // Change the index while keeping the element type and constructor operands intact.
            val nominalType = assertIs<LymTerm.App>(first.nominalType).copy(argument = assertIs<LymTerm.App>(second.nominalType).argument)
            assertNotEquals(first.nominalType, nominalType)
            blocks[0] = blocks[0].copy(end = SirEffectTerminator.AllocateObject(nominalType, first.arguments, first.next))
            val changed = SirEffectFunction(entry, item.sir.parameterTypes, item.sir.returnType, blocks)
            step.copy(candidate = item.copy(sir = changed))
        }
        val altered = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to publication.copy(steps = steps))))
        val variant = root.resolve("wrong-instance.lymlib")
        Files.write(variant, altered)
        Files.delete(provider)

        val consumer = root.resolve("consumer")
        val client = source("consumer/use/Main.lymx", """
            package use
            public import api.allocateBoth
            public import api.callStore
            public import api.storeOpen
            public import api.storeIndexed
        """.trimIndent())
        val wrong = LogicLibraryInput.localSnapshot(variant, ArtifactIdentity.content(altered).hex)
        val rejected = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(wrong)).use { it.check(listOf(client), listOf(consumer)) }
        }
        assertContains(rejected.message.orEmpty(), "allocation changes the checked system or descriptor for 'api.Box'")

        CompilationSession(listOf(input)).use { session ->
            val reopened = session.check(listOf(client), listOf(consumer))
            val forwarding = reopened.selectExport("use.callStore")
            val proof = forwarding.owner.linkedEffectAccessOf(forwarding.name)
            assertTrue(proof.axioms.isEmpty())
            val post = forwarding.owner.replayDependencies(declared("api.store"))
            assertContains(post.certificates.keys, declared("api.store").child("\$ensures\$0"))
            assertTrue(post.axioms.isEmpty())
            val exported = reopened.selectExport("use.allocateBoth")
            val execution = assertNotNull(exported.owner.effectExecutionEntryOf(entry))
            val program = execution.sir
            assertEquals(listOf(CorePrelude.boolType(), LymTerm.Const(CorePrelude.NAT)), program.parameterTypes)
            val (count, toggle) = program.blocks.mapNotNull { it.end as? SirEffectTerminator.AllocateObject }
            val (writeFlag, writeCount) = program.blocks.mapNotNull { it.end as? SirEffectTerminator.WriteField }
            val read = program.blocks.mapNotNull { it.end as? SirEffectTerminator.ReadField }.single()
            assertSame(assertNotNull(execution.allocationOf(toggle)), assertNotNull(execution.fieldOf(writeFlag)).owner)
            assertSame(assertNotNull(execution.allocationOf(count)), assertNotNull(execution.fieldOf(writeCount)).owner)
            assertSame(assertNotNull(execution.fieldOf(writeCount)).owner, assertNotNull(execution.fieldOf(read)).owner)
            assertEquals(writeCount.receiver, read.receiver)

            val generic = reopened.selectExport("use.storeOpen")
            val open = assertNotNull(generic.owner.effectExecutionEntryOf(generic.name))
            val box = assertIs<RuntimeNominalType>(open.runtimeParameterTypeOf(0))
            val element = RuntimeTypeParameter(0)
            assertEquals(listOf(element), box.typeArguments)
            assertTrue(box.hasOpenErasedArguments)
            assertEquals(mapOf(0 to 0), box.erasedStorage)
            val update = open.sir.blocks.mapNotNull { it.end as? SirEffectTerminator.WriteField }.single()
            val field = assertNotNull(open.fieldOf(update))
            assertSame(box, field.owner)
            assertEquals(element, field.owner.fieldType(field.slot))

            val indexed = reopened.selectExport("use.storeIndexed")
            val indexedBody = assertNotNull(indexed.owner.effectExecutionEntryOf(indexed.name))
            val left = assertIs<RuntimeNominalType>(indexedBody.runtimeParameterTypeOf(0))
            val right = assertIs<RuntimeNominalType>(indexedBody.runtimeParameterTypeOf(1))
            assertEquals(left.typeArguments, right.typeArguments)
            assertNotEquals(left, right)
            assertTrue(left.hasOpenErasedArguments && right.hasOpenErasedArguments)
            val (writeLeft, writeRight) = indexedBody.sir.blocks.mapNotNull { it.end as? SirEffectTerminator.WriteField }
            assertSame(left, indexedBody.fieldOf(writeLeft)?.owner)
            assertSame(right, indexedBody.fieldOf(writeRight)?.owner)
        }
    }

    @Test fun privatePrimaryStorageCannotBeReadByAWorkerInTheSamePackageOrAReplayCandidate() {
        val producerRoot = root.resolve("producer")
        val sourceText = """
            package api
            public class Vault<A: Type>(private var secret: A, var visible: A)
            public fun observe(): Nat {
                val vault = Vault<Nat>(91, 7)
                return vault.visible
            }
        """.trimIndent()
        val provider = source("producer/api/Vault.lym", sourceText)
        val privateArchive = root.resolve("private-vault.lymlib")
        val publicArchive = root.resolve("public-vault.lymlib")
        val input = CompilationSession().use { session ->
            val digest = session.writeLocalBuildSnapshot(listOf(provider), listOf(producerRoot), privateArchive)
            val peer = source("producer/api/Peer.lym", """
                package api
                public fun peek(vault: Vault<Nat>): Nat = vault.secret
            """)
            val denied = assertFailsWith<LogicDiagnostic> {
                session.check(listOf(provider, peer), listOf(producerRoot))
            }
            assertContains(denied.message.orEmpty(), "field 'api.Vault.secret' is private to 'api.Vault'")
            Files.delete(peer)

            provider.writeText(sourceText.replace("private var secret", "var secret").replace("return vault.visible", "return vault.secret"))
            val publicDigest = session.writeLocalBuildSnapshot(listOf(provider), listOf(producerRoot), publicArchive)
            val contents = PublishedLogicLibrary.read(LogicLibraryInput.localSnapshot(publicArchive, publicDigest)).contents
            val publication = contents.modules.getValue("api")
            val steps = publication.steps.map { step ->
                val item = step.candidate as? DeclarationCandidate.NominalClass ?: return@map step
                val recipe = item.recipe
                val parameters = recipe.parameters.map { it.copy(privateToOwner = it.spelling == "secret") }
                val changed = NominalClassRecipe(parameters, recipe.open, recipe.parent, recipe.typeParameters, recipe.universeParameters)
                step.copy(candidate = DeclarationCandidate.NominalClass(item.name, changed, item.exported))
            }
            val altered = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to publication.copy(steps = steps))))
            val variant = root.resolve("private-field-read.lymlib")
            Files.write(variant, altered)
            LogicLibraryInput.localSnapshot(privateArchive, digest) to LogicLibraryInput.localSnapshot(variant, ArtifactIdentity.content(altered).hex)
        }
        Files.delete(provider)

        val consumer = root.resolve("consumer")
        val client = source("consumer/use/Main.lymx", "package use\npublic import api.observe")
        val rejected = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(input.second)).use { it.check(listOf(client), listOf(consumer)) }
        }
        assertContains(rejected.message.orEmpty(), "field 'api.Vault.secret' is private to 'api.Vault'")

        CompilationSession(listOf(input.first)).use { session ->
            val exported = session.check(listOf(client), listOf(consumer)).selectExport("use.observe")
            val layout = assertNotNull(exported.owner.nominalClassOf(LName("api.Vault")))
            assertEquals(listOf(true, false), layout.fields.map { it.privateToOwner })
            val entry = assertNotNull(exported.owner.effectExecutionEntryOf(exported.name))
            val read = entry.sir.blocks.mapNotNull { it.end as? SirEffectTerminator.ReadField }.single()
            assertEquals("visible", read.field.spelling)
            assertEquals(1, assertNotNull(entry.fieldOf(read)).slot)
        }
    }

    @Test fun aNominalMemberCanReadPrivateStorageOnlyInItsOwningDeclaration() {
        val producerRoot = root.resolve("producer")
        val provider = source("producer/api/Vault.lym", """
            package api
            public class Vault(private var value: Nat) {
                public fun peek(): Nat #nothrow = this.value
            }
        """)
        val archive = root.resolve("vault.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(producerRoot), archive) }
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val contents = PublishedLogicLibrary.read(input).contents
        val publication = contents.modules.getValue("api")
        val step = publication.steps.single()
        val owner = assertIs<DeclarationCandidate.NominalClass>(step.candidate)
        val member = assertIs<DeclarationCandidate.EffectProgram>(owner.members.single().program)
        assertEquals(LName("api.Vault.peek"), member.sir.name)
        assertNotNull(step.memberProofs.single().normalExits)
        val pkg = publication.packages.getValue("api")
        val file = pkg.files.single()
        val symbols = file.declarations.single()
        val detached = publication.copy(
            packages = mapOf("api" to pkg.copy(files = listOf(file.copy(declarations = symbols.map { listOf(it) })))),
            steps = listOf(
                step.copy(candidate = DeclarationCandidate.NominalClass(owner.name, owner.recipe, owner.exported), memberProofs = emptyList()),
                ModuleReplayStep(step.file, 1, member, step.memberProofs.single()),
            ),
        )
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to detached)))
        val forged = root.resolve("detached-member.lymlib")
        Files.write(forged, bytes)
        Files.delete(provider)

        val consumer = root.resolve("consumer")
        val client = source("consumer/use/Main.lym", """
            package use
            import api.Vault
            public fun check(value: Nat): Nat #nothrow {
                val vault = Vault(value)
                return vault.peek()
            }
        """)
        val rejected = assertFailsWith<LogicInputError> {
            val wrong = LogicLibraryInput.localSnapshot(forged, ArtifactIdentity.content(bytes).hex)
            CompilationSession(listOf(wrong)).use { it.check(listOf(client), listOf(consumer)) }
        }
        assertContains(rejected.message.orEmpty(), "field 'api.Vault.value' is private to 'api.Vault'")

        CompilationSession(listOf(input)).use { session ->
            val result = session.check(listOf(client), listOf(consumer)).selectExport("use.check")
            val sir = assertNotNull(result.owner.effectProgramOf(result.name))
            assertEquals(member.sir.name, assertIs<SirEffectTerminator.Invoke>(sir.blocks[1].end).target)
            val normal = result.owner.linkedEffectNormalExitsOf(result.name)
            assertEquals(emptySet(), normal.axioms)
            val execution = assertNotNull(result.owner.effectExecutionEntryOf(result.name))
            val method = assertNotNull(execution.calleeOf(member.sir.name))
            val read = method.sir.blocks.mapNotNull { it.end as? SirEffectTerminator.ReadField }.single()
            assertEquals(0, assertNotNull(method.fieldOf(read)).slot)
        }
    }

    @Test fun aGenericMemberUsesItsOwningPrivateFields() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/api/Box.lym", """
            package api
            public class Box<A: Type>(private var kept: A, private var spare: A) {
                public fun exchange(next: A): A #nothrow {
                    val before = this.kept
                    this.kept = {
                        val read = this.spare
                        next
                    }
                    return before
                }
            }
            public fun <B: Type> relay(box: Box<B>, value: B): B #nothrow = box.exchange(value)
            private fun <B: Type> keep(value: B): B #nothrow = value
            public fun <B: Type> openWith(value: B, spare: B): Box<B> #nothrow = Box<B>(keep<B>(value), spare)
        """)
        val declared = provider.functionNames()
        val exchange = LName("api.Box.exchange")
        CompilationSession().use { compiler ->
            val checked = compiler.check(listOf(provider), listOf(providerRoot))
            val module = checked.modules.single()
            val worker = assertNotNull(module.effectProgramOf(exchange))
            assertEquals(1, worker.arguments.typeParameters.size)
            val fields = worker.blocks.mapNotNull { it.end as? SirEffectTerminator.FieldRequest }
            assertEquals(listOf("kept", "spare", "kept"), fields.map { it.field.spelling })
            assertEquals(setOf(SirValue.Local(worker.firstValueSlot)), fields.map { it.receiver }.toSet())
            val write = assertIs<SirEffectTerminator.WriteField>(fields.last())
            assertEquals(SirValue.Local(worker.firstValueSlot + 1), write.value)

            val relay = declared("api.relay")
            val caller = assertNotNull(module.effectProgramOf(relay))
            val call = caller.blocks.mapNotNull { it.end as? SirEffectTerminator.Invoke }.single()
            assertEquals(exchange, call.target)
            assertEquals(listOf(bound(0)), call.instance.typeArguments)
            assertEquals(listOf(SirValue.Local(caller.firstValueSlot), SirValue.Local(caller.firstValueSlot + 1)), call.arguments)
            val evidence = assertNotNull(module.localDeclarationEvidence(relay.child("\$normalExits")))
            assertTrue(evidence.localProofAvailable)
            assertEquals(emptySet(), evidence.trustedAxioms)

            val open = assertNotNull(module.effectProgramOf(declared("api.openWith")))
            val allocation = open.blocks.mapNotNull { it.end as? SirEffectTerminator.AllocateObject }.single()
            assertEquals(LymTerm.App(LymTerm.Const(LName("api.Box")), bound(3)), allocation.nominalType)
            assertEquals(listOf(SirValue.Local(open.firstValueSlot + 2), SirValue.Local(open.firstValueSlot + 1)), allocation.arguments)
        }
    }

    @Test fun checksInheritedExceptionConstructionAndSignsItsPublicLayout() {
        val producerRoot = root.resolve("producer")
        val producer = source("producer/api/Failure.lym", """
            package api
            public class Failure(): Exception("caught")
            public fun make(): Failure {
                val issue = Failure()
                return issue
            }
            public fun forward(message: String, substitute: String): Exception {
                val issue = Exception(message)
                return issue
            }
        """.trimIndent())
        val declared = producer.functionNames()
        val archive = root.resolve("failure.lymlib")
        val interfaceFile = root.resolve("failure.lymi")
        val (digest, interfaceDigest) = CompilationSession().use { session ->
            session.writeLocalBuildSnapshot(listOf(producer), listOf(producerRoot), archive) to
                session.publishInterface(listOf(producer), listOf(producerRoot), interfaceFile).sha256
        }
        Files.delete(producer)
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val consumer = source("consumer/use/Main.lymx", """
            package use
            public import api.Failure
            public import api.make
            public import api.forward
        """.trimIndent())
        val contents = PublishedLogicLibrary.read(input).contents
        val publication = contents.modules.getValue("api")
        fun rejected(candidate: (DeclarationCandidate) -> DeclarationCandidate): String {
            val steps = publication.steps.map { it.copy(candidate = candidate(it.candidate)) }
            val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to publication.copy(steps = steps))))
            val path = Files.createTempFile(root, "invalid-allocation-", ".lymlib")
            Files.write(path, bytes)
            val changed = LogicLibraryInput.localSnapshot(path, ArtifactIdentity.content(bytes).hex)
            return assertFailsWith<LogicInputError> {
                CompilationSession(listOf(changed)).use { it.check(listOf(consumer), listOf(root.resolve("consumer"))) }
            }.message.orEmpty()
        }
        val illTypedParent = rejected { candidate ->
            if (candidate is DeclarationCandidate.NominalClass) {
                val parent = assertNotNull(candidate.recipe.parent)
                DeclarationCandidate.NominalClass(candidate.name,
                    NominalClassRecipe(emptyList(), parent = NominalParent(parent.type, listOf(natural(1)))), candidate.exported)
            } else candidate
        }
        assertContains(illTypedParent, "lym.core.String")
        val wrongSourceArgument = rejected { candidate ->
            if (candidate is DeclarationCandidate.EffectProgram && candidate.sir.name == declared("api.forward")) {
                val sir = candidate.sir
                val blocks = sir.blocks.toMutableList()
                val allocation = assertIs<SirEffectTerminator.AllocateObject>(blocks.first().end)
                blocks[0] = blocks[0].copy(end = SirEffectTerminator.AllocateObject(allocation.owner,
                    listOf(SirValue.Local(3)), allocation.next))
                candidate.copy(sir = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType, blocks))
            } else candidate
        }
        assertContains(wrongSourceArgument, "allocation changes the checked system or descriptor")
        CompilationSession(listOf(input)).use { session ->
            val checked = session.check(listOf(consumer), listOf(root.resolve("consumer")))
            val module = checked.selectExport("use.make").owner
            val failure = assertNotNull(module.nominalClassOf(LName("api.Failure")))
            val entry = assertNotNull(checked.effectExecutionEntry("use.make"))
            val site = entry.sir.blocks.mapNotNull { it.end as? SirEffectTerminator.AllocateObject }.single()
            val layout = assertNotNull(entry.allocationOf(site))
            assertEquals(failure.name, layout.name)
            assertTrue(layout.isException)
            val parentInput = assertIs<RuntimeParentArgument.Constant>(assertNotNull(layout.parentConstructor).single())
            assertEquals("caught", assertIs<RuntimeConstant.Text>(parentInput.value).value)
            assertEquals(preludeName("lym.core.Exception"), assertNotNull(layout.parent).name)
            val forward = assertNotNull(checked.effectExecutionEntry("use.forward"))
            val forwarded = forward.sir.blocks.mapNotNull { it.end as? SirEffectTerminator.AllocateObject }.single()
            val forwardedLayout = assertNotNull(forward.allocationOf(forwarded))
            assertTrue(forwardedLayout.isException)
            assertEquals(listOf(LymTerm.Const(preludeName("lym.core.String"))), forwardedLayout.argumentTypes)
            assertEquals(listOf(SirValue.Local(2)), forwarded.arguments)
        }
        val constructor = source("consumer/use/Construct.lym", """
            package use
            import api.Failure
            public fun construct(): Failure = Failure()
        """.trimIndent())
        CompilationSession(listOf(LogicLibraryInput(interfaceFile, interfaceDigest))).use { session ->
            val checked = session.check(listOf(constructor), listOf(root.resolve("consumer")))
            val entry = assertNotNull(checked.effectExecutionEntry("use.construct"))
            val site = entry.sir.blocks.mapNotNull { it.end as? SirEffectTerminator.AllocateObject }.single()
            val layout = assertNotNull(entry.allocationOf(site))
            assertTrue(layout.isException)
            assertTrue(layout.importedConstructor)
            assertEquals(preludeName("lym.core.Exception"), assertNotNull(layout.parent).name)
            assertNull(layout.parentConstructor)
        }
    }

    @Test fun ordinaryConditionalBindsTheSharedReplySlot() {
        val producer = conditionalProvider()
        val module = CompilationSession().use { session ->
            session.check(listOf(producer), listOf(root.resolve("producer"))).modules.single()
        }
        val entry = producer.functionName("api.observe")
        val program = assertNotNull(module.effectProgramOf(entry))
        val branch = assertIs<SirEffectTerminator.Branch>(program.blocks[1].end)
        assertEquals(2, branch.next.target)
        assertEquals(branch.joinedType, program.blocks[2].replyType)
        assertEquals(SirValue.Local(6), assertIs<SirEffectTerminator.Return>(program.blocks[2].end).value)
    }

    @Test fun conditionalReplayKeepsGuardArmsAndJoinOperands() {
        val producer = conditionalProvider()
        val fixedProducer = source("producer/api/Fixed.lym", """
            package api
            import lym.core.Eq
            public fun keepNat(n: Nat): Nat #total = n
            public fun fixed(): Nat {
                val cell = Cell(9, 17)
                val selected = keepNat(37)
                val observed = if (true) {
                    cell.value = selected
                    cell.value
                } else { cell.value }
                return observed
            }
            public fun decided(left: Bool, right: Bool): Nat {
                val observed = if (Eq<Bool>(left, right)) {
                    val cell = Cell(9, 17)
                    cell.value = 37
                    cell.value
                } else {
                    val cell = Cell(9, 17)
                    cell.value = 73
                    cell.value
                }
                return observed
            }
        """)
        val declared = fixedProducer.functionNames()
        val archive = root.resolve("conditional.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(producer), listOf(root.resolve("producer")), archive) }
        val original = LogicLibraryInput.localSnapshot(archive, digest)
        val contents = PublishedLogicLibrary.read(original).contents
        val publication = contents.modules.getValue("api")
        val observe = producer.functionName("api.observe")
        val step = publication.steps.single { it.candidate.replayName == observe }
        val claim = step.candidate as DeclarationCandidate.EffectProgram
        val sir = claim.sir
        val branch = assertIs<SirEffectTerminator.Branch>(sir.blocks[1].end)
        val swapped = sir.blocks.toMutableList()
        swapped[1] = swapped[1].copy(end = branch.copy(whenTrue = branch.whenFalse, whenFalse = branch.whenTrue))
        val wrongGuard = sir.blocks.toMutableList()
        val trueValue = SirValue.Constructor(CorePrelude.BOOL, CorePrelude.BOOL.child("true"))
        wrongGuard[1] = wrongGuard[1].copy(end = branch.copy(guard = trueValue))
        val wrongJoin = sir.blocks.toMutableList()
        wrongJoin[2] = wrongJoin[2].copy(end = SirEffectTerminator.Return(SirValue.Local(3)))
        val decidedStep = publication.steps.single { it.candidate.replayName == declared("api.decided") }
        val decidedSir = assertIs<DeclarationCandidate.EffectProgram>(decidedStep.candidate).sir
        val decision = assertIs<SirEffectTerminator.Decide>(decidedSir.blocks.first().end)
        val wrongProposition = CorePrelude.eqType(CorePrelude.boolType(), bound(0), bound(1))
        val changedDecision = listOf(decidedSir.blocks.first().copy(end = decision.copy(proposition = wrongProposition))) +
            decidedSir.blocks.drop(1)
        Files.delete(producer)
        Files.delete(fixedProducer)

        val clientRoot = root.resolve("consumer")
        val client = source("consumer/use/Main.lymx", """
            package use
            public import api.observe
            public import api.fixed
            public import api.decided
        """)
        for ((selected, blocks, message) in listOf(
            Triple(step, swapped, "field write changes its SIR operand"),
            Triple(step, wrongGuard, "branch guard changes its SIR operand"),
            Triple(step, wrongJoin, "block 2 changes the SIR lexical operand"),
            Triple(decidedStep, changedDecision, "decision branch changes the checked proposition"),
        )) {
            val originalProgram = assertIs<DeclarationCandidate.EffectProgram>(selected.candidate)
            val originalSir = originalProgram.sir
            val edited = SirEffectFunction(originalSir.name, originalSir.parameterTypes, originalSir.returnType, blocks, originalSir.errorType)
            val steps = publication.steps.map { if (it === selected) it.copy(candidate = originalProgram.copy(sir = edited)) else it }
            val data = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to publication.copy(steps = steps))))
            val variant = Files.createTempFile(root, "bad-conditional-", ".lymlib")
            Files.write(variant, data)
            val changed = LogicLibraryInput.localSnapshot(variant, ArtifactIdentity.content(data).hex)
            val rejected = assertFailsWith<LogicInputError> {
                CompilationSession(listOf(changed)).use { it.check(listOf(client), listOf(clientRoot)) }
            }
            assertContains(rejected.message.orEmpty(), message)
        }
        CompilationSession(listOf(original)).use { session ->
            val reopened = session.check(listOf(client), listOf(clientRoot))
            val entry = reopened.selectExport("use.observe")
            val originalBranch = assertIs<SirEffectTerminator.Branch>(assertNotNull(entry.owner.effectProgramOf(entry.name)).blocks[1].end)
            assertEquals(branch.guard, originalBranch.guard)
            val fixed = reopened.selectExport("use.fixed")
            val fixedBlocks = assertNotNull(fixed.owner.effectProgramOf(fixed.name)).blocks
            val evaluationIndex = fixedBlocks.indexOfFirst { it.end is SirEffectTerminator.Evaluate }
            assertTrue(evaluationIndex >= 0)
            val evaluation = assertIs<SirEffectTerminator.Evaluate>(fixedBlocks[evaluationIndex].end)
            val call = assertIs<SirValue.Call>(evaluation.value)
            assertEquals(declared("api.keepNat"), call.name)
            assertEquals(listOf(SirValue.Natural(BigInteger.valueOf(37))), call.arguments)
            assertEquals(LymTerm.Const(CorePrelude.NAT), evaluation.result)
            assertEquals(evaluationIndex + 1, evaluation.next.target)
            assertEquals(evaluation.result, fixedBlocks[evaluation.next.target].replyType)
            val fixedBranch = fixedBlocks.map { it.end }.filterIsInstance<SirEffectTerminator.Branch>().single()
            val constant = assertIs<SirValue.Constructor>(fixedBranch.guard)
            assertEquals(trueValue.family, constant.family)
            assertEquals(trueValue.name, constant.name)
            assertTrue(constant.fields.isEmpty())

            val decided = reopened.selectExport("use.decided")
            val decisionBlocks = assertNotNull(decided.owner.effectProgramOf(decided.name)).blocks
            val replayed = assertIs<SirEffectTerminator.Decide>(decisionBlocks.first().end)
            assertEquals(CorePrelude.eqType(CorePrelude.boolType(), bound(1), bound(0)), replayed.proposition)
            assertEquals(LymTerm.Const(CorePrelude.NAT), replayed.joinedType)
            assertEquals(preludeName("lym.logic.bool.boolDecidableEq"), assertIs<SirValue.Call>(replayed.decision).name)
            for ((arm, value) in listOf(replayed.whenTrue to 37L, replayed.whenFalse to 73L)) {
                val write = assertIs<SirEffectTerminator.WriteField>(arm.blocks[1].end)
                val read = assertIs<SirEffectTerminator.ReadField>(arm.blocks[2].end)
                assertEquals(SirValue.Natural(BigInteger.valueOf(value)), write.value)
                assertEquals(write.field, read.field)
                assertEquals(write.receiver, read.receiver)
            }
        }
    }

    private fun conditionalProvider() = source("producer/api/Cell.lym", """
        package api
        public class Cell(var value: Nat, var spare: Nat)
        public fun observe(flag: Bool, substitute: Nat): Nat {
            val cell = Cell(9, 17)
            val observed = if (flag) {
                cell.value = 37
                cell.value
            } else {
                cell.value = 73
                cell.value
            }
            return observed
        }
    """)

    @Test fun allocationReplayChecksTheOrderOfSameTypedConstructorArguments() {
        val producer = allocationProvider()
        val archive = root.resolve("allocation.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(producer), listOf(root.resolve("producer")), archive) }
        val original = LogicLibraryInput.localSnapshot(archive, digest)
        val contents = PublishedLogicLibrary.read(original).contents
        val publication = contents.modules.getValue("api")
        val steps = publication.steps.map { step ->
            val item = step.candidate as? DeclarationCandidate.EffectProgram ?: return@map step
            val sir = item.sir
            val blocks = sir.blocks.toMutableList()
            val end = assertIs<SirEffectTerminator.AllocateObject>(blocks[1].end)
            blocks[1] = blocks[1].copy(end = SirEffectTerminator.AllocateObject(end.owner, end.arguments.reversed(), end.next))
            step.copy(candidate = item.copy(sir = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType, blocks)))
        }
        val data = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to publication.copy(steps = steps))))
        val changed = root.resolve("swapped.lymlib")
        Files.write(changed, data)
        Files.delete(producer)

        val clientRoot = root.resolve("consumer")
        val client = source("consumer/use/Main.lymx", "package use\npublic import api.allocateAndWrite")
        val swapped = LogicLibraryInput.localSnapshot(changed, ArtifactIdentity.content(data).hex)
        val rejected = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(swapped)).use { it.check(listOf(client), listOf(clientRoot)) }
        }
        assertContains(rejected.message.orEmpty(), "allocation changes constructor argument 1 for 'api.Cell'")
        CompilationSession(listOf(original)).use { session ->
            val entry = session.check(listOf(client), listOf(clientRoot)).selectExport("use.allocateAndWrite")
            assertNotNull(entry.owner.effectProgramOf(entry.name))
        }
    }

    private fun allocationProvider() = source("producer/api/Cell.lym", """
        package api
        public class Cell(var value: Nat, var spare: Nat)
        public fun allocateAndWrite(v: Nat): Nat {
            val earlier = Cell(40, 41)
            val cell = Cell(9, 17)
            cell.value = v
            return cell.spare
        }
    """)

    private fun provider() = source("producer/api/Cell.lym", """
        package api
        public class Cell(var value: Nat, var spare: Nat)
        public fun replace(cell: Cell, v: Nat): Nat {
            cell.value = v
            return cell.value
        }
    """)

    private fun source(path: String, text: String): Path = root.resolve(path).also {
        it.parent.createDirectories()
        it.writeText(text.trimIndent())
    }

    private fun natural(value: Long) = CorePrelude.natLiteral(BigInteger.valueOf(value))
}
