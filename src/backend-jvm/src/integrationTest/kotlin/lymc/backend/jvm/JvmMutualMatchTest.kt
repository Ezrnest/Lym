package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import lymc.compiler.backend.KotlinBackendException
import lymc.erasure.lowerToMir
import lymc.erasure.lowerEffectToMir
import lymc.mir.MirDataType
import lymc.mir.MirTypeParameter
import lymc.toolchain.CompilationSession
import lymc.toolchain.LogicLibraryInput
import lymc.translation.validation.CheckedMir
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class JvmMutualMatchTest {
    @TempDir lateinit var root: Path

    @Test fun effectfulMatchEvaluatesTheSubjectOnceAcrossNestedPeerFields() {
        val fixture = Path.of("../../tests/installed-toolchain/worker-evidence/mutual-match/nested/Follow.lym")
        val source = Files.copy(fixture, root.resolve("nested").createDirectories().resolve(fixture.fileName))
        val checked = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        Files.delete(source)
        val entry = assertNotNull(checked.effectExecutionEntry("nested.caller"))
        val verified = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("follow.jar")
        generateJvmFixture(verified).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            for (n in listOf(0, 5, 47)) {
                assertEquals("(1, ($n, $n))", runtime.display(n, false, false))
                assertEquals("(1, (17, 17))", runtime.display(n, false, true))
                assertEquals("(1, (${n + 1}, ${n + 1}))", runtime.display(n, true, false))
                assertEquals("(1, (29, 29))", runtime.display(n, true, true))
            }
        }
    }

    @Test fun indexedEffectArmsKeepTheTwoFieldsDistinctAndEvaluateTheReceiverOnce() {
        val fixture = Path.of("../../tests/installed-toolchain/worker-evidence/indexed-match/nested/Receive.lym")
        val source = Files.copy(fixture, root.resolve("nested").createDirectories().resolve(fixture.fileName))
        val checked = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        Files.delete(source)
        val entry = assertNotNull(checked.effectExecutionEntry("nested.caller"))
        val verified = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("receive.jar")
        generateJvmFixture(verified).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            for ((n, v) in listOf(0 to 17, 3 to 0, 29 to 41)) {
                assertEquals("((1, $n), ($v, $v))", runtime.display(n, v, false))
                assertEquals("((1, $v), (${n + 1}, ${n + 1}))", runtime.display(n, v, true))
            }
        }
    }

    private fun companions(provider: Path): LogicLibraryInput {
        val library = root.resolve("companions.lymlib")
        val publication = CompilationSession().use {
            it.publishInterface(listOf(provider.resolve("companions/Induct.lymx")), listOf(provider), library, "companions")
        }
        return LogicLibraryInput(library, publication.sha256)
    }

    @Test fun aPublishedMessageCountsItsQuotedConversationWithNoRuntimeIndex() {
        val fixtures = Path.of("../../tests/installed-toolchain")
        val tactics = companions(fixtures.resolve("formalization/provider"))
        fun source(path: String): Path {
            val destination = root.resolve(path)
            destination.parent.createDirectories()
            return Files.copy(fixtures.resolve("indexed").resolve(path), destination)
        }
        val providers = listOf("Frame", "Transfer", "Conversation").map { source("frame/$it.lymx") }
        val published = publishJvmFixtureLibrary(providers, root, root.resolve("frame.jar"),
            listOf("frame.length", "frame.quotedLength"))
        providers.forEach(Files::delete)
        val client = source("client/Conversation.lymx")
        val compilation = CompilationSession(listOf(tactics, published.logic)).use { it.check(listOf(client), listOf(root)) }
        val entry = compilation.program("client.review").prepare()
        val mir = lowerToMir(entry)
        fun inputType(name: String): MirDataType {
            val function = mir.functions.single { it.name == published.functions["frame.$name"] }
            assertTrue(function.importedInterface)
            return assertIs<MirDataType>(function.ordinaryParameterTypes.single())
        }
        val conversation = inputType("length")
        val message = inputType("quotedLength")
        assertEquals("frame.Conversation", conversation.classifier)
        assertEquals("frame.Message", message.classifier)
        val appended = assertNotNull(conversation.variantConstructors()).last().fields
        assertEquals(listOf(conversation, message), appended)
        val reply = assertNotNull(message.variantConstructors()).last().fields
        assertEquals(3, reply.size)
        assertEquals(conversation, reply.last())
        val checked = CheckedMir.verifyErasure(entry, mir)
        val input = compileJvmFixtureLinkInput(checked, compilation.libraryOrigins, jvmNames = compilation.jvmNames)
        listOf(client, tactics.file, published.logic.file).forEach(Files::delete)
        assertFailsWith<KotlinBackendException> { input.link(emptyList()) }
        val jar = root.resolve("dialog.jar")
        input.link(listOf(published.jvm)).writeJar(jar)
        Files.delete(published.jvm.file)
        withJvmFixture(jar) { runtime ->
            for (n in listOf(0, 7, 42, 127)) {
                assertEquals("(2, [(${n + 1}, 1), ($n, 0)])", runtime.display(n, true))
                assertEquals("(2, [(${n + 1}, 0), ($n, 0)])", runtime.display(n, false))
            }
        }
    }

    @Test fun anIndexedMatchInspectsTheOtherFamilyAndDisplaysBothRecursiveDirections() {
        val fixture = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
            .map { it.resolve("tests/installed-toolchain/formalization") }.first { Files.isDirectory(it) }
        val provider = fixture.resolve("provider")
        val tactics = companions(provider)
        val source = root.resolve("run").createDirectories().resolve("Check.lymx")
        source.writeText("""
            package run
            import lym.core.*
            import paths.*
            import client.returnsToEnd
            public fun checkPath(short: Bool): Pair<Right<true>, Bool> {
                val end = Right.back<0>(Left.zero)
                val longer = Right.back<1>(Left.next<true>(end))
                val chosen: Right<true> = if (short) end else longer
                return Pair<Right<true>, Bool>(chosen, returnsToEnd<true>(chosen))
            }
        """.trimIndent())
        val types = Files.copy(provider.resolve("paths/Types.lymx"), root.resolve("paths").createDirectories().resolve("Types.lymx"))
        val proofs = Files.copy(fixture.resolve("client/client/Paths.lymx"),
            root.resolve("client").createDirectories().resolve("Paths.lymx"))
        val compilation = CompilationSession(listOf(tactics)).use {
            it.check(listOf(source, types, proofs), listOf(root))
        }
        val entry = compilation.program("run.checkPath").prepare()
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        val jar = root.resolve("paths.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(Right.back(Left.zero), true)", runtime.display(true))
            assertEquals("(Right.back(Left.next(Right.back(Left.zero))), false)", runtime.display(false))
        }
    }

    @Test fun directStructuralRecursionUsesOnlyTheSelfFieldAlongsideAThreeFamilyCycle() {
        val source = root.resolve("Cycle.lymx")
        source.writeText("""
            import lym.core.*
            mutual {
                public inductive class Path: Type {
                    case empty: Path
                    case step(branch: Edge, rest: Path): Path
                }
                public inductive class Edge: Type { case go(to: Link): Edge }
                public inductive class Link: Type { case back(path: Path): Link }
            }
            private fun depth(p: Path): Nat #transparent = when (p) {
                case Path.empty => 0
                case Path.step(branch, rest) => Nat.Succ(depth(rest))
            }
            private fun follow(b: Edge): Path #transparent = when (b) {
                case Edge.go(Link.back(p)) => p
            }
            public fun checkCycle(): Pair<Path, Pair<Nat, Nat>> #transparent {
                val edge = Edge.go(Link.back(Path.empty))
                val once = Path.step(edge, Path.empty)
                val twice = Path.step(edge, once)
                val branch = Edge.go(Link.back(twice))
                val selected = Path.step(branch, Path.empty)
                return Pair<Path, Pair<Nat, Nat>>(selected, Pair<Nat, Nat>(depth(selected), depth(follow(branch))))
            }
            public theorem differentLengths(): checkCycle().second == Pair<Nat, Nat>(1, 2) by proof { @exact(refl) }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source)) }
        val entry = compilation.program("checkCycle").prepare()
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        val jar = root.resolve("cycle.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            val edge = "Edge.go(Link.back(Path.empty))"
            val twice = "Path.step($edge, Path.step($edge, Path.empty))"
            assertEquals("(Path.step(Edge.go(Link.back($twice)), Path.empty), (1, 2))", runtime.display())
        }
    }

    @Test fun theOnlyPayloadLivesAcrossTheBoundaryOfThePublishedFamily() {
        val provider = root.resolve("provider")
        val source = provider.resolve("nodes").createDirectories().resolve("Nodes.lymx")
        source.writeText("""
            package nodes
            import lym.core.*
            universe u
            mutual {
                public inductive class Node<A: Type u>: Type u {
                    case leaf(value: A): Node<A>
                    case step(next: Edge<A>): Node<A>
                }
                public inductive class Edge<A: Type u>: Type u {
                    case back(item: Node<A>): Edge<A>
                }
            }
            public fun read<A: Type u>(edge: Edge<A>, fallback: A): A #transparent = when (edge) {
                case Edge.back(Node.leaf(x)) => x
                case Edge.back(Node.step(_)) => fallback
            }
        """.trimIndent())
        val published = publishJvmFixtureLibrary(source, provider, root.resolve("nodes.jar"), listOf("nodes.read"))
        Files.delete(source)
        val client = root.resolve("client")
        val consumer = client.resolve("use").createDirectories().resolve("Read.lymx")
        consumer.writeText("""
            package use
            import lym.core.*
            import nodes.*
            public fun run(x: Nat, b: Bool): Pair<Nat, Pair<Bool, Nat>> #transparent {
                val n = Edge.back<Nat>(Node.leaf<Nat>(x))
                val flag = Edge.back<Bool>(Node.leaf<Bool>(b))
                val next = Edge.back<Nat>(Node.step<Nat>(n))
                return Pair<Nat, Pair<Bool, Nat>>(read(n, 0), Pair<Bool, Nat>(read(flag, false), read(next, 9)))
            }
            public theorem readsBoth(): run(7, true) == Pair<Nat, Pair<Bool, Nat>>(7, Pair<Bool, Nat>(true, 9))
                by proof { @exact(refl) }
        """.trimIndent())
        val compilation = CompilationSession(listOf(published.logic)).use { it.check(listOf(consumer), listOf(client)) }
        val entry = compilation.program("use.run").prepare()
        val candidate = lowerToMir(entry)
        val read = candidate.functions.single { it.name == published.functions["nodes.read"] }
        assertTrue(read.importedInterface)
        val edge = assertIs<MirDataType>(read.ordinaryParameterTypes.first())
        val node = assertIs<MirDataType>(assertNotNull(edge.variantConstructors()).single().fields.single())
        val cases = assertNotNull(node.variantConstructors())
        assertEquals(MirTypeParameter(0), cases.first().fields.single())
        assertEquals(edge, cases.last().fields.single())
        val checked = CheckedMir.verifyErasure(entry, candidate)
        val input = compileJvmFixtureLinkInput(checked, compilation.libraryOrigins, jvmNames = compilation.jvmNames)
        Files.delete(consumer)
        Files.delete(published.logic.file)
        val jar = root.resolve("use.jar")
        input.link(listOf(published.jvm)).writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(7, (true, 9))", runtime.display(7, true))
            assertEquals("(0, (false, 9))", runtime.display(0, false))
        }
    }
}
