package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import lymc.artifact.ArtifactIdentity
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class NestedEliminationInterfaceTest {
    @TempDir lateinit var root: Path

    private val witness = "private theorem use(): Tree.nestedRec.{0, 0}<Nat> == Tree.nestedRec.{0, 0}<Nat> by proof { @exact(refl) }"
    private val box = """
        package containers
        import lym.core.*
        universe u
        public inductive class Box<A: Type u>: Type u {
            private case stop: Box<A>
            case link(head: A, tail: Box<A>): Box<A>
        }
    """.trimIndent()
    private val treeDefinition = """
        public inductive class Tree<A: Type u>: Type u {
            case leaf(label: A): Tree<A>
            case fork(children: Box<Tree<A>>): Tree<A>
        }
    """.trimIndent()
    private val tree = "$box\n$treeDefinition\n$witness"

    private val ordinary = """
        package client
        import containers.*
        universe u
        public theorem intact<A: Type u>(t: Tree<A>): t == t by proof {
            @induct(t) {
                case Tree.leaf(x) => @exact(refl)
                case Tree.fork(xs) => @exact(refl)
            }
        }
    """.trimIndent()

    @Test fun onlyTheNestedEntryDependsOnTheContainerEliminator() {
        val producerRoot = root.resolve("producer")
        val provider = producerRoot.resolve("containers").createDirectories().resolve("Tree.lymx")
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("client").createDirectories().resolve("Use.lymx")
        val nested = "containers.Tree.nestedRec"
        val useNested = "$ordinary\n$witness"
        val archives = linkedMapOf<Boolean, List<LogicLibraryInput>>()
        CompilationSession().use { session ->
            for (hidden in listOf(false, true)) {
                provider.writeText(if (hidden) tree else tree.replace("private case", "case"))
                val archive = root.resolve("trees-$hidden.lymlib")
                val snapshot = root.resolve("trees-$hidden.snapshot")
                val files = listOf(provider)
                val roots = listOf(producerRoot)
                val publication = session.publishInterface(files, roots, archive)
                val snapshotDigest = session.writeLocalBuildSnapshot(files, roots, snapshot)
                archives[hidden] = listOf(LogicLibraryInput(archive, publication.sha256),
                    LogicLibraryInput.localSnapshot(snapshot, snapshotDigest))
            }
            val sibling = provider.resolveSibling("Other.lymx")
            sibling.writeText("package containers\n$witness")
            val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(provider, sibling), listOf(producerRoot)) }
            assertContains(error.message.orEmpty(), "nestedRec")
        }
        Files.delete(provider)
        for ((hidden, inputs) in archives) for (input in inputs) {
            CompilationSession(listOf(input)).use { session ->
                fun check(text: String): CheckedCompilation {
                    client.writeText(text)
                    return session.check(listOf(client), listOf(clientRoot))
                }
                val checked = check(ordinary)
                assertContains(checked.libraryOrigins.keys, "containers.Tree.rec")
                assertEquals(!hidden, nested in checked.libraryOrigins)
                val proof = checked.selectExport("client.intact")
                proof.owner.replay(proof.name)
                if (!hidden) check(useNested) else {
                    val missing = assertFailsWith<LogicDiagnostic> { check(useNested) }
                    assertContains(missing.message.orEmpty(), "nestedRec")
                    val invalid = ordinary.replace("case Tree.fork(xs)", "case Tree.fork(xs) with ih")
                    assertContains(assertFailsWith<LogicDiagnostic> { check(invalid) }.message.orEmpty(),
                        "inaccessible eliminator '$nested'")
                }
            }
        }
    }

    @Test fun replacingAnExternalContainerRebuildsTheTraversalWithoutChangingOrdinaryElimination() {
        val source = root.resolve("sources")
        val container = source.resolve("containers").createDirectories().resolve("Box.lymx")
        val forest = source.resolve("trees").createDirectories().resolve("Forest.lymx")
        val client = source.resolve("client").createDirectories().resolve("Use.lymx")
        val definition = "package trees\nimport containers.Box\nuniverse u\n$treeDefinition"
        val useTree = ordinary.replace("containers.*", "trees.*")
        fun publish(session: CompilationSession, file: Path, label: String): LogicLibraryInput {
            val archive = root.resolve("$label.lymlib")
            val module = file.parent.fileName.toString()
            val result = session.publishInterface(listOf(file), listOf(source), archive, module)
            Files.delete(file)
            return LogicLibraryInput(archive, result.sha256)
        }
        val inputs = mutableListOf<List<LogicLibraryInput>>()
        CompilationSession().use { session ->
            for (hidden in listOf(false, true)) {
                container.writeText(if (hidden) box else box.replace("private case", "case"))
                val base = CompilationSession().use { publish(it, container, "base-$hidden") }
                session.replaceLibraries(listOf(base))
                forest.writeText("$definition\n$witness")
                if (hidden) {
                    val invalid = assertFailsWith<LogicDiagnostic> { session.check(listOf(forest), listOf(source)) }
                    assertContains(invalid.message.orEmpty(), "nestedRec")
                } else session.check(listOf(forest), listOf(source))
                forest.writeText(definition)
                inputs.add(listOf(base, publish(session, forest, "tree-$hidden")))
            }
        }
        CompilationSession(inputs.first()).use { session ->
            fun check(text: String): CheckedCompilation {
                client.writeText(text)
                return session.check(listOf(client), listOf(source))
            }
            // A full traversal inherits the types of its binders without
            // introducing any container spellings into the customer's scope.
            val nested = useTree + "\n" + """
                public ghost fun count(t: Tree<Nat>): Nat #transparent =
                    Tree.nestedRec.{0, 1}<Nat>({ _ -> Nat }, { _ -> Nat },
                        { _ -> 0 }, { children, size -> size },
                        0, { child, value, rest, total -> Nat.Succ(total) }, t)
            """.trimIndent()
            val name = "trees.Tree.nestedRec"
            assertContains(check(nested).libraryOrigins.keys, name)
            val explicit = nested.replace("trees.*", "trees.*\nimport containers.Box") + "\n$witness"
            assertContains(check(explicit).libraryOrigins.keys, name)
            val usesBox = nested.replace("Nat.Succ(total)", """
                when (Box.stop<Nat>) {
                    case Box.stop => Nat.Succ(total)
                    case Box.link(_, _) => total
                }
            """.trimIndent())
            val missing = assertFailsWith<LogicDiagnostic> { check(usesBox) }
            assertContains(missing.message.orEmpty(), "Box")
            check(usesBox.replace("trees.*", "trees.*\nimport containers.Box"))
            session.replaceLibraries(inputs.last())
            val rejected = assertFailsWith<LogicDiagnostic> { check(nested) }
            assertContains(rejected.message.orEmpty(), "nestedRec")
            assertFalse(name in check(useTree).libraryOrigins)
            session.replaceLibraries(inputs.first())
            assertContains(check(nested).libraryOrigins.keys, name)
        }
    }

    @Test fun publishedTraversalIsRecheckedEvenWhenTheContainerConstructorsRemainPublic() {
        val producerRoot = root.resolve("producer")
        val provider = producerRoot.resolve("containers").createDirectories().resolve("Tree.lymx")
        provider.writeText(tree.replace("private case", "case"))
        val archive = root.resolve("trees.lymlib")
        val input = CompilationSession().use { publisher ->
            val publication = publisher.publishInterface(listOf(provider), listOf(producerRoot), archive)
            LogicLibraryInput(archive, publication.sha256)
        }
        Files.delete(provider)
        val contents = PublishedLogicLibrary.read(input).contents
        val module = contents.modules.values.single()
        val pkg = module.packages.getValue("containers")
        val file = pkg.files.single()
        val modified = file.copy(declarations = file.declarations.map { slot -> slot.filterNot { it.spelling == "Box.rec" } })
        val rewritten = module.copy(packages = mapOf(pkg.name to pkg.copy(files = listOf(modified))))
        Files.write(archive, LogicLibraryCodec.encode(contents.copy(modules = mapOf(module.name to rewritten))))
        val changed = LogicLibraryInput(archive, ArtifactIdentity.file(archive).hex)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("client").createDirectories().resolve("Use.lymx")
        client.writeText(ordinary)
        val invalid = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(changed)).use { it.check(listOf(client), listOf(clientRoot)) }
        }
        assertContains(invalid.message.orEmpty(), "published nested recursor 'containers.Tree.nestedRec' exposes a private member")
    }

    @Test fun onlyCheckedPublicNestedRecursorsAreAvailableFromSourceFreeArtifacts() {
        val producerRoot = root.resolve("producer")
        val provider = producerRoot.resolve("trees").createDirectories().resolve("Tree.lymx")
        provider.writeText("""
            package trees
            import lym.core.*
            universe u

            public inductive class Tree<A: Type u>: Type u {
                case node(label: A, children: List<Tree<A>>): Tree<A>
            }
            public inductive class Hidden<A: Type u>: Type u {
                private case node(label: A, children: List<Hidden<A>>): Hidden<A>
            }
            public inductive class Pairish<A: Type u>: Type u {
                case pair(left: A, right: A): Pairish<A>
            }
            public inductive class Unavailable<A: Type u>: Type u {
                case node(children: Pairish<Unavailable<A>>): Unavailable<A>
            }
        """.trimIndent())
        val archive = root.resolve("trees.lymlib")
        val snapshot = root.resolve("trees.snapshot")
        val (library, local) = CompilationSession().use { session ->
            val published = session.publishInterface(listOf(provider), listOf(producerRoot), archive)
            val snapshotDigest = session.writeLocalBuildSnapshot(listOf(provider), listOf(producerRoot), snapshot)
            LogicLibraryInput(archive, published.sha256) to LogicLibraryInput.localSnapshot(snapshot, snapshotDigest)
        }
        Files.delete(provider)

        val consumerRoot = root.resolve("consumer")
        val consumer = consumerRoot.resolve("client").createDirectories().resolve("Use.lymx")
        val source = """
            package client
            import lym.core.*
            import trees.Tree
            import trees.Tree.nestedRec as choose

            public theorem keepsEntry(): choose.{0, 0}<Nat> == choose.{0, 0}<Nat> by proof { @exact(refl) }
        """.trimIndent()
        for (input in listOf(library, local)) CompilationSession(listOf(input)).use { session ->
            consumer.writeText(source)
            val checked = session.check(listOf(consumer), listOf(consumerRoot))
            assertContains(checked.libraryOrigins.keys, "trees.Tree.nestedRec")
            assertFalse("trees.Hidden.nestedRec" in checked.libraryOrigins)
            assertFalse("trees.Unavailable.nestedRec" in checked.libraryOrigins)
            val theorem = checked.selectExport("client.keepsEntry")
            theorem.owner.replay(theorem.name)

            consumer.writeText(source + "\npublic fun invalid(): Nat = choose.{0, 1}<Nat>()\n")
            val runtime = assertFailsWith<LogicDiagnostic> { session.check(listOf(consumer), listOf(consumerRoot)) }
            assertContains(runtime.message.orEmpty(), "nested elimination requires a logical position")
        }
    }
}
