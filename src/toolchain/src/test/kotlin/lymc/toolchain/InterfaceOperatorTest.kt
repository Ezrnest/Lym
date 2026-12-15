package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.artifact.ArtifactIdentity
import lymc.core.LName
import lymc.elab.LogicDiagnostic

internal class InterfaceOperatorTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))

    @Test fun projectedOperatorsInferOutputsAndLiteralInputsAcrossAPublishedInterface() {
        val provider = source("operations/Apply.lymx", """
            package operations
            universe u, v, w
            public interface Add<A: Type u, B: Type v, out R: Type w> {
                operator("+") fun plus(x: A, y: B): R
            }
            public interface Mul<A: Type u, B: Type v, out R: Type w> {
                operator("*", infixl) fun times(x: A, y: B): R
            }
            public interface Sum<A: Type u>: Add<A, A, A> {
                theorem comm(x: A, y: A): x + y == y + x
            }
            public interface Neg<A: Type u> {
                operator("-") fun negate(x: A): A
                theorem twice(x: A): -(-x) == x
            }
            public interface Scales: Mul<Nat, Bool, Nat> {}
            public interface Stored { val op: Add<Bool, Nat, Bool> }
            public instance fun provide(context s: Stored): Add<Bool, Nat, Bool> #transparent = s.op
        """)
        val library = root.resolve("operations.lymlib")
        val publication = clientSession().use { it.publishInterface(listOf(provider), roots, library, "operations") }
        Files.delete(provider)
        val text = """
            package customer
            import operations.Add as Addition
            import operations.Add.plus as combine
            import operations.Mul
            import operations.Sum
            import operations.Neg
            import operations.Scales
            import operations.Stored
            universe u, v, w
            public fun add<A: Type u, B: Type v, R: Type w>(context a: Addition<A, B, R>, x: A, y: B): R #transparent {
                val value = x + y
                return value
            }
            public theorem law<A: Type u, B: Type v, R: Type w>(context a: Addition<A, B, R>, x: A, y: B):
                add(x, y) == a.plus(x, y) by proof { @exact(refl) }
            public theorem parent<A: Type u>(context s: Sum<A>, x: A, y: A):
                x + y == y + x by proof { @exact(s.comm(x, y)) }
            public theorem twice<A: Type u>(context n: Neg<A>, x: A): -(-x) == x by proof { @exact(n.twice(x)) }
            public fun scale(context s: Scales, x: Bool): Nat #transparent = 2 * x
            public theorem scaled(context s: Scales, x: Bool): scale(x) == s.times(2, x) by proof { @exact(refl) }
            public fun choose(context a: Addition<Bool, Bool, Nat>, b: Addition<Bool, Bool, Bool>, x: Bool): Bool =
                withContext(b) { x + x }
            public fun derived(context s: Stored, x: Bool, n: Nat): Bool #transparent = x + n
            public theorem supplied(context s: Stored, x: Bool, n: Nat):
                derived(x, n) == s.op.plus(x, n) by proof { @exact(refl) }
            public fun run(): Nat #transparent = scale(Scales.mk(Mul.mk({ n, b -> Nat.Succ(n) })), true)
            public theorem answer: run() == 3 by proof { @exact(refl) }
        """.trimIndent()
        val client = source("customer/Use.lymx", text)
        clientSession(listOf(LogicLibraryInput(library, publication.sha256))).use { compiler ->
            fun check() = compiler.check(listOf(client), roots)
            val checked = check()
            for (name in listOf("scale", "choose", "derived", "run")) checked.program("customer.$name").prepare()
            for (name in listOf("law", "parent", "twice", "scaled", "supplied", "answer")) {
                checked.selectExport("customer.$name").owner.replay(LName("customer.$name"))
            }
            fun reject(body: String, reason: String) {
                client.writeText("$text\npublic fun bad($body")
                val failure = assertFailsWith<LogicDiagnostic> { check() }
                assertContains(failure.message.orEmpty(), reason)
            }
            reject("context a: Addition<Bool, Bool, Nat>, context b: Addition<Bool, Bool, Bool>, x: Bool): Bool = x + x",
                "ambiguous lexical context")
            reject("context a: Addition<Bool, Bool, Nat>, context b: Addition<Bool, Bool, Nat>, x: Bool): Nat = x + x",
                "ambiguous lexical context")
            reject("a: Addition<Bool, Bool, Bool>, x: Bool): Bool = x + x", "missing lexical context")
            val consumer = """
                package customer
                import operations.Scales
                public fun scale(context s: Scales, x: Bool): Nat = 2 * x
            """.trimIndent()
            client.writeText(consumer)
            val hidden = assertFailsWith<LogicDiagnostic> { check() }
            assertContains(hidden.message.orEmpty(), "no applicable declaration for '*'")
            for (imports in listOf("operations.*", "operations.Mul as Product", "operations.Mul.times as act")) {
                client.writeText(consumer.replace("package customer", "package customer\nimport $imports"))
                check().program("customer.scale").prepare()
            }
        }
    }

    @Test fun customFieldsUseFileLocalSyntaxAndAmbiguousProtocolsRequireExplicitSelection() {
        val file = source("choice/Use.lymx", "")
        val text = """
            package choice
            public interface First<A: Type> { operator("⋆", infixr, 70) fun left(x: A, y: A): A }
            public interface Second<A: Type> { operator("⋆", infixr, 70) fun right(x: A, y: A): A }
            public theorem group<A: Type>(context f: First<A>, x: A, y: A, z: A):
                x ⋆ y ⋆ z == f.left(x, f.left(y, z)) by proof { @exact(refl) }
            public fun choose(context f: First<Nat>, context s: Second<Nat>, x: Nat, y: Nat): Nat = f.left(x, y)
        """.trimIndent()
        clientSession().use { compiler ->
            file.writeText(text)
            compiler.check(listOf(file), roots).program("choice.choose").prepare()
            file.writeText(text.replace(" = f.left(x, y)", " = x ⋆ y"))
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), roots) }
            assertContains(failure.message.orEmpty(), "ambiguous")
            file.writeText(text + """

                public interface Mixed<A: Type> {
                    context val first: First<A>
                    operator("⋆", infixr, 70) fun mix(x: A, y: A): A
                    theorem comm(x: A, y: A): x ⋆ y == y ⋆ x
                }
            """.trimIndent())
            val ambiguousLaw = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), roots) }
            assertContains(ambiguousLaw.message.orEmpty(), "ambiguous")
        }
    }

    @Test fun anOrderedCallProjectsTheSelectedFunctionAndConsumesBothReplies() {
        val file = source("ordered/Use.lym", """
            package ordered
            public interface Add<A: Type, out R: Type> { operator("+") fun combine(x: A, y: A): R }
            private fun obtain(x: Nat): Nat #nothrow { return x }
            public fun run(n: Nat): Nat #nothrow {
                val a: Add<Nat, Nat> = Add.mk({ x, y -> Nat.Succ(y) })
                return withContext(a) { obtain(n) + obtain(n) }
            }
        """)
        val compiled = compileClient(file)
        assertNotNull(compiled.effectExecutionEntry("ordered.run"))
    }

    @Test fun aRehashedLibraryCannotCallANonFunctionOrBypassComparisonReflection() {
        val provider = source("ops/Add.lymx", """
            package ops
            public interface Add<A: Type> {
                val zero: A
                operator("-") fun negate(x: A): A
                operator("+") fun plus(x: A, y: A): A
            }
        """)
        val published = root.resolve("ops.lymlib")
        val publication = clientSession().use { it.publishInterface(listOf(provider), roots, published, "ops") }
        Files.delete(provider)
        val contents = PublishedLogicLibrary.read(LogicLibraryInput(published, publication.sha256)).contents
        val original = contents.modules.getValue("ops")
        val pkg = original.packages.getValue("ops")
        val file = pkg.files.single()
        val client = source("use/Check.lymx", "package use\nimport ops.*")
        for ((target, operator) in listOf("zero" to "plus", "negate" to "plus", "plus" to "valueEquals", "plus" to "and")) {
            val declarations = file.declarations.map { group -> group.map { symbol ->
                if (symbol.name == LName("ops.Add.$target")) symbol.copy(operatorName = operator) else symbol
            } }
            val changed = pkg.copy(files = listOf(file.copy(declarations = declarations)))
            val module = original.copy(packages = mapOf("ops" to changed))
            val library = root.resolve("changed.lymlib")
            Files.write(library, LogicLibraryCodec.encode(contents.copy(modules = mapOf("ops" to module))))
            val input = LogicLibraryInput(library, ArtifactIdentity.file(library).hex)
            val failure = assertFailsWith<LogicInputError>("$target $operator") {
                CompilationSession(listOf(input)).use { it.check(listOf(client), roots) }
            }
            assertContains(failure.message.orEmpty(), "invalid operator projection")
        }
    }

    @Test fun fieldsCannotBypassReflectionOrDeclareAnExtraParameterList() {
        val file = source("ops/Reject.lymx", "")
        clientSession().use { compiler ->
            fun reject(method: String, reason: String) {
                file.writeText("package ops\npublic interface Bad<A: Type> { $method }")
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), roots) }
                assertContains(failure.message.orEmpty(), reason)
            }
            reject("operator(\"<=\") fun compare(x: A, y: A): Bool", "checked #ensures")
            reject("operator(\"+\") fun plus<B: Type>(x: A, y: B): A", "without method type parameters")
            reject("operator(\"&&\") fun both(x: Bool, y: Bool): Bool", "logical expression")
            reject("operator(\"+\") fun plus(x: A, y: A): A = x", "must declare checked members")
        }
    }
}
