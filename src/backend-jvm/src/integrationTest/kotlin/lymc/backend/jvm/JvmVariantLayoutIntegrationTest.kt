package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.validation.CheckedJvmReturn
import lymc.elab.LogicDiagnostic
import lymc.erasure.lowerEffectToMir
import lymc.erasure.lowerToMir
import lymc.mir.MirValue
import lymc.runtime.LymExecutionError
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import lymc.translation.validation.CheckedMir
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class JvmVariantLayoutIntegrationTest {
    @TempDir lateinit var directory: Path

    @Test fun nestedCallableRecordsShareStorageAcrossUniformValueParameters() {
        val providerRoot = directory.resolve("provider")
        val provider = providerRoot.resolve("routes").createDirectories().resolve("Route.lym")
        provider.writeText("""
            package routes
            import lym.core.*

            public inductive class Box<A: Type,B: Type>(apply: A -> B): Type

            public inductive class Event<A: Type,n: Nat,B: Type>: Type {
                case finish(value: B): Event<A,n,B>
                case send(x: A,next: Box<A,B>): Event<A,n,B>
            }

            public fun drive<A: Type,n: Nat,B: Type>(p: Event<A,n,B>): B #nothrow #terminating =
                when (p) {
                    case Event.finish(value) => value
                    case Event.send(x,next) => { val f = next.apply; f(x) }
                }

            public fun route<A: Type,n: Nat,B: Type>(x: A, f: A -> B): Event<A,n,B> #total =
                Event.send<A,n,B>(x,Box<A,B>(f))
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, directory.resolve("routes.jar"),
            listOf("routes.drive", "routes.route"))
        Files.delete(provider)
        val clientRoot = directory.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Entry.lym")
        val program = """
            package use
            import lym.core.*
            import routes.*
            public fun test(x: Nat): List<Nat> #nothrow #terminating {
                val p = route<Nat,3,Bool>(x,{ _ -> true })
                val q = route<Bool,0,Nat>(true,{ b -> if (b) Nat.Succ(x) else 0 })
                return [if (drive(p)) 2 else 1,drive(q),drive(Event.finish<Nat,1,Nat>(x))]
            }
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { compiler ->
            client.writeText(program)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            client.writeText(program.replace("val p = route", "val p: Event<Nat,4,Bool> = route"))
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(failure.message.orEmpty(), "type mismatch")
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.test"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = directory.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("[2, 43, 42]", it.display(42)) }
    }

    @Test fun anIndexedResultStoresAnotherFamilyAtTheConstructorIndex() {
        val source = directory.resolve("Pop.lymx")
        val program = """
            import lym.core.*
            import lym.core.Nat.Succ
            private inductive class V<A: Type,n: Nat>: Type {
                case start: V<A,0>
                case push<m: Nat>(x: A, rest: V<A,m>): V<A,Succ(m)>
            }

            private inductive class Pop<A: Type,h: Nat>: Type {
                case empty: Pop<A,0>
                case some<n: Nat>(x: A, tail: V<A,n>): Pop<A,Succ(n)>
            }

            private fun uncons<A: Type,n: Nat>(v: V<A,n>): Pop<A,n> #transparent = when (v) {
                case V.start => Pop.empty<A>
                case V.push(m,x,t) => Pop.some<A,m>(x,t)
            }

            private fun read<A: Type,n: Nat>(result: Pop<A,n>, d: A): A = when (result) {
                case Pop.empty => d
                case Pop.some(m,x,tail) => when (tail) {
                    case V.start => x
                    case V.push(k,y,t) => y
                }
            }

            public fun route<A: Type>(a: A,b: A,fallback: A): A {
                val small = V.push<A,0>(b,V.start<A>)
                val large = V.push<A,1>(a,small)
                return read(uncons(large),fallback)
            }

            public fun test(x: Nat): List<Nat> {
                val first = read(uncons(V.start<Nat>),0)
                val next = read(uncons(V.push<Nat,0>(1,V.start<Nat>)),0)
                val last = route<Nat>(0,x,2)
                val flag = route<Bool>(false,true,false)
                return [first,next,last,if (flag) 3 else 4]
            }
        """.trimIndent()
        val entry = CompilationSession().use { session ->
            source.writeText(program)
            val checked = session.check(listOf(source)).program("test").prepare()
            // The common carrier does not allow an inhabitant of a different index.
            source.writeText(program.replace("Pop.some<A,m>(x,t)", "Pop.some<A,m>(x,V.push<A,m>(x,t))"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(source)) }
            assertContains(failure.message.orEmpty(), "type mismatch")
            checked
        }
        val jar = directory.resolve("pop.jar")
        generateJvmFixture(CheckedMir.verifyErasure(entry, lowerToMir(entry))).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("[0, 1, 42, 3]", it.display(42)) }
    }

    @Test fun defaultDecisionsUseTheCheckedOperandsAndKeepSourceEvaluationOrder() {
        val source = directory.resolve("Defaults.lymx")
        source.writeText("""
            package guard
            import lym.core.*
            import lym.logic.Decidable

            public fun byEquality(left: Bool, right: Bool): Nat = if (Eq<Bool>(left)(right)) 9 else 4

            public fun accepted(first: Size, second: Size): Prop = True
            @decisionFor(accepted)
            private fun decideAccepted(first: Size, second: Size): Decidable<accepted(first, second)> =
                Decidable.isTrue<accepted(first, second)>(True.intro)

            public fun strict(left: Nat, right: Nat): Nat =
                if (accepted(second = Size(right), first = Size(left))) 9 else 4
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source)) }

        val equality = compilation.program("guard.byEquality").prepare()
        val equalityMir = lowerToMir(equality)
        val selection = assertIs<MirValue.Match>(equalityMir.functions.first().returnExpression)
        val call = assertIs<MirValue.Call>(selection.subject)
        assertEquals("lym.logic.bool.boolDecidableEq", equalityMir.functions[call.target].name)
        assertEquals(listOf(MirValue.Parameter(0), MirValue.Parameter(1)), call.arguments)
        val equalityJar = directory.resolve("equality.jar")
        generateJvmFixture(CheckedMir.verifyErasure(equality, equalityMir)).compile().writeJar(equalityJar)
        withJvmFixture(equalityJar) { executable ->
            assertEquals("9", executable.display(true, true))
            assertEquals("4", executable.display(true, false))
        }

        val strict = compilation.program("guard.strict").prepare()
        val strictMir = lowerToMir(strict)
        val right = assertIs<MirValue.Let>(strictMir.functions.first().returnExpression)
        val left = assertIs<MirValue.Let>(right.body)
        assertEquals(listOf(MirValue.Parameter(1)), assertIs<MirValue.ConstructRecord>(right.initializer).fields)
        assertEquals(listOf(MirValue.Parameter(0)), assertIs<MirValue.ConstructRecord>(left.initializer).fields)
        val strictCall = assertIs<MirValue.Call>(assertIs<MirValue.Match>(left.body).subject)
        assertEquals("decideAccepted", strictMir.functions[strictCall.target].name.substringAfterLast('.'))
        assertEquals(listOf(MirValue.Local(1), MirValue.Local(0)), strictCall.arguments)
        val strictJar = directory.resolve("strict.jar")
        generateJvmFixture(CheckedMir.verifyErasure(strict, strictMir)).compile().writeJar(strictJar)
        withJvmFixture(strictJar) { executable ->
            assertEquals("9", executable.display(1, 2))
            assertFailsWith<LymExecutionError> { executable.display(1, 2147483648L) }
        }
    }

    @Test fun lexicalPropositionConditionsKeepOneDecisionAndBothBranchProofs() {
        val source = directory.resolve("Lexical.lymx")
        source.writeText("""
            import lym.core.*
            import lym.logic.Decidable
            import lym.logic.Not

            private fun choose(left: Bool, right: Bool, context choice: Decidable<Eq<Bool>(left, right)>): Nat #transparent =
                if (Eq<Bool>(left, right)) {
                    check { left == right } by proof { @assumption() }
                    9
                } else {
                    check { Not<left == right> } by proof { @assumption() }
                    4
                }
            public fun entry(left: Bool, right: Bool): Nat = choose(left, right, boolDecidableEq(left, right))
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source)) }
        val entry = compilation.program("entry").prepare()
        val mir = lowerToMir(entry)
        val supplied = assertIs<MirValue.Call>(mir.functions.first().returnExpression)
        val decision = assertIs<MirValue.Call>(supplied.arguments[2])
        assertEquals("lym.logic.bool.boolDecidableEq", mir.functions[decision.target].name)
        assertEquals(1, supplied.arguments.count { it is MirValue.Call })
        val selection = assertIs<MirValue.Match>(mir.functions[supplied.target].returnExpression)
        assertEquals(MirValue.Parameter(2), selection.subject)
        assertEquals(listOf(0, 0), selection.cases.map { it.constructor.fields.size })

        val application = generateJvmFixture(CheckedMir.verifyErasure(entry, mir))
        val archive = directory.resolve("lexical.jar")
        application.compile().writeJar(archive)
        withJvmFixture(archive) { executable ->
            for ((right, expected) in listOf(true to 9, false to 4)) {
                assertEquals(expected.toBigInteger(), executable.call(true, right))
            }
        }
    }

    @Test fun explicitPreludeDecisionsEraseProofsAndSelectTheCheckedBranch() {
        val source = directory.resolve("Decision.lymx")
        source.writeText("""
            import lym.core.*
            import lym.logic.Decidable
            import lym.logic.Not

            public fun pick(left: Bool, right: Bool): Nat = when (boolDecidableEq(left, right)) {
                case Decidable.isTrue(equal) => {
                    check { left == right } by proof { @exact(equal) }
                    9
                }
                case Decidable.isFalse(different) => {
                    check { Not<left == right> } by proof { @exact(different) }
                    4
                }
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source)) }
        val entry = compilation.program("pick").prepare()
        val application = generateJvmFixture(CheckedMir.verifyErasure(entry, lowerToMir(entry)))
        val jvm = (application.checked as CheckedJvmReturn)
        val method = jvm.target.functions.first()
        val native = assertIs<JvmValue.BooleanMatch>(method.returnExpression)
        val decision = assertIs<JvmValue.Call>(native.subject).method
        assertEquals(JvmValueType.Scalar.BOOLEAN, jvm.target.functions.single { it.method == decision }.result)
        val exchanged = native.copy(whenTrue = native.whenFalse, whenFalse = native.whenTrue)
        val changed = method.withReturnExpression(exchanged)
        val candidate = JvmProgram(listOf(changed) + jvm.target.functions.drop(1), jvm.target.externals)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmReturn.verify(jvm.input, candidate, jvm.config)
        }.message.orEmpty(), "changes a natural literal")

        val archive = directory.resolve("decision.jar")
        application.compile().writeJar(archive)
        withJvmFixture(archive) { executable ->
            assertEquals("9", executable.display(true, true))
            assertEquals("4", executable.display(true, false))
        }
    }
}
