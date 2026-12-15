package lymc.backend.jvm

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.elab.LogicDiagnostic
import lymc.erasure.lowerEffectToMir
import lymc.toolchain.CompilationSession
import lymc.toolchain.LogicLibraryInput
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class SuperMethodJvmTest {
    @TempDir lateinit var root: Path

    @Test fun superclassGettersReadTheLiveReceiverAndApplyTheReturnedCallback() {
        val file = root.resolve("demo").createDirectories().resolve("Getter.lym")
        file.writeText("""
            package demo
            import lym.core.*
            public type Next = fun(): Nat #nothrow
            public fun makeNext(): Next #nothrow #modifies {} = { -> 7 }
            public open class Base(var count: Size) {
                public val size: Size get() #nothrow #reads {this} = this.count
                public val next: Next get() #nothrow = makeNext()
            }
            public class Child(start: Size): Base(start) {
                public fun read(): Nat #nothrow = if (super.size == 0) 0 else super.next()
            }
            public fun entry(): Pair<Nat,Nat> #nothrow {
                val child = Child(0)
                val first = child.read()
                val base: Base = child
                base.count = 1
                return (first, child.read())
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("demo.entry"))
        val output = root.resolve("getter.jar")
        generateJvmFixture(CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))).compile().writeJar(output)
        withJvmFixture(output) { assertEquals("(0, 7)", it.display()) }
    }

    @Test fun superRunsTheLexicalImplementationOnTheOriginalReceiver() {
        val file = root.resolve("demo").createDirectories().resolve("Counter.lym")
        file.writeText("""
            package demo
            public open class Base(var value: Nat) {
                public open fun bump(): Nat #nothrow {
                    this.value = Nat.Succ(this.value)
                    return this.value
                }
                public fun current(): Nat #nothrow = this.value
            }
            public open class Middle(start: Nat): Base(start) {
                public open override fun bump(): Nat #nothrow = Nat.Succ(super.bump())
            }
            public class Child(start: Nat): Middle(start) {
                public override fun bump(): Nat #nothrow {
                    val first = super.bump()
                    return Nat.Succ(first)
                }
                public fun read(): Nat #nothrow = super.current()
            }
            public fun entry(): Pair<Nat,Nat> #nothrow {
                val child = Child(4)
                val receiver: Base = child
                val result = receiver.bump()
                return (result, child.read())
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("demo.entry"))
        val output = root.resolve("super.jar")
        generateJvmFixture(CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))).compile().writeJar(output)
        withJvmFixture(output) { assertEquals("(7, 5)", it.display()) }
    }

    @Test fun superCanBeRegisteredFromAnOrdinaryMethod() {
        val file = root.resolve("demo").createDirectories().resolve("Call.lym")
        file.writeText("""
            package demo
            public open class First(val value: Nat) {
                public open fun read(): Nat #nothrow = this.value
            }
            public class Second(n: Nat): First(n) {
                public fun original(): Nat #nothrow = super.read()
            }
            public fun entry(): Nat #nothrow {
                val receiver = Second(7)
                return receiver.original()
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        compilation.effectRun("demo.entry")
    }

    @Test fun superUsesThePublishedResultAndAccessContract() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("api").createDirectories().resolve("Store.lym")
        provider.writeText("""
            package api
            public open class Store(var current: Nat) {
                public open fun store(next: Nat): Nat #terminating #nothrow #reads {} #modifies {this.current}
                    #ensures {result == next} {
                    this.current = next
                    return next
                }
            }
        """.trimIndent())
        val archive = root.resolve("store.lymi")
        val input = CompilationSession().use { session ->
            LogicLibraryInput(archive, session.publishInterface(listOf(provider), listOf(providerRoot), archive).sha256)
        }
        val consumerRoot = root.resolve("consumer")
        val consumer = consumerRoot.resolve("use").createDirectories().resolve("Child.lym")
        val source = """
            package use
            import api.Store
            public class Child(start: Nat): Store(start) {
                public override fun store(next: Nat): Nat #terminating #nothrow #reads {} #modifies {this.current}
                    #ensures {result == next} = super.store(next)
            }
        """.trimIndent()
        CompilationSession(listOf(input)).use { session ->
            consumer.writeText(source)
            session.check(listOf(consumer), listOf(consumerRoot))
            consumer.writeText(source.replace("#modifies {this.current}", "#modifies {}"))
            val missing = assertFailsWith<LogicDiagnostic> { session.check(listOf(consumer), listOf(consumerRoot)) }
            assertContains(missing.message.orEmpty(), "call to 'api.Store.store': callee #modifies is not contained in the caller's entry #modifies range")
        }
    }

    @Test fun superRequiresTheActualParentContractAndAnInheritedMethod() {
        val file = root.resolve("demo").createDirectories().resolve("Slot.lym")
        val source = """
            package demo
            universe u
            public open class Slot<A: Type u>(val acceptedValue: A) {
                public fun original(n: Nat): Nat #total = n
                public open fun mine(other: A): A #nothrow
                    #requires static { other == this.acceptedValue } = other
                public open fun keep(left: A, right: A): A #nothrow
                    #requires static { left == right } = left
            }
            public class Child(initial: Nat): Slot<Nat>(initial) {
                public fun unchanged(n: Nat): Nat #total = super.original(n)
                public fun mineChecked(): Nat #nothrow = super.mine(this.acceptedValue)
                public fun accepted(n: Nat): Nat #nothrow = super.keep(n, n)
            }
        """.trimIndent()
        CompilationSession().use { session ->
            fun checkSource(text: String) {
                file.writeText(text)
                session.check(listOf(file), listOf(root))
            }
            checkSource(source)
            val bad = assertFailsWith<LogicDiagnostic> { checkSource(source.replace("keep(n, n)", "keep(n, 0)")) }
            assertContains(bad.message.orEmpty(), "missing static evidence for precondition")
            val receiver = assertFailsWith<LogicDiagnostic> { checkSource(source.replace("mine(this.acceptedValue)", "mine(0)")) }
            assertContains(receiver.message.orEmpty(), "missing static evidence for precondition")
            val missing = assertFailsWith<LogicDiagnostic> { checkSource(source.replace("super.keep(n, n)", "super.accepted(n)")) }
            assertContains(missing.message.orEmpty(), "no visible superclass method")
        }
    }
}
