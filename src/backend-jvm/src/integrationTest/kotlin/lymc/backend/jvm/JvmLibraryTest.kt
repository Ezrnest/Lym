package lymc.backend.jvm

import java.lang.reflect.InvocationTargetException
import java.lang.reflect.Modifier
import java.lang.reflect.Proxy
import java.math.BigInteger
import java.net.URLClassLoader
import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarFile
import lymc.backend.jvm.abi.providerNominalClassEntry
import lymc.backend.jvm.application.JvmLibraryInput
import lymc.backend.jvm.application.JvmLinkInput
import lymc.backend.jvm.application.LibrarySnapshot
import lymc.backend.jvm.application.defaultJvmTarget
import lymc.backend.jvm.application.publishJvmInterfaceLibrary
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.lowering.lowerJvmCommandResult
import lymc.compiler.backend.KotlinBackendException
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.type
import lymc.erasure.lowerEffectLibraryToMir
import lymc.erasure.lowerEffectToMir
import lymc.erasure.lowerLibraryToMir
import lymc.erasure.lowerToMir
import lymc.installation.CheckedExecutable
import lymc.installation.CheckedExternalEffectTarget
import lymc.installation.CheckedModule
import lymc.installation.RuntimeDataType
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.launcher.JVM_LINKED_LIBRARY_COUNT
import lymc.launcher.JVM_METADATA_FILE
import lymc.launcher.JVM_TARGET_LIBRARY
import lymc.launcher.linkedJvmResources
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirCallable
import lymc.mir.MirEffectBlock
import lymc.mir.MirEffectInstruction
import lymc.mir.MirEffectType
import lymc.mir.MirFunction
import lymc.mir.MirProgram
import lymc.mir.MirNominalLayout
import lymc.mir.MirNominalType
import lymc.mir.MirParentConstructor
import lymc.mir.MirTypeParameter
import lymc.mir.MirValue
import lymc.runtime.LymExecutionError
import lymc.sir.EffectCore
import lymc.sir.RuntimeGuardCallee
import lymc.sir.SirEffectTerminator
import lymc.sir.SirFieldPost
import lymc.sir.SirHeapPost
import lymc.sir.SirValue
import lymc.sir.effectTerminators
import lymc.testing.testResource
import lymc.toolchain.CompilationSession
import lymc.toolchain.LogicLibraryInput
import lymc.toolchain.ModuleCheckWork
import lymc.translation.validation.CheckedEffectMir
import lymc.translation.validation.CheckedExecutableMir
import lymc.translation.validation.CheckedMir
import org.jetbrains.org.objectweb.asm.ClassReader
import org.jetbrains.org.objectweb.asm.ClassVisitor
import org.jetbrains.org.objectweb.asm.FieldVisitor
import org.jetbrains.org.objectweb.asm.MethodVisitor
import org.jetbrains.org.objectweb.asm.Opcodes
import org.jetbrains.org.objectweb.asm.Type
import org.jetbrains.org.objectweb.asm.tree.ClassNode
import org.jetbrains.org.objectweb.asm.tree.MethodInsnNode
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class JvmLibraryTest {
    @TempDir lateinit var root: Path

    private fun JarFile.assertVariantClasses(owner: String, vararg cases: String) {
        val expected = listOf("$owner.class") + cases.map { "$owner\$$it.class" }
        val carriers = entries().asSequence().map { it.name }.filter { it.startsWith(owner) && it.endsWith(".class") }
        assertEquals(expected.sorted(), carriers.sorted().toList())
    }

    private fun ClassLoader.exportedMethod(entry: Map<String, String>) =
        loadClass(entry.getValue("owner")).declaredMethods.single {
            Modifier.isPublic(it.modifiers) && Modifier.isStatic(it.modifiers) &&
                it.name == entry.getValue("method") && Type.getMethodDescriptor(it) == entry.getValue("descriptor")
        }

    @Test fun invokesTheActualCallbackReturnedByASourceFreeFactory() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("factories")).resolve("Cell.lym")
        Files.writeString(provider, """
            package factories
            import lym.core.*
            public class Cell(var value: Nat)
            public fun make(cell: Cell): (fun(n: Nat): Nat #nothrow) #nothrow =
                { n: Nat -> { val previous = cell.value; cell.value = n; previous } }
        """.trimIndent())
        val (logic, library, functions) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("factories.jar"), listOf("factories.make"))
        val make = functions["factories.make"]
        Files.delete(provider)
        val factory = LibrarySnapshot.read(library).exports.getValue(make)
        URLClassLoader(arrayOf(library.file.toUri().toURL()), javaClass.classLoader).use { loader ->
            val method = loader.exportedMethod(factory)
            val constructor = method.parameterTypes.single().getConstructor(BigInteger::class.java)
            val actual = constructor.newInstance(BigInteger.TEN)
            val closure = method.invoke(null, actual)
            val capture = closure.javaClass.declaredFields.single { !Modifier.isStatic(it.modifiers) }
            capture.isAccessible = true
            assertSame(actual, capture.get(closure))
        }

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Main.lym")
        Files.writeString(client, """
            package use
            import lym.core.*
            import factories.Cell
            import factories.make
            private class Slot(var action: fun(n: Nat): Nat #nothrow)
            public fun main(): Pair<Pair<Pair<Nat,Nat>,Pair<Nat,Nat>>,Pair<Nat,Pair<Nat,Nat>>> #nothrow {
                val left = Cell(10)
                val right = Cell(20)
                val first = make(left)
                val second = make(right)
                val alias = first
                val direct = alias(30)
                val holder = Slot(first)
                val saved = holder.action
                holder.action = second
                val reached = holder.action(40)
                val beforeSaved = ((direct,reached),(left.value,right.value))
                val oldValue = saved(50)
                return (beforeSaved,(oldValue,(left.value,right.value)))
            }
        """.trimIndent())
        val detached = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val target = assertNotNull(detached.effectExecutionEntry("use.main"))
        val linked = root.resolve("linked.jar")
        generateJvmFixture(CheckedEffectMir.verifyErasure(target, lowerEffectToMir(target)), listOf(library), detached.libraryOrigins)
            .compile().writeJar(linked)
        withJvmFixture(linked) { assertEquals("(((10, 20), (30, 40)), (30, (50, 40)))", it.display()) }
    }

    @Test fun aPublishedMutableCallableFieldReturnsTheInstanceSelectedBeforeReplacement() {
        val providerRoot = root.resolve("provider")
        val source = Files.createDirectories(providerRoot.resolve("storage")).resolve("Cell.lym")
        Files.writeString(source, """
            package storage
            public class Slot(var action: fun(n: Nat): Nat #nothrow)
            private fun identity(n: Nat): Nat #nothrow = n
            private fun successor(n: Nat): Nat #nothrow = Nat.Succ(n)
            public fun make(): Slot #nothrow = Slot(identity)
            public fun replace(s: Slot): Unit #nothrow { s.action = successor }
        """.trimIndent())
        val providerInterface = root.resolve("storage.lymi")
        val providerJar = root.resolve("storage.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(source), listOf(providerRoot), providerInterface) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots, classes), classes)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, providerJar, logicOrigins = selected.libraryOrigins)
            }
        }
        Files.delete(source)
        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Capture.lym")
        Files.writeString(client, """
            package use
            import storage.*
            public fun select(early: Bool): (fun(n: Nat): Nat #nothrow) #nothrow {
                val slot = make()
                val before = slot.action
                replace(slot)
                if (early) { return before }
                return slot.action
            }
        """.trimIndent())
        val clientJar = root.resolve("client.jar")
        val (_, clientDigest) = CompilationSession(listOf(LogicLibraryInput(providerInterface, logic))).use { compiler ->
            compiler.publishExecutables(listOf(client), listOf(clientRoot), root.resolve("client.lymi")) { selected ->
                val roots = selected.programs.values.toList()
                val lowered = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots))
                publishJvmInterfaceLibrary(lowered, selected.logicSha256, clientJar, listOf(JvmLibraryInput(providerJar, jvm)), selected.libraryOrigins)
            }
        }
        val exports = LibrarySnapshot.read(JvmLibraryInput(clientJar, clientDigest)).exports
        val entry = exports.getValue(FixtureFunctions(exports.keys)["use.select"])
        URLClassLoader(arrayOf(clientJar.toUri().toURL(), providerJar.toUri().toURL()), javaClass.classLoader).use { loader ->
            val select = loader.exportedMethod(entry)
            val apply = select.returnType.declaredMethods.single { it.parameterCount == 1 }
            val n = BigInteger.valueOf(17)
            assertEquals(n, apply.invoke(select.invoke(null, true), n))
            assertEquals(n + BigInteger.ONE, apply.invoke(select.invoke(null, false), n))
        }
    }

    @Test fun directAndBoundCallsUseTheSamePublishedContract() {
        val providerRoot = root.resolve("provider")
        val source = Files.createDirectories(providerRoot.resolve("contracts")).resolve("Cell.lym")
        Files.writeString(source, """
            package contracts
            import lym.logic.Decidable
            import lym.logic.bool.boolDecidableEq

            public fun allowed(ready: Bool, expected: Bool): Prop #total #transparent = ready == expected

            @decisionFor(allowed)
            public fun decideAllowed(ready: Bool, expected: Bool): Decidable<allowed(ready, expected)> #total =
                boolDecidableEq(ready, expected)

            public class Cell(var value: Nat) {
                public fun update(next: Nat, issue: RuntimeException, abort: Bool, ready: Bool, expected: Bool): Nat
                    #requires static { next == next } #requires { allowed(ready, expected) }
                    #reads {} #modifies {this.value} #ensures { this.value == result } {
                    this.value = next
                    if (abort) { throw issue }
                    return next
                }
            }
            public fun read(cell: Cell): Nat #nothrow = cell.value
        """.trimIndent())
        val archive = root.resolve("contracts.lymlib")
        val jar = root.resolve("contracts.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(source), listOf(providerRoot), archive) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots, classes), classes)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, jar, logicOrigins = selected.libraryOrigins)
            }
        }
        val readName = FixtureFunctions(source)["contracts.read"]
        Files.delete(source)
        val library = JvmLibraryInput(jar, jvm)
        val providerExports = LibrarySnapshot.read(library).exports

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Calls.lym")
        val wrappers = listOf("direct", "bound")
        Files.writeString(client, "package use\nimport contracts.Cell\n" + wrappers.joinToString("\n") { name ->
            val body = if (name == "direct") "return cell.update(next, issue, abort, ready, expected)" else """
                val callback = cell.update
                val saved = callback
                return saved(next, issue, abort, ready, expected)
            """.trimIndent()
            """
                public fun $name(cell: Cell, next: Nat, issue: RuntimeException, abort: Bool, ready: Bool, expected: Bool): Nat
                    #reads {} #modifies {cell.value} #ensures { cell.value == result } {
                    $body
                }
            """.trimIndent()
        })
        val clientNames = FixtureFunctions(client)
        val clientJar = root.resolve("client.jar")
        val (_, clientJvm) = CompilationSession(listOf(LogicLibraryInput(archive, logic))).use { publisher ->
            publisher.publishExecutables(listOf(client), listOf(clientRoot), root.resolve("client.lymlib")) { selected ->
                val roots = selected.programs.values.toList()
                val contracts = roots.map { program ->
                    val entry = assertIs<CheckedExecutable.Effect>(program).entry
                    val sites = effectTerminators(entry.sir.blocks).toList()
                    val target = LName("contracts.Cell.update")
                    val guard = sites.filterIsInstance<SirEffectTerminator.Decide>().mapNotNull { it.runtimeGuard }.single()
                    assertEquals(target, assertIs<RuntimeGuardCallee.Effect>(guard.target).instance.target)
                    val invocation = if (entry.sir.name == LName(clientNames["use.direct"])) {
                        sites.filterIsInstance<SirEffectTerminator.Invoke>().single()
                    } else {
                        sites.filterIsInstance<SirEffectTerminator.InvokeBound>().single()
                    }
                    assertEquals(target, invocation.target)
                    val installed = assertNotNull(entry.invocationOf(invocation)).target
                    assertIs<CheckedExternalEffectTarget>(installed).sourceInterface.contract
                }
                assertEquals(2, contracts.size)
                assertSame(contracts.first(), contracts.last())
                assertEquals(listOf(true, false), contracts.first().signature.requirements.map { it.isStatic })
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots))
                publishJvmInterfaceLibrary(checked, selected.logicSha256, clientJar, listOf(library), selected.libraryOrigins)
            }
        }
        val decision = providerExports.getValue("contracts.decideAllowed")
        val decisionCall = Triple(decision.getValue("owner").replace('.', '/'), decision.getValue("method"), decision.getValue("descriptor"))
        JarFile(clientJar.toFile()).use { compiled ->
            val calls = compiled.entries().asSequence().filter { it.name.endsWith(".class") }.flatMap { item ->
                staticCalls(compiled.getInputStream(item).use { it.readBytes() }).asSequence()
            }
            assertEquals(2, calls.count { it == decisionCall })
        }

        val clientExports = LibrarySnapshot.read(JvmLibraryInput(clientJar, clientJvm)).exports
        URLClassLoader(arrayOf(clientJar.toUri().toURL(), jar.toUri().toURL()), javaClass.classLoader).use { loader ->
            val read = loader.exportedMethod(providerExports.getValue(readName))
            val cell = read.parameterTypes.single().getConstructor(BigInteger::class.java)
            for (name in wrappers) {
                val call = loader.exportedMethod(clientExports.getValue(clientNames["use.$name"]))
                val issue = call.parameterTypes[2].getConstructor(String::class.java).newInstance("write failed")
                val receiver = cell.newInstance(BigInteger.ONE)
                assertEquals(BigInteger.TWO, call.invoke(null, receiver, BigInteger.TWO, issue, false, true, true))
                assertEquals(BigInteger.TWO, read.invoke(null, receiver))

                val thrown = assertFailsWith<InvocationTargetException> {
                    call.invoke(null, receiver, BigInteger.TEN, issue, true, true, true)
                }
                assertSame(issue, thrown.cause)
                assertEquals(BigInteger.TEN, read.invoke(null, receiver))

                val rejected = assertFailsWith<InvocationTargetException> {
                    call.invoke(null, receiver, BigInteger.ZERO, issue, true, false, true)
                }
                assertEquals("Failed requirement", rejected.cause?.message)
                assertEquals(BigInteger.TEN, read.invoke(null, receiver))
            }
        }
    }

    @Test fun capturesTheEvaluatedPrefixOfANamedPureFunction() {
        val source = root.resolve("Partial.lym")
        Files.writeString(source, """
            package prefix
            import lym.math.nat.plus

            private fun choose<A: Type>(first: A, second: A)(useFirst: Bool): A #total =
                if (useFirst) first else second

            public fun entry(value: Nat): Pair<Nat, Nat> #total {
                val bound: Bool -> Nat = choose(plus(value, 3), plus(value, 9))
                return (bound(true), bound(false))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source)) }
        val entry = assertIs<CheckedExecutable.Pure>(compilation.executable("prefix.entry")).entry
        val candidate = lowerToMir(entry)
        val binding = assertIs<MirValue.Let>(candidate.functions[candidate.roots.single()].returnExpression)
        val prefix = assertIs<MirValue.Call>(binding.initializer)
        assertIs<MirValue.Lambda>(candidate.functions[prefix.target].returnExpression)
        assertEquals(2, prefix.arguments.size)
        val checked = CheckedMir.verifyErasure(entry, candidate)
        val jar = root.resolve("partial.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        assertNoReachableClosures(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(7, 13)", executable.display(4))
        }
    }

    @Test fun linksDifferentEffectCallInstancesToOneErasedEntry() {
        val selectorRoot = root.resolve("selector")
        val selector = Files.createDirectories(selectorRoot.resolve("selection")).resolve("Select.lym")
        Files.writeString(selector, """
            package selection
            public fun second<X: Type, Y: Type>(first: X, value: Y): Y #total = value
        """.trimIndent())
        val selectorArchive = root.resolve("selector.lymlib")
        val selectorJar = root.resolve("selector.jar")
        val (selectorLogic, selectorJvm) = CompilationSession().use { session ->
            session.publishExecutables(listOf(selector), listOf(selectorRoot), selectorArchive) { selected ->
                val roots = selected.programs.values.toList()
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots))
                publishJvmInterfaceLibrary(checked, selected.logicSha256, selectorJar)
            }
        }
        val second = FixtureFunctions(selector)["selection.second"]
        Files.delete(selector)
        val selectorInterface = LogicLibraryInput(selectorArchive, selectorLogic)
        val selectorLibrary = JvmLibraryInput(selectorJar, selectorJvm)

        val source = Files.createDirectories(root.resolve("provider/api")).resolve("Worker.lym")
        Files.writeString(source, """
            package api
            import lym.logic.bool.boolDecidableEq
            import selection.second
            public class Counter(var value: Nat)
            public fun keepAndSet<A: Type, B: Type>(
                cell: Counter, preparation: Unit, value: A, mirror: A, witness: B, next: Nat, ready: Bool, expected: Bool
            ): A
                #nothrow #requires static { value == mirror } #requires { ready == expected }
                #reads {} #modifies {cell.value} {
                val marker = second<Bool, Nat>(ready, next)
                cell.value = marker
                return second<B, A>(witness, value)
            }
        """.trimIndent())
        val library = root.resolve("provider.jar")
        val archive = root.resolve("provider.lymlib")
        val (logic, jvm) = CompilationSession(listOf(selectorInterface)).use { session ->
            session.publishExecutables(listOf(source), listOf(root.resolve("provider")), archive) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val effect = assertIs<CheckedExecutable.Effect>(roots.single()).entry
                assertNull(effect.callbackLayout)
                assertContains(assertFailsWith<IllegalArgumentException> { lowerEffectToMir(effect) }.message.orEmpty(),
                    "application entry needs a checked type instantiation")
                val candidate = lowerLibraryToMir(roots, classes)
                assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(effect, candidate) }.message.orEmpty(),
                    "application entry needs a checked type instantiation")
                val worker = CheckedExecutableMir.verifyLibraryErasure(roots, candidate, classes)
                val imported = candidate.functions.withIndex().single { it.value.name == second }
                assertTrue(imported.value.importedInterface)
                val calls = candidate.functions[candidate.roots.single()].blocks.flatMap { it.instructions }
                    .filterIsInstance<MirEffectInstruction.Bind>()
                    .mapNotNull { it.value as? MirValue.Call }.filter { it.target == imported.index }
                assertEquals(listOf(
                    mapOf(0 to MirBuiltinScalars.booleanType, 1 to MirBuiltinScalars.naturalType),
                    mapOf(0 to MirTypeParameter(1), 1 to MirTypeParameter(0)),
                ), calls.map { it.typeArguments })
                publishJvmInterfaceLibrary(worker, selected.logicSha256, library, listOf(selectorLibrary), selected.libraryOrigins)
            }
        }
        val keepAndSet = FixtureFunctions(source)["api.keepAndSet"]
        Files.delete(source)
        JarFile(selectorJar.toFile()).use { pure ->
            val receipt = pure.getInputStream(pure.getJarEntry(JVM_TARGET_LIBRARY)).bufferedReader().useLines { lines ->
                lines.filter(String::isNotBlank).associate { it.substringBefore('=') to it.substringAfter('=') }
            }
            val owner = receipt.getValue("export.0.owner").replace('.', '/')
            val method = receipt.getValue("export.0.method")
            val descriptor = "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;"
            assertEquals(descriptor, receipt.getValue("export.0.descriptor"))
            JarFile(library.toFile()).use { worker ->
                val workerReceipt = worker.getInputStream(worker.getJarEntry(JVM_TARGET_LIBRARY)).bufferedReader().use { it.readText() }
                val counter = providerNominalClassEntry("api.Counter").removeSuffix(".class")
                assertContains(workerReceipt, "export.0.descriptor=(L$counter;Lkotlin/Unit;" +
                    "Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;Ljava/math/BigInteger;ZZ)Ljava/lang/Object;\n")
                val calls = worker.entries().asSequence().filter { it.name.endsWith(".class") }.flatMap { item ->
                    staticCalls(worker.getInputStream(item).use { it.readBytes() }).asSequence()
                }.filter { it.first == owner }.toList()
                val expected = Triple(owner, method, descriptor)
                assertEquals(listOf(expected, expected), calls)
            }
        }
        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Main.lym")
        Files.writeString(client, """
            package use
            import api.Counter
            import api.keepAndSet

            public class Token(var value: Nat)
            private fun tick(marker: Counter): Unit #nothrow { marker.value = Nat.Succ(marker.value) }
            private fun guarded<W: Type, V: Type>(cell: Counter, marker: Counter, value: V, witness: W, next: Nat, ready: Bool): V {
                return keepAndSet<V, W>(cell, tick(marker), value, value, witness, next, ready, true)
            }

            public fun entry(n: Nat, ready: Bool): Pair<Nat, Pair<Bool, Nat>> #nothrow {
                val cell = Counter(0)
                val marker = Counter(0)
                val token = Token(41)
                val flag = keepAndSet<Bool, Nat>(cell, Unit.unit, true, true, n, 1, true, true)
                val same = keepAndSet(cell, Unit.unit, token, token, false, 2, true, true)
                try { guarded<Nat, Unit>(cell, marker, Unit.unit, 0, n, ready) }
                catch { case caught: RuntimeException => Unit.unit }
                same.value = cell.value
                return (token.value, (flag, marker.value))
            }
        """.trimIndent())
        val output = root.resolve("client.jar")
        CompilationSession(listOf(selectorInterface, LogicLibraryInput(archive, logic))).use { session ->
            val checked = session.check(listOf(client), listOf(clientRoot))
            val entry = assertNotNull(checked.effectExecutionEntry("use.entry"))
            val relay = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.Invoke>()
                .mapNotNull { entry.calleeOf(it.target) }.single()
            val guard = effectTerminators(relay.sir.blocks).filterIsInstance<SirEffectTerminator.Decide>()
                .mapNotNull { it.runtimeGuard }.single()
            val guarded = assertIs<RuntimeGuardCallee.Effect>(guard.target).instance
            assertEquals(LName(keepAndSet), guarded.target)
            assertEquals(listOf(bound(0), bound(1)), guarded.typeArguments)
            val candidate = lowerEffectToMir(entry)
            assertEquals(1, candidate.functions.count { it.name == keepAndSet })
            val worker = CheckedEffectMir.verifyErasure(entry, candidate)
            compileJvmFixtureLinkInput(worker, checked.libraryOrigins)
                .link(listOf(selectorLibrary, JvmLibraryInput(library, jvm))).writeJar(output)
        }
        withJvmFixture(output) { executable ->
            assertEquals("(17, (true, 1))", executable.display(17, true))
            assertEquals("(2, (true, 1))", executable.display(17, false))
        }
    }

    @Test fun evaluatesSignedProjectionsOfRuntimePreconditionArguments() {
        val providerRoot = root.resolve("provider")
        val source = Files.createDirectories(providerRoot.resolve("bounded")).resolve("Write.lym")
        Files.writeString(source, """
            package bounded
            import lym.math.nat.order.*

            public inductive class Bounds(limit: Size, spare: Size): Type
            public class Cell(var value: Nat)

            public fun put(cell: Cell, index: Size, bounds: Bounds, value: Nat): Unit
                #nothrow #requires { Lt(index.toNat, bounds.limit.toNat) }
                #reads {} #modifies {cell.value} {
                cell.value = value
            }
        """.trimIndent())
        val archive = root.resolve("provider.lymlib")
        val library = root.resolve("provider.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(source), listOf(providerRoot), archive) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots, classes), classes)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, library, logicOrigins = selected.libraryOrigins)
            }
        }
        Files.delete(source)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import bounded.Bounds
            import bounded.Cell
            import bounded.put

            private fun stage(marker: Cell): Nat #nothrow {
                marker.value = Nat.Succ(marker.value)
                return 91
            }

            public fun entry(index: Size): Pair<Nat, Nat> #nothrow {
                val cell = Cell(0)
                val marker = Cell(0)
                try { put(cell, index, Bounds(3, 99), stage(marker)) }
                catch { case caught: RuntimeException => Unit.unit }
                return (cell.value, marker.value)
            }
        """.trimIndent())
        val output = root.resolve("client.jar")
        CompilationSession(listOf(LogicLibraryInput(archive, logic))).use { session ->
            val compilation = session.check(listOf(client), listOf(clientRoot))
            val sourceEntry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
            val checked = CheckedEffectMir.verifyErasure(sourceEntry, lowerEffectToMir(sourceEntry))
            compileJvmFixtureLinkInput(checked, compilation.libraryOrigins)
                .link(listOf(JvmLibraryInput(library, jvm))).writeJar(output)
        }
        withJvmFixture(output) { runtime ->
            assertEquals("(91, 1)", runtime.display(2))
            assertEquals("(0, 1)", runtime.display(3))
        }
    }

    @Test fun checksPublishedHeapPremisesOnTheHeapAfterEvaluatingArguments() {
        val providerRoot = root.resolve("provider")
        val source = Files.createDirectories(providerRoot.resolve("api")).resolve("Inspect.lym")
        Files.writeString(source, """
            package api
            public class GuardFailure(val marker: Nat): RuntimeException("guard failed")
            public class Cell(var value: Nat, var limit: Nat, var visits: Nat) {
                public fun inspect(expected: Nat): Nat #nothrow
                    #reads {this.value, this.limit, this.visits} #modifies {this.visits}
                    #requires { this.value == expected } else throw GuardFailure(17)
                    #requires { this.value == this.limit } else throw GuardFailure(23) {
                    this.visits = Nat.Succ(this.visits)
                    return expected
                }
            }
        """.trimIndent())
        val archive = root.resolve("api.lymlib")
        val library = root.resolve("api.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(source), listOf(providerRoot), archive) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val candidate = lowerLibraryToMir(roots, classes)
                assertEquals(2, candidate.functions.single { it.name == "api.Cell.inspect" }.parameterTypes.size)
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, candidate, classes)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, library, logicOrigins = selected.libraryOrigins)
            }
        }
        Files.delete(source)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import api.Cell
            import api.GuardFailure

            private fun stage(cell: Cell, replacement: Nat, expected: Nat): Nat #nothrow {
                cell.value = replacement
                return expected
            }

            public fun entry(replacement: Nat, expected: Nat, limit: Nat, useBound: Bool): Pair<Nat, Pair<Nat, Nat>> #nothrow {
                val cell = Cell(0, limit, 0)
                val outcome = try {
                    if (useBound) {
                        var selected = cell
                        val saved = selected.inspect
                        selected = Cell(99, 99, 0)
                        saved(stage(cell, replacement, expected))
                    } else {
                        cell.inspect(stage(cell, replacement, expected))
                    }
                } catch { case caught: GuardFailure => caught.marker }
                return (outcome, (cell.value, cell.visits))
            }
        """.trimIndent())
        val output = root.resolve("client.jar")
        CompilationSession(listOf(LogicLibraryInput(archive, logic))).use { session ->
            val compilation = session.check(listOf(client), listOf(clientRoot))
            val sourceEntry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
            val checked = CheckedEffectMir.verifyErasure(sourceEntry, lowerEffectToMir(sourceEntry))
            compileJvmFixtureLinkInput(checked, compilation.libraryOrigins)
                .link(listOf(JvmLibraryInput(library, jvm))).writeJar(output)
        }
        withJvmFixture(output) { runtime ->
            assertEquals("(5, (5, 1))", runtime.display(5, 5, 5, true))
            assertEquals("(17, (5, 0))", runtime.display(5, 4, 5, true))
            assertEquals("(23, (5, 0))", runtime.display(5, 5, 6, true))
            assertEquals("(5, (5, 1))", runtime.display(5, 5, 5, false))
        }
    }

    @Test fun subclassCallsTheSeparatelyPublishedParentOnTheSameReceiver() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("api")).resolve("Counter.lym")
        Files.writeString(provider, """
            package api
            public open class Counter(var value: Nat) {
                public open fun bump(): Nat #nothrow {
                    this.value = Nat.Succ(this.value)
                    return this.value
                }
            }
            public fun initial(): Nat #total = 4
        """.trimIndent())
        val (logic, jvm) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("api.jar"), emptyList())
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import api.Counter
            import api.initial
            public class Child(n: Nat): Counter(n) {
                public override fun bump(): Nat #nothrow = Nat.Succ(super.bump())
            }
            public fun entry(): Pair<Nat,Nat> #nothrow {
                val receiver: Counter = Child(initial())
                val result = receiver.bump()
                return (result, receiver.value)
            }
        """.trimIndent())
        val output = root.resolve("client.jar")
        CompilationSession(listOf(logic)).use { compiler ->
            val compilation = compiler.check(listOf(client), listOf(clientRoot))
            val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
            val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
            compileJvmFixtureLinkInput(checked, compilation.libraryOrigins).link(listOf(jvm)).writeJar(output)
        }
        withJvmFixture(output) { assertEquals("(6, 5)", it.display()) }
    }

    @Test fun dispatchesPublishedVirtualMethodsAfterCheckingTheirHeapPremises() {
        val providerRoot = root.resolve("provider")
        val source = Files.createDirectories(providerRoot.resolve("api")).resolve("Counter.lym")
        Files.writeString(source, """
            package api
            public class Cell(var value: Nat, var visits: Nat)
            public class GuardFailure(val marker: Nat): RuntimeException("guard failed")
            public open class Counter(val marker: Nat) {
                public open fun inspect(cell: Cell, expected: Nat): Nat #nothrow
                    #requires { cell.value == expected } else throw GuardFailure(17) = this.marker
            }
            public class Child(mark: Nat) : Counter(mark) {
                public override fun inspect(target: Cell, wanted: Nat): Nat #nothrow {
                    target.visits = Nat.Succ(target.visits)
                    return Nat.Succ(wanted)
                }
            }
            public fun initialMarker(): Nat #total = 0
        """.trimIndent())
        val archive = root.resolve("api.lymlib")
        val library = root.resolve("api.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(source), listOf(providerRoot), archive) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots, classes), classes)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, library, logicOrigins = selected.libraryOrigins)
            }
        }
        Files.delete(source)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import api.Cell
            import api.Child
            import api.Counter
            import api.GuardFailure
            import api.initialMarker

            private fun stage(cell: Cell, replacement: Nat, expected: Nat): Nat #nothrow {
                cell.value = replacement
                return expected
            }

            public fun entry(replacement: Nat, expected: Nat, useBound: Bool): Pair<Nat, Nat> #nothrow {
                val cell = Cell(0, 0)
                val counter: Counter = Child(initialMarker())
                val result = try {
                    if (useBound) {
                        val saved = counter.inspect
                        saved(cell, stage(cell, replacement, expected))
                    } else {
                        counter.inspect(cell, stage(cell, replacement, expected))
                    }
                } catch { case caught: GuardFailure => caught.marker }
                return (result, cell.visits)
            }
        """.trimIndent())
        val output = root.resolve("client.jar")
        CompilationSession(listOf(LogicLibraryInput(archive, logic))).use { session ->
            val compilation = session.check(listOf(client), listOf(clientRoot))
            val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
            val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
            compileJvmFixtureLinkInput(checked, compilation.libraryOrigins)
                .link(listOf(JvmLibraryInput(library, jvm))).writeJar(output)
        }
        withJvmFixture(output) { runtime ->
            assertEquals("(6, 1)", runtime.display(5, 5, false))
            assertEquals("(6, 1)", runtime.display(5, 5, true))
            assertEquals("(17, 0)", runtime.display(5, 4, true))
        }
    }

    @Test fun forwardsTypeParametersToAPublishedEffectWorker() {
        val providerRoot = root.resolve("provider")
        val source = Files.createDirectories(providerRoot.resolve("cells")).resolve("Cells.lym")
        Files.writeString(source, """
            package cells
            public class Cell(var value: Nat)
            public fun keepSecond<X: Type, Y: Type>(cell: Cell, first: X, value: Y, mirror: Y, next: Nat): Y
                #nothrow #requires static { value == mirror } #reads {} #modifies {cell.value} {
                cell.value = next
                return value
            }
        """.trimIndent())
        val archive = root.resolve("provider.lymlib")
        val library = root.resolve("provider.jar")
        val (logic, jvm) = CompilationSession().use { session ->
            session.publishExecutables(listOf(source), listOf(providerRoot), archive) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots, classes), classes)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, library, logicOrigins = selected.libraryOrigins)
            }
        }
        val keepSecond = FixtureFunctions(source)["cells.keepSecond"]
        Files.delete(source)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import cells.Cell
            import cells.keepSecond

            private fun relay<A: Type, B: Type>(cell: Cell, seen: Cell, value: A, witness: B, next: Nat): A
                #nothrow #reads {} #modifies {cell.value, seen.value} {
                seen.value = 34
                return keepSecond<B, A>(cell, witness, value, value, next)
            }

            public fun entry(next: Nat): Pair<Nat, Pair<Nat, Nat>> #nothrow {
                val cell = Cell(0)
                val seen = Cell(0)
                val token = Cell(41)
                val alias = relay<Cell, Bool>(cell, seen, token, true, next)
                alias.value = 73
                return (token.value, (cell.value, seen.value))
            }
        """.trimIndent())
        val output = root.resolve("client.jar")
        CompilationSession(listOf(LogicLibraryInput(archive, logic))).use { session ->
            val compilation = session.check(listOf(client), listOf(clientRoot))
            val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
            val candidate = lowerEffectToMir(entry)
            val checked = CheckedEffectMir.verifyErasure(entry, candidate)
            val imported = candidate.functions.withIndex().single { it.value.name == keepSecond }
            assertTrue(imported.value.importedInterface)
            assertTrue(imported.value.blocks.isEmpty())
            val call = candidate.functions.flatMap { it.blocks }.flatMap { it.instructions }
                .filterIsInstance<MirEffectInstruction.Call>()
                .single { it.function == imported.index }
            assertEquals(mapOf(0 to MirTypeParameter(1), 1 to MirTypeParameter(0)), call.typeArguments)
            compileJvmFixtureLinkInput(checked, compilation.libraryOrigins)
                .link(listOf(JvmLibraryInput(library, jvm))).writeJar(output)
        }
        withJvmFixture(output) { executable ->
            assertEquals("(73, (17, 34))", executable.display(17))
        }
    }

    @Test fun bindsTwoInstancesOfOnePublishedGenericEffectWorker() {
        val providerRoot = root.resolve("provider")
        val source = Files.createDirectories(providerRoot.resolve("cells")).resolve("Cells.lym")
        Files.writeString(source, """
            package cells
            universe u
            public class Counter(var value: Nat)
            public fun keepAndSet<A: Type>(cell: Counter, value: A, next: Nat): A
                #nothrow #reads {} #modifies {cell.value} {
                cell.value = next
                return value
            }

            public type FlagUpdate = fun(target: Counter, input: Bool, mark: Nat): Bool #nothrow
            public fun applyFlag(update: FlagUpdate, cell: Counter, value: Bool, next: Nat): Bool #nothrow =
                update(cell, value, next)
            public fun keepFlag<A: Type>(ignored: A, value: Bool): Bool #nothrow = value
            public fun runUpdate<S: Sort u>(
                update: fun(target: Counter, input: S, mark: Nat): S #nothrow,
                cell: Counter, value: S, next: Nat
            ): S #nothrow = update(cell, value, next)

            private fun identity<A: Type>(): A -> A #total = { value: A -> value }

            private fun putWith<A: Type>(cell: Counter, witness: A -> A, next: Nat): Nat #nothrow {
                cell.value = next
                return next
            }

            public fun recordUsingCallback<A: Type>(cell: Counter, next: Nat): Nat #nothrow {
                val write: fun(target: Counter, witness: A -> A, mark: Nat): Nat #nothrow = putWith<A>
                return write(cell, identity<A>(), next)
            }
        """.trimIndent())
        val providerNames = FixtureFunctions(source)
        val archive = root.resolve("provider.lymlib")
        val library = root.resolve("provider.jar")
        val (logic, jvm) = CompilationSession().use { session ->
            session.publishExecutables(listOf(source), listOf(providerRoot), archive) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val candidate = lowerLibraryToMir(roots, classes)
                val wrapper = candidate.functions.single { it.name == providerNames["cells.recordUsingCallback"] }
                assertEquals(setOf(0), wrapper.typeBinders)
                assertEquals(listOf(MirEffectType.Nominal(MirNominalType("cells.Counter")),
                    MirEffectType.Data(MirBuiltinScalars.naturalType)), wrapper.parameterTypes)
                assertEquals(MirBuiltinScalars.naturalType, wrapper.returnType)
                val callback = wrapper.blocks.flatMap { it.instructions }.filterIsInstance<MirEffectInstruction.BindCallable>().single()
                assertEquals(mapOf(0 to MirTypeParameter(0)), callback.typeArguments)
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, candidate, classes)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, library, logicOrigins = selected.libraryOrigins)
            }
        }
        Files.delete(source)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import cells.Counter
            import cells.FlagUpdate
            import cells.applyFlag
            import cells.keepFlag
            import cells.keepAndSet
            import cells.recordUsingCallback
            import cells.runUpdate
            import lym.core.True

            private fun relay<A: Type>(cell: Counter, value: A, next: Nat): A #nothrow {
                val throughGeneric: fun(target: Counter, input: A, mark: Nat): A #nothrow = keepAndSet<A>
                return throughGeneric(cell, value, next)
            }

            private fun passAsData(update: FlagUpdate, flag: Bool): Bool = keepFlag<FlagUpdate>(update, flag)

            private fun putProof(cell: Counter, value: True, next: Nat): True #nothrow {
                cell.value = next
                return value
            }

            public fun entry(next: Nat, flag: Bool): Pair<Bool, Pair<Nat, Nat>> #nothrow {
                val cell = Counter(0)
                val token = Counter(11)
                val throughFlag: FlagUpdate = keepAndSet
                val throughObject: fun(target: Counter, input: Counter, mark: Nat): Counter #nothrow = keepAndSet<Counter>
                val preserved = applyFlag(throughFlag, cell, flag, next)
                val alias = throughObject(cell, token, Nat.Succ(cell.value))
                val forwarded = relay(cell, alias, Nat.Succ(cell.value))
                forwarded.value = 83
                recordUsingCallback<Bool>(cell, Nat.Succ(cell.value))
                val data = runUpdate<Bool>(throughFlag, cell, preserved, Nat.Succ(cell.value))
                val throughProof: fun(target: Counter, input: True, mark: Nat): True #nothrow = putProof
                runUpdate<True>(throughProof, cell, True.intro, Nat.Succ(cell.value))
                return (data, (token.value, cell.value))
            }
        """.trimIndent())
        val output = root.resolve("client.jar")
        CompilationSession(listOf(LogicLibraryInput(archive, logic))).use { session ->
            val compilation = session.check(listOf(client), listOf(clientRoot))
            val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
            val apply = assertIs<CheckedExternalEffectTarget>(entry.targetOf(LName(providerNames["cells.applyFlag"])))
            assertEquals(LymTerm.Const(LName("cells.FlagUpdate")), apply.sourceInterface.arguments.parameterTypes.first())
            val candidate = lowerEffectToMir(entry)
            val checked = CheckedEffectMir.verifyErasure(entry, candidate)
            val imported = candidate.functions.withIndex().single { it.value.name == providerNames["cells.keepAndSet"] }
            assertTrue(imported.value.importedInterface)
            val bindings = candidate.functions.flatMap { it.blocks }.flatMap { it.instructions }
                .filterIsInstance<MirEffectInstruction.BindCallable>().filter { it.function == imported.index }
            assertEquals(List(3) { imported.index }, bindings.map { it.function })
            assertEquals(setOf(
                mapOf(0 to MirBuiltinScalars.booleanType), mapOf(0 to MirNominalType("cells.Counter")),
                mapOf(0 to MirTypeParameter(0)),
            ), bindings.map { it.typeArguments }.toSet())
            val record = candidate.functions.withIndex().single { it.value.name == providerNames["cells.recordUsingCallback"] }
            assertTrue(record.value.importedInterface)
            val calls = candidate.functions[candidate.roots.single()].blocks.flatMap { it.instructions }
                .filterIsInstance<MirEffectInstruction.Call>()
            val recordCall = calls.single { it.function == record.index }
            assertTrue(recordCall.typeArguments.isEmpty())
            val runUpdate = candidate.functions.withIndex().single { it.value.name == providerNames["cells.runUpdate"] }
            val updates = calls.filter { it.function == runUpdate.index }
            assertEquals(2, updates.size)
            val applyFlag = candidate.functions.withIndex().single { it.value.name == providerNames["cells.applyFlag"] }
            assertEquals(calls.single { it.function == applyFlag.index }.arguments.first(), updates.first().arguments.first())
            compileJvmFixtureLinkInput(checked, compilation.libraryOrigins)
                .link(listOf(JvmLibraryInput(library, jvm))).writeJar(output)
        }
        withJvmFixture(output) { runtime ->
            assertEquals("(true, (83, 22))", runtime.display(17, true))
            assertEquals("(false, (83, 10))", runtime.display(5, false))
        }
    }

    @Test fun relinksTheCompiledClientAfterPrivateLibraryReplacement() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("api")).resolve("Worker.lym")
        fun publish(session: CompilationSession, generation: String, result: Int): Pair<LogicLibraryInput, JvmLibraryInput> {
            Files.writeString(provider, """
                package api
                import lym.core.*
                public class Cell(var marker: Nat)
                private fun worker$generation(n: Nat): Nat #total = $result
                private fun pack(n: Nat): Subtype<Nat, {value: Nat -> value == Nat.Succ(n)}> #total =
                    Subtype<Nat, {value: Nat -> value == Nat.Succ(n)}>(Nat.Succ(n), eqRefl(Nat.Succ(n)))
                public fun read<A: Type>(cell: Cell, n: Nat, witness: A): Subtype<Nat, {value: Nat -> value == Nat.Succ(n)}>
                    #nothrow #requires static { valid: witness == witness } #reads {} #modifies {cell.marker} {
                    cell.marker = worker$generation(n)
                    return pack(n)
                }
                public fun verifiedRead(n: Nat): Nat #total #requires static { valid: n == n } = worker$generation(n)
                public theorem known(n: Nat): n == n by proof { @exact(refl) }
            """.trimIndent())
            val surface = root.resolve("$generation.lymlib")
            val jar = root.resolve("$generation.jar")
            val (surfaceSha256, jvmSha256) = session.publishExecutables(listOf(provider), listOf(providerRoot), surface) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots, classes), classes)
                assertEquals(2, checked.roots.size)
                val worker = FixtureFunctions(provider)["api.worker$generation"]
                assertEquals(1, checked.program.functions.count { it.name == worker },
                    checked.program.functions.joinToString { it.name })
                publishJvmInterfaceLibrary(checked, selected.logicSha256, jar, logicOrigins = selected.libraryOrigins)
            }
            return LogicLibraryInput(surface, surfaceSha256) to JvmLibraryInput(jar, jvmSha256)
        }
        val (first, second) = CompilationSession().use { publisher ->
            publish(publisher, "Before", 17) to publish(publisher, "After", 29)
        }
        val (originalInterface, originalJar) = first
        val (newInterface, newJar) = second
        val read = LName(FixtureFunctions(provider)["api.read"])
        Files.delete(provider)
        assertEquals(originalInterface.sha256, newInterface.sha256)
        assertTrue(originalJar.sha256 != newJar.sha256)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import lym.core.*
            import api.Cell
            import api.known
            import api.read
            import api.verifiedRead
            private theorem checked(n: Nat): n == n by proof { @exact(known(n)) }
            public fun entry(n: Nat): Pair<Nat, Pair<Nat, Nat>> #nothrow {
                val cell = Cell(0)
                val verified = verifiedRead(n) using (valid = checked(n))
                val ordinary = read(cell, n, true) using (valid = eqRefl(true))
                check { ordinary.value == Nat.Succ(n) } by proof { @exact(ordinary.property) }
                return (verified, (ordinary.value, cell.marker))
            }
        """.trimIndent())
        val input = root.resolve("client-input.jar")
        val clientDigest = CompilationSession(listOf(originalInterface)).use { session ->
            val checked = session.check(listOf(client), listOf(clientRoot))
            val entry = checkNotNull(checked.effectExecutionEntry("use.entry"))
            val imported = assertIs<CheckedExternalEffectTarget>(entry.targetOf(read))
            assertNotNull(imported.publicationIdentity)
            assertEquals(1, imported.sourceInterface.arguments.typeParameters.size)
            assertEquals(1, imported.sourceInterface.arguments.requirements.size)
            assertTrue(imported.sourceInterface.noThrow)
            val mir = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
            compileJvmFixtureLinkInput(mir, checked.libraryOrigins).write(input)
        }
        Files.delete(client)
        val before = root.resolve("client-before.jar")
        val after = root.resolve("client-after.jar")
        val beforeDigest = JvmLinkInput.read(input, clientDigest).link(listOf(originalJar)).writeJar(before)
        JvmLinkInput.read(before, beforeDigest).link(listOf(newJar)).writeJar(after)
        fun clientClasses(file: Path): Map<String, ByteArray> = JarFile(file.toFile()).use { jar ->
            jar.entries().asSequence().filter { it.name.endsWith(".class") }.associate { entry ->
                entry.name to jar.getInputStream(entry).use { it.readBytes() }
            }
        }
        val originalClasses = clientClasses(input)
        assertTrue(originalClasses.isNotEmpty())
        for ((file, expected) in listOf(before to "(17, (4, 17))", after to "(29, (4, 29))")) {
            val classes = clientClasses(file)
            assertEquals(originalClasses.keys, classes.keys)
            for ((name, bytes) in originalClasses) assertContentEquals(bytes, classes.getValue(name), name)
            JarFile(file.toFile()).use { jar ->
                val metadata = jar.getInputStream(jar.getJarEntry(JVM_METADATA_FILE)).use { it.readAllBytes().decodeToString() }
                assertContains(metadata, "$JVM_LINKED_LIBRARY_COUNT=1\n")
            }
            withJvmFixture(file) { assertEquals(expected, it.display(3)) }
        }
    }

    @Test fun relinksALowClientToAProviderWithHigherPrivateComputation() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("rankbump")).resolve("Counter.lym")

        fun assertComputationRank(owner: CheckedModule, name: LName, rank: Int) {
            var head = assertNotNull(owner.localDeclarationEvidence(name)).type
            while (head is LymTerm.Pi) head = head.codomain
            while (head is LymTerm.App) head = head.function
            assertEquals(LymTerm.Const(EffectCore.computation, listOf(level(rank))), head)
        }
        fun publish(session: CompilationSession, generation: String, higher: Boolean): Pair<LogicLibraryInput, JvmLibraryInput> {
            val helper = if (higher) """
                private class Scratch(val stamp: Nat, var spare: Nat)
                private inductive class Work(carrier: Type, stamp: Nat): Type 1
                private fun prepare(n: Nat): Work #total = Work(Nat, plus(n, 2))
            """ else ""
            val update = if (higher) """
                val scratch = Scratch(cell.value, 17)
                val work = prepare(scratch.stamp)
                if (cell.armed) {
                    cell.value = work.stamp
                    cell.armed = false
                    return cell.value
                } else {
                    return cell.value
                }
            """ else """
                cell.value = plus(cell.value, 1)
                cell.armed = false
                return cell.value
            """
            Files.writeString(provider, """
                package rankbump
                import lym.math.nat.plus

                public class Counter(var value: Nat, var armed: Bool)
                $helper

                public fun bump(cell: Counter): Nat #nothrow
                    #reads {cell.value, cell.armed} #modifies {cell.value, cell.armed} #ensures {cell.value == result} {
                    $update
                }
            """.trimIndent())
            val checkedProvider = session.check(listOf(provider), listOf(providerRoot))
            val bump = checkedProvider.declarationName("rankbump.bump")
            val providerModule = checkedProvider.modules.single { bump in it.exports }
            assertComputationRank(providerModule, bump, if (higher) 1 else 0)
            if (higher) {
                val observation = assertNotNull(providerModule.localDeclarationEvidence(bump.child("\$publicObservation")))
                assertTrue(observation.localProofAvailable)
                assertTrue(observation.trustedAxioms.isEmpty())
            }
            val surface = root.resolve("$generation.lymlib")
            val jar = root.resolve("$generation.jar")
            val (surfaceSha256, jvmSha256) = session.publishExecutables(listOf(provider), listOf(providerRoot), surface) { selected ->
                val roots = selected.programs.values.toList()
                val worker = assertIs<CheckedExecutable.Effect>(selected.programs.getValue(bump.value)).entry
                if (higher) {
                    val work = worker.sir.blocks.mapNotNull { it.end as? SirEffectTerminator.Evaluate }
                        .single { (it.result as? LymTerm.Const)?.name?.value?.endsWith(".Work") == true }
                    val retainedType = assertNotNull(worker.pureCallOf(work)).target.resultType
                    val workLayout = assertNotNull(assertIs<RuntimeDataType>(retainedType).record)
                    assertEquals(1, workLayout.fields.single().sourceIndex)
                }
                val classes = selected.publicClasses
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots, classes), classes)
                if (higher) {
                    val function = checked.program.functions.single { it.name == bump.value }
                    val allocation = function.blocks.flatMap { it.instructions }.filterIsInstance<MirEffectInstruction.Allocate>().single()
                    assertTrue(allocation.nominal.owner.endsWith(".Scratch"))
                }
                publishJvmInterfaceLibrary(checked, selected.logicSha256, jar, logicOrigins = selected.libraryOrigins)
            }
            return LogicLibraryInput(surface, surfaceSha256) to JvmLibraryInput(jar, jvmSha256)
        }
        val (original, replacement) = CompilationSession().use { publisher ->
            publish(publisher, "Before", higher = false) to publish(publisher, "After", higher = true)
        }
        val bump = LName(FixtureFunctions(provider)["rankbump.bump"])
        Files.delete(provider)
        assertEquals(original.first.sha256, replacement.first.sha256)
        assertTrue(original.second.sha256 != replacement.second.sha256)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import rankbump.Counter
            import rankbump.bump

            public fun observe(cell: Counter): Nat #nothrow
                #reads {cell.value, cell.armed} #modifies {cell.value, cell.armed} #ensures {cell.value == result} = bump(cell)

            public fun entry(n: Nat, armed: Bool): Pair<Nat, Pair<Nat, Bool>> #nothrow {
                val cell = Counter(n, armed)
                val alias = cell
                val observed = observe(cell)
                return (observed, (alias.value, alias.armed))
            }
        """.trimIndent())
        val observe = LName(FixtureFunctions(client)["use.observe"])
        val input = root.resolve("client-input.jar")
        val clientDigest = CompilationSession(listOf(original.first)).use { session ->
            val checked = session.check(listOf(client), listOf(clientRoot))
            val observer = assertNotNull(checked.effectExecutionEntry(observe.value))
            val imported = assertIs<CheckedExternalEffectTarget>(observer.targetOf(bump))
            assertNull(imported.sourceInterface.errorBound)
            assertNull(observer.calleeOf(bump))
            val clientModule = checked.modules.single { observe in it.exports }
            assertComputationRank(clientModule, observe, 0)
            val replay = clientModule.replayDependencies(observe)
            assertSame(clientModule, replay.certificates[observe.child("\$normalExits")])
            assertSame(clientModule, replay.certificates[observe.child("\$ensures\$0")])
            assertTrue(replay.certificates.keys.none { it.value.startsWith("rankbump.") })

            val entry = assertNotNull(checked.effectExecutionEntry("use.entry"))
            val mir = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
            val digest = compileJvmFixtureLinkInput(mir, checked.libraryOrigins).write(input)

            session.replaceLibraries(listOf(replacement.first))
            val reused = session.check(listOf(client), listOf(clientRoot))
            assertSame(clientModule, reused.modules.single { observe in it.exports })
            assertEquals(ModuleCheckWork(0, 0, 0), reused.moduleWork.getValue(clientModule.name))
            digest
        }
        Files.delete(client)
        val before = root.resolve("client-before.jar")
        val after = root.resolve("client-after.jar")
        val beforeDigest = JvmLinkInput.read(input, clientDigest).link(listOf(original.second)).writeJar(before)
        JvmLinkInput.read(before, beforeDigest).link(listOf(replacement.second)).writeJar(after)
        withJvmFixture(before) { assertEquals("(10, (10, false))", it.display(9, true)) }
        withJvmFixture(after) {
            assertEquals("(11, (11, false))", it.display(9, true))
            assertEquals("(9, (9, false))", it.display(9, false))
        }
    }

    @Test fun aPublishedBufferKeepsItsLengthIndexOnOneSharedEntry() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("buffers")).resolve("Buffer.lym")
        Files.writeString(provider, """
            package buffers
            import lym.collections.array.*
            import lym.core.*

            public class Buffer<A: Type, n: Size>(private var slots: Array<A,n>) {
                public fun snapshot(): Array<A,n> #nothrow = this.slots
                public fun reset(replacement: Array<A,n>): Unit #nothrow { this.slots = replacement }
                public fun size(): Size #nothrow = arraySize(this.slots)
                public fun at(index: Index<n>): A #nothrow = this.slots.getIndexed(index)
                public fun replace(index: Index<n>, value: A): Unit #nothrow {
                    this.slots = this.slots.updatedIndexed(index, value)
                }
            }
        """.trimIndent())
        val interfaceFile = root.resolve("buffers.lymlib")
        val library = root.resolve("buffers.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(provider), listOf(providerRoot), interfaceFile) { selected ->
                assertEquals(setOf("\$construct", "snapshot", "reset", "size", "at", "replace").mapTo(mutableSetOf()) {
                    "buffers.Buffer.$it"
                }, selected.programs.keys)
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val templates = selected.nominalTemplates
                val candidate = lowerLibraryToMir(roots, classes, nominalTemplates = templates)
                val read = candidate.functions.single { it.name == "buffers.Buffer.at" }
                val write = candidate.functions.single { it.name == "buffers.Buffer.replace" }
                assertTrue(read.blocks.any { block -> block.instructions.any { it is MirEffectInstruction.ReadArrayField } })
                assertTrue(write.blocks.any { block -> block.instructions.any { it is MirEffectInstruction.UpdateArrayField } })
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, candidate, classes, nominalTemplates = templates)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, library, logicOrigins = selected.libraryOrigins,
                    memberSymbols = selected.memberSymbols, recordJvmNames = selected::recordJvmNames)
            }
        }
        Files.delete(provider)

        val published = JvmLibraryInput(library, jvm)
        val methods = LibrarySnapshot.read(published).exports
        assertEquals(setOf("buffers.\$Fns"), methods.values.mapTo(hashSetOf()) { it.getValue("owner") })
        assertEquals("Buffer", methods.getValue("buffers.Buffer.\$construct").getValue("method"))
        URLClassLoader(arrayOf(library.toUri().toURL()), javaClass.classLoader).use { loader ->
            fun method(name: String) = loader.exportedMethod(methods.getValue("buffers.Buffer.$name"))
            val original = booleanArrayOf(true)
            val replacement = booleanArrayOf(false)
            val buffer = method("\$construct").invoke(null, original)
            val snapshot = method("snapshot")
            assertSame(original, snapshot.invoke(null, buffer))
            assertEquals(true, method("at").invoke(null, buffer, 0))
            method("replace").invoke(null, buffer, 0, false)
            assertEquals(false, method("at").invoke(null, buffer, 0))
            assertTrue(original[0])
            method("reset").invoke(null, buffer, replacement)
            assertSame(replacement, snapshot.invoke(null, buffer))
        }

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import buffers.Buffer
            import lym.collections.array.*
            import lym.core.*

            public inductive class Token(payload: Nat)
            private class Cell(var value: Nat)

            private fun firstIndex(): Index<2> #total = Index<2>(0, True.intro)
            private fun referenceSlots(value: Cell): Array<Cell,2> #total = fill<Cell>(2, value)

            public fun entry(): Pair<
                Pair<Size, Pair<Size, Pair<Array<Bool,1>, Pair<Array<Token,2>, Array<Token,2>>>>>,
                Pair<Size, List<Nat>>
            > #nothrow {
                val short = Buffer<Bool,1>(fill<Bool>(1, true))
                val long = Buffer(fill<Token>(2, Token(4)))
                val alias = long
                val first: Array<Bool,1> = short.snapshot()
                val before: Array<Token,2> = long.snapshot()
                val index = firstIndex()
                alias.replace(index, Token(Nat.Succ(long.at(index).payload)))
                val after: Array<Token,2> = long.snapshot()
                val original = Cell(4)
                val replacement = Cell(8)
                val references = Buffer<Cell,2>(referenceSlots(original))
                val oldSlots = references.snapshot()
                val oldElement = references.at(index)
                oldElement.value = 6
                references.replace(index, replacement)
                val newElement = references.at(index)
                newElement.value = 11
                val oldSnapshotElement = oldSlots.getIndexed(index)
                val newSnapshotElement = references.snapshot().getIndexed(index)
                val values: List<Nat> = [original.value, replacement.value, oldSnapshotElement.value, newSnapshotElement.value]
                return ((short.size(), (long.size(), (first, (before, after)))), (references.size(), values))
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(LogicLibraryInput(interfaceFile, logic))).use {
            it.check(listOf(client), listOf(clientRoot))
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("buffer-client.jar")
        compileJvmFixtureLinkInput(checked, compilation.libraryOrigins)
            .link(listOf(published)).writeJar(jar)
        withJvmFixture(jar) { runtime ->
            val values = "(1, (2, (Array(true), (Array(Token.intro(4), Token.intro(4)), Array(Token.intro(5), Token.intro(4))))))"
            assertEquals("($values, (2, [6, 11, 6, 11]))", runtime.display())
        }
        URLClassLoader(arrayOf(jar.toUri().toURL()), javaClass.classLoader).use { loader ->
            assertTrue(loader.loadClass(JVM_ENTRY_CLASS).declaredMethods.any { method ->
                val component = method.returnType.componentType
                component != null && component != Any::class.java && component == method.parameterTypes.singleOrNull()
            })
        }
    }

    @Test fun nativeSnapshotsCrossSeparateEffectLibraries() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("buffers")).resolve("Buffer.lym")
        Files.writeString(provider, """
            package buffers
            import lym.collections.array.*
            import lym.core.*

            public class Buffer(private var slots: Array<Nat,2>) {
                public fun snapshot(): Array<Nat,2> #nothrow = this.slots
                public fun reset(replacement: Array<Nat,2>): Unit #nothrow { this.slots = replacement }
            }

            public class Pairs(private var slots: Array<Pair<Nat,Nat>,2>) {
                public fun snapshot(): Array<Pair<Nat,Nat>,2> #nothrow = this.slots
            }
        """.trimIndent())
        val members = listOf("buffers.Buffer.snapshot", "buffers.Buffer.reset", "buffers.Pairs.snapshot")
        val (input, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("buffers.jar"), members)
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val source = Files.createDirectories(clientRoot.resolve("client")).resolve("Main.lym")
        val fixtures = source.parent.resolve("Fixtures.lymx")
        Files.writeString(fixtures, """
            package client
            import lym.collections.array.*
            import lym.core.*

            public fun initial(): Array<Nat,2> #transparent =
                tabulate<Nat>(2,{ i: Index<2> -> when (i.value.toNat) {
                    case Nat.Zero => 9
                    case Nat.Succ(_) => 17
                } })
            public fun replacement(): Array<Nat,2> #transparent =
                tabulate<Nat>(2,{ i: Index<2> -> when (i.value.toNat) {
                    case Nat.Zero => 37
                    case Nat.Succ(_) => 5
                } })
            public fun pairs(): Array<Pair<Nat,Nat>,2> #transparent =
                tabulate<Pair<Nat,Nat>>(2,{ i: Index<2> -> (i.value.toNat, Nat.Succ(i.value.toNat)) })
        """.trimIndent())
        Files.writeString(source, """
            package client
            import buffers.Buffer
            import buffers.Pairs
            import lym.collections.array.*
            import lym.core.*
            public fun main(): Pair<Array<Nat,2>,Pair<Array<Nat,2>,Array<Pair<Nat,Nat>,2>>> #nothrow {
                val seed = initial()
                val buffer = Buffer(seed)
                val before = buffer.snapshot()
                val after = replacement()
                buffer.reset(after)
                val structured = Pairs(pairs())
                return (before,(buffer.snapshot(),structured.snapshot()))
            }
        """.trimIndent())
        val client = CompilationSession(listOf(input)).use { it.check(listOf(source, fixtures), listOf(clientRoot)) }
        val entry = checkNotNull(client.effectExecutionEntry("client.main"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val generated = generateJvmFixture(checked, listOf(library), client.libraryOrigins)
        val clientJar = root.resolve("client.jar")
        generated.compile().writeJar(clientJar)
        withJvmFixture(clientJar) { assertEquals("(Array(9, 17), (Array(37, 5), Array((0, 1), (1, 2))))", it.display()) }

        val published = LibrarySnapshot.read(library)
        JarFile(clientJar.toFile()).use { executable ->
            val entryBytes = executable.getInputStream(executable.getJarEntry("lym/generated/LymEntry.class")).use { it.readBytes() }
            val calls = staticCalls(entryBytes)
            val product = published.classes.keys.single { it.startsWith("lym/abi/Pair\$") }
            // Pair keeps its uniform generic slots even inside a concrete snapshot array.
            assertEquals("lym/abi/Pair\$OO.class", product)
            val layout = ClassNode()
            ClassReader(published.classes.getValue(product)).accept(layout, ClassReader.SKIP_CODE)
            assertEquals(listOf("f0" to "Ljava/lang/Object;", "f1" to "Ljava/lang/Object;"),
                layout.fields.map { it.name to it.desc })
            for ((member, methodUseCount) in members.zip(listOf(2, 1, 1))) {
                val metadata = published.exports.getValue(member)
                val carrier = providerNominalClassEntry(member.substringBeforeLast('.'))
                assertTrue(carrier in published.classes)
                val receiver = "L${carrier.removeSuffix(".class")};"
                val array = if (member == members.last()) "[L${product.removeSuffix(".class")};" else "[Ljava/math/BigInteger;"
                val desc = if (member.endsWith(".reset")) "($receiver${array})V" else "($receiver)$array"
                assertEquals(desc, metadata.getValue("descriptor"))
                val method = Triple(metadata.getValue("owner").replace('.', '/'), metadata.getValue("method"), desc)
                assertEquals(methodUseCount, calls.count { it == method })
            }
            val dependency = executable.getJarEntry("META-INF/lym/launch-libraries/0.jar")
            assertContentEquals(Files.readAllBytes(library.file), executable.getInputStream(dependency).use { it.readBytes() })
        }
    }

    @Test fun quicksortMutatesTheClientsWindowThroughThePublishedEntry() {
        val fixture = testResource("fixtures/program-contracts/quicksort/jvm")
        val providerRoot = root.resolve("provider")
        val provider = Files.copy(fixture.resolve("provider/arraysort/Sort.lym"),
            Files.createDirectories(providerRoot.resolve("arraysort")).resolve("Sort.lym"))
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("arraysort.jar"),
            listOf("arraysort.sortWindow"))
        Files.delete(provider)

        val clientRoot = fixture.resolve("client")
        val client = clientRoot.resolve("sortclient/Main.lym")
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("sortclient.sample"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("sortclient.jar")
        compileJvmFixtureLinkInput(checked, compilation.libraryOrigins).link(listOf(library)).writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("[9, 3, 0, 3, 2, 8]", executable.display(6, 1, 3, 0, 3, 2))
            assertEquals("[9, 3, 0, 3, 2, 8]", executable.display(6, 2, 3, 0, 3, 2))
            assertEquals("[9, 0, 2, 3, 3, 8]", executable.display(6, 5, 3, 0, 3, 2))
            assertEquals("[9, 0, 1, 2, 3, 8]", executable.display(6, 5, 3, 2, 1, 0))
            assertEquals("[9, 0, 2, 3]", executable.display(4, 4, 3, 0, 2, 8))
            assertEquals("[9, 3, 0, 2]", executable.display(4, 5, 3, 0, 2, 8))
            assertEquals("[]", executable.display(0, 0, 3, 0, 3, 2))
        }
    }

    @Test fun publishedSwapKeepsItsWholeArrayPostconditionWithoutExecutingSnapshots() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("exchange")).resolve("Swap.lym")
        val contract = """
            #terminating #nothrow #reads { values[i], values[j] } #modifies { values[i], values[j] }
            #ensures {
                values.snapshot() == old(values.snapshot()).updatedIndexed(i,old(values.getIndexed(j))).updatedIndexed(j,old(values.getIndexed(i)))
            }
        """.trimIndent()
        val source = """
            package exchange
            import lym.collections.array.*
            import lym.core.*

            public fun swap<n: Size>(values: MutableArray<Nat,n>, i: Index<n>, j: Index<n>): Unit
                $contract {
                val a = values.getIndexed(i)
                val b = values.getIndexed(j)
                values.setIndexed(i,b)
                values.setIndexed(j,a)
            }
        """.trimIndent()
        Files.writeString(provider, source)
        val (logic, library, functions) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("exchange.jar"), listOf("exchange.swap")) { selected ->
            val symbol = FixtureFunctions(selected.programs.keys)["exchange.swap"]
            val entry = assertIs<CheckedExecutable.Effect>(selected.programs.getValue(symbol)).entry
            val requests = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.IndexedRequest>().toList()
            assertEquals(4, requests.size)
            val leftRead = assertIs<SirEffectTerminator.ReadIndexedSlot>(requests[0])
            val rightRead = assertIs<SirEffectTerminator.ReadIndexedSlot>(requests[1])
            val leftWrite = assertIs<SirEffectTerminator.WriteIndexedSlot>(requests[2])
            val rightWrite = assertIs<SirEffectTerminator.WriteIndexedSlot>(requests[3])
            val receiver = entry.sir.firstValueSlot
            val firstReply = receiver + entry.sir.parameterTypes.size
            fun replyOf(read: SirEffectTerminator.ReadIndexedSlot) =
                SirValue.Local(firstReply + entry.sir.blocks.take(read.next.target).count { it.replyType != null })
            assertTrue(requests.all { it.receiver == SirValue.Local(receiver) })
            assertEquals(SirValue.Local(receiver + 1), leftRead.index)
            assertEquals(SirValue.Local(receiver + 2), rightRead.index)
            assertEquals(leftRead.index, leftWrite.index)
            assertEquals(rightRead.index, rightWrite.index)
            assertEquals(replyOf(rightRead), leftWrite.value)
            assertEquals(replyOf(leftRead), rightWrite.value)
            val mir = lowerEffectLibraryToMir(entry)
            assertTrue(mir.functions.flatMap { it.blocks }.flatMap { it.instructions }.none { it is MirEffectInstruction.SnapshotIndexed })
        }
        val export = LibrarySnapshot.read(library).exports.getValue(functions["exchange.swap"])
        assertEquals("(Ljava/lang/Object;II)V", export.getValue("descriptor"))
        Files.writeString(provider, source.replace("values.setIndexed(j,a)", "unit"))
        CompilationSession().use { session ->
            val failure = assertFailsWith<IllegalArgumentException> { session.check(listOf(provider), listOf(providerRoot)) }
            assertContains(failure.message.orEmpty(), "cannot establish the required observation of this exit")
        }
        Files.delete(provider)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("useexchange")).resolve("Main.lym")
        Files.writeString(client, """
            package useexchange
            import exchange.swap
            import lym.collections.array.*
            import lym.core.*

            public fun relay<n: Size>(values: MutableArray<Nat,n>, i: Index<n>, j: Index<n>): Unit
                $contract = swap(values,i,j)

            private fun firstIndex(): Index<3> #total = Index<3>(0,True.intro)
            private fun middleIndex(): Index<3> #total = Index<3>(1,True.intro)
            private fun lastIndex(): Index<3> #total = Index<3>(2,True.intro)

            public fun main(): List<Nat> #nothrow {
                val values = makeMutableArray<Nat>(3,9)
                val alias = values
                val first = firstIndex()
                val last = lastIndex()
                values.setIndexed(first,4)
                values.setIndexed(last,7)
                relay(values,first,last)
                relay(values,last,last)
                return [alias.getIndexed(first), alias.getIndexed(middleIndex()), alias.getIndexed(last)]
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("useexchange.main"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        compileJvmFixtureLinkInput(checked, compilation.libraryOrigins).link(listOf(library)).writeJar(jar)
        withJvmFixture(jar) { assertEquals("[7, 9, 4]", it.display()) }
    }

    @Test fun anExplicitProofInAnEffectCallHasNoRuntimeSlot() {
        val source = Files.createDirectories(root.resolve("phased")).resolve("Calls.lym")
        val program = """
            package phased
            import lym.core.*

            private class Cell(var value: Nat)

            private fun write(cell: Cell, value: Nat, evidence: value == value, result: Nat): Nat #nothrow {
                cell.value = value
                return result
            }

            public fun sample(value: Nat): Pair<Nat,Nat> #nothrow {
                val cell = Cell(0)
                val witness = check { value == value } by proof { @exact(eqRefl(value)) }
                val returned = write(cell,value,witness,Nat.Succ(value))
                return (cell.value,returned)
            }
        """.trimIndent()
        Files.writeString(source, program)
        CompilationSession().use { session ->
            val compilation = session.check(listOf(source), listOf(root))
            val entry = assertNotNull(compilation.effectExecutionEntry("phased.sample"))
            val call = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.Invoke>().single()
            assertIs<SirValue.Proof>(call.arguments[2])
            val candidate = lowerEffectToMir(entry)
            val compiledCall = candidate.functions.flatMap { it.blocks }.flatMap { it.instructions }
                .filterIsInstance<MirEffectInstruction.Call>().single()
            assertEquals(3, compiledCall.arguments.size)
            val checked = CheckedEffectMir.verifyErasure(entry, candidate)
            val jar = root.resolve("phased.jar")
            compileJvmFixtureLinkInput(checked, compilation.libraryOrigins).link(emptyList()).writeJar(jar)
            withJvmFixture(jar) { assertEquals("(7, 8)", it.display(7)) }

            Files.writeString(source, program.replace("write(cell,value,witness,", "write(cell,value,True.intro,"))
            val failure = assertFailsWith<IllegalArgumentException> { session.check(listOf(source), listOf(root)) }
            assertContains(failure.message.orEmpty(), "type mismatch")
        }
    }

    @Test fun aFreshGenericTabulationMovesIntoMutableStorageOnlyWhenUnaliased() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("cells")).resolve("Slots.lym")
        val source = """
            package cells
            import lym.collections.array.*
            import lym.core.*

            public fun create<A: Type>(n: Size, x: A): MutableArray<A,n> #nothrow = makeMutableArray<A>(n,x)
        """.trimIndent()
        fun publish(name: String): Pair<Path, Map<String, String>> {
            val jar = root.resolve("$name.jar")
            val (_, library, symbols) = publishJvmFixtureLibrary(provider, providerRoot, jar, listOf("cells.$name"))
            return jar to LibrarySnapshot.read(library).exports.getValue(symbols["cells.$name"])
        }
        fun copies(jar: Path, export: Map<String, String>) = JarFile(jar.toFile()).use { archive ->
            val owner = export.getValue("owner").replace('.', '/') + ".class"
            val bytes = archive.getInputStream(archive.getJarEntry(owner)).use { it.readBytes() }
            staticCalls(bytes).count { (owner, name) -> owner == "java/lang/System" && name == "arraycopy" }
        }

        Files.writeString(provider, source)
        val (freshJar, create) = publish("create")
        assertEquals(0, copies(freshJar, create))
        URLClassLoader(arrayOf(freshJar.toUri().toURL()), javaClass.classLoader).use { loader ->
            val worker = loader.loadClass(create.getValue("owner")).getMethod(create.getValue("method"),
                Integer.TYPE, Any::class.java)
            val item = Any()
            for (size in listOf(0, 7)) {
                val first = worker.invoke(null, size, item) as Array<*>
                val second = worker.invoke(null, size, item) as Array<*>
                assertEquals(size, first.size)
                assertFalse(first === second)
                assertTrue(first.all { it === item })
            }
        }

        Files.writeString(provider, source + "\n" + """
            public fun allocate<A: Type>(n: Size, x: A): MutableArray<Option<A>,n> #nothrow #terminating
                #reads {} #modifies {} = MutableArray<Option<A>,n>(fill(n,Option.some<A>(x)))
        """.trimIndent())
        val (allocatedJar, allocated) = publish("allocate")
        JarFile(allocatedJar.toFile()).use { archive ->
            val owner = allocated.getValue("owner").replace('.', '/')
            val bytes = archive.getInputStream(archive.getJarEntry("$owner.class")).use { it.readBytes() }
            // An unused constructor can still contain the copy. Follow actual
            // calls from the exported entry, including same-class helpers.
            val node = ClassNode()
            ClassReader(bytes).accept(node, ClassReader.SKIP_DEBUG or ClassReader.SKIP_FRAMES)
            val methods = node.methods.associateBy { it.name to it.desc }
            val visited = mutableSetOf<Pair<String, String>>()
            fun checkWorker(key: Pair<String, String>) {
                if (!visited.add(key)) return
                for (call in methods.getValue(key).instructions.filterIsInstance<MethodInsnNode>()) {
                    assertFalse(call.owner == "java/lang/System" && call.name == "arraycopy")
                    if (call.owner == owner) checkWorker(call.name to call.desc)
                }
            }
            checkWorker(allocated.getValue("method") to allocated.getValue("descriptor"))
        }
        URLClassLoader(arrayOf(allocatedJar.toUri().toURL()), javaClass.classLoader).use { loader ->
            val worker = loader.loadClass(allocated.getValue("owner")).getMethod(allocated.getValue("method"),
                Integer.TYPE, Any::class.java)
            val item = Any()
            val first = worker.invoke(null, 5, item) as Array<*>
            val second = worker.invoke(null, 5, item) as Array<*>
            assertFalse(first === second)
            assertEquals(5, first.size)
            assertNotNull(first[0])
            assertTrue(first.all { it === first[0] })
        }

        Files.writeString(provider, source + "\n" + """
            public fun retained<A: Type>(length: Size, initial: A, next: A, slot: Index<length>): A #nothrow {
                val original = fill<A>(length, initial)
                val writable = MutableArray<A,length>(original)
                writable.setIndexed(slot, next)
                return original.getIndexed(slot)
            }
        """.trimIndent())
        val (retainedJar, retained) = publish("retained")
        assertTrue(copies(retainedJar, retained) > 0)
        URLClassLoader(arrayOf(retainedJar.toUri().toURL()), javaClass.classLoader).use { loader ->
            val worker = loader.loadClass(retained.getValue("owner")).getMethod(retained.getValue("method"),
                Integer.TYPE, Any::class.java, Any::class.java, Integer.TYPE)
            val item = Any()
            assertTrue(worker.invoke(null, 3, item, Any(), 1) === item)
        }
    }

    @Test fun dependentCallPacketsEraseRuntimeDerivedValueIndicesAcrossLibraries() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("dependent")).resolve("Buffers.lym")
        Files.writeString(provider, """
            package dependent
            import lym.collections.array.*
            import lym.core.*

            public fun create<A: Type>(size: Size, initial: A): MutableArray<A,size> #terminating #nothrow =
                makeMutableArray<A>(size, initial)

            public fun revise<A: Type, n: Size>(xs: MutableArray<A,n>, slot: Index<n>, value: A): A #terminating #nothrow {
                xs.setIndexed(slot, value)
                return xs.getIndexed(slot)
            }

            public fun capture<A: Type, n: Size>(xs: MutableArray<A,n>): Array<A,n> #terminating #nothrow = xs.snapshot()

            public fun read<n: Size, A: Type>(slot: Index<n>, value: A): A #terminating #nothrow = value
        """.trimIndent())
        val entries = listOf("dependent.create", "dependent.revise", "dependent.capture", "dependent.read")
        val (logic, library, providerNames) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("dependent.jar"), entries)
        Files.delete(provider)

        val exports = LibrarySnapshot.read(library).exports
        assertEquals("(ILjava/lang/Object;)Ljava/lang/Object;", exports.getValue(providerNames["dependent.create"]).getValue("descriptor"))
        assertEquals("(Ljava/lang/Object;ILjava/lang/Object;)Ljava/lang/Object;", exports.getValue(providerNames["dependent.revise"]).getValue("descriptor"))
        assertEquals("(Ljava/lang/Object;)Ljava/lang/Object;", exports.getValue(providerNames["dependent.capture"]).getValue("descriptor"))
        assertEquals("(ILjava/lang/Object;)Ljava/lang/Object;", exports.getValue(providerNames["dependent.read"]).getValue("descriptor"))

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("withindices")).resolve("Main.lym")
        Files.writeString(client, """
            package withindices
            import dependent.*
            import lym.collections.array.*
            import lym.core.*
            import lym.logic.Decidable

            private fun sample(size: Size, offset: Size): List<Nat> #terminating #nothrow {
                val xs = create<Nat>(size, 7)
                val alias = xs
                val oldSnapshot = capture(xs)
                return when (mutableArrayBoundsDecision(xs, offset)) {
                    case Decidable.isTrue(inside) => {
                        val slot = Index<size>(offset, inside)
                        val readValue = read<size,Nat>(slot, 13)
                        val written = revise<Nat,size>(alias, slot, 29)
                        val observed = xs.getIndexed(slot)
                        val newSnapshot = xs.snapshot()
                        xs.set(offset, 37)
                        val direct = alias.get(offset)
                        val before = oldSnapshot.getIndexed(slot)
                        val after = newSnapshot.getIndexed(slot)
                        val result: List<Nat> = [written, observed, before, after, direct, readValue, xs.size.toNat]
                        result
                    }
                    case Decidable.isFalse(_) => [xs.size.toNat]
                }
            }

            public fun main(): Pair<List<Nat>,List<Nat>> #terminating #nothrow = (sample(2,0), sample(0,0))
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("withindices.main"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("customer.jar")
        compileJvmFixtureLinkInput(checked, compilation.libraryOrigins).link(listOf(library)).writeJar(jar)
        withJvmFixture(jar) { assertEquals("([29, 29, 7, 29, 37, 13, 2], [0])", it.display()) }
    }

    @Test fun comparesIndexedAndOpaqueNominalIdentityAcrossPublishedInterfaces() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("identities")).resolve("Identity.lym")
        Files.writeString(provider, """
            package identities
            import lym.collections.array.*
            import lym.core.*

            public fun sameArrays<A: Type,n: Size,B: Type,m: Size>(
                left: MutableArray<A,n>, right: MutableArray<B,m>
            ): Bool #total = sameRef(left, right)

            public class Ticket(private var payload: Nat)

            public fun sameTickets(left: Ticket, right: Ticket): Bool #total = sameRef(left, right)
        """.trimIndent())
        val (logic, library, functions) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("identities.jar"),
            listOf("identities.sameArrays", "identities.sameTickets"))
        val sameArrays = functions["identities.sameArrays"]
        Files.delete(provider)
        val identity = LibrarySnapshot.read(library).exports.getValue(sameArrays)
        assertEquals("(Ljava/lang/Object;Ljava/lang/Object;)Z", identity.getValue("descriptor"))

        val clientRoot = root.resolve("client")
        val directory = Files.createDirectories(clientRoot.resolve("useidentity"))
        val client = directory.resolve("Main.lym")
        Files.writeString(client, """
            package useidentity
            import identities.*
            import lym.collections.array.*
            import lym.core.*

            private fun first(): Index<2> #total = Index<2>(0, True.intro)

            public fun main(): List<Bool> #nothrow {
                val live = makeMutableArray<Nat>(2, 7)
                val alias = live
                val twin = makeMutableArray<Nat>(2, 7)
                val flags = makeMutableArray<Bool>(2, false)
                val shorter = makeMutableArray<Nat>(1, 7)
                val firstEmpty = makeMutableArray<Nat>(0, 7)
                val secondEmpty = makeMutableArray<Nat>(0, 7)
                val before = sameArrays(live, alias)
                val sameContents = sameArrays(live, twin)
                live.setIndexed(first(), 19)
                val ticket = Ticket(1)
                val otherTicket = Ticket(1)
                return [before, sameArrays(live, alias), sameContents, sameArrays(live, flags),
                    sameArrays(live, shorter), sameArrays(firstEmpty, secondEmpty), sameArrays(firstEmpty, firstEmpty),
                    sameRef(ticket, ticket), sameTickets(ticket, otherTicket)]
            }
        """.trimIndent())
        val rejectedRoot = root.resolve("rejected")
        val rejected = Files.createDirectories(rejectedRoot.resolve("useidentity")).resolve("Bad.lym")
        Files.writeString(rejected, """
            package useidentity
            import lym.collections.array.*
            import lym.core.*

            public fun bad(snapshot: Array<Nat,0>): Bool #total = sameRef(snapshot, snapshot)
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use {
            val checked = it.check(listOf(client), listOf(clientRoot))
            val failure = assertFailsWith<IllegalArgumentException> { it.check(listOf(rejected), listOf(rejectedRoot)) }
            assertContains(failure.message.orEmpty(), "sameRef requires compatible checked object references")
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("useidentity.main"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("customer.jar")
        compileJvmFixtureLinkInput(checked, compilation.libraryOrigins).link(listOf(library)).writeJar(jar)
        withJvmFixture(jar) { assertEquals("[true, true, false, false, false, false, true, true, false]", it.display()) }
    }

    @Test fun publishesGenericStorageWithOnlyAConstructor() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("boxes")).resolve("Box.lym")
        Files.writeString(provider, """
            package boxes
            public type Stored(A: Type) = A
            public class Box<A: Type>(val initial: Stored<A>, var payload: Stored<A>, val tag: Nat)
        """.trimIndent())
        val interfaceFile = root.resolve("boxes.lymlib")
        val providerJar = root.resolve("boxes.jar")
        val (logicDigest, jvmDigest) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(provider), listOf(providerRoot), interfaceFile) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val templates = selected.nominalTemplates
                assertTrue(roots.isEmpty())
                assertTrue(classes.isEmpty())
                assertEquals(1, templates.size)
                val candidate = lowerLibraryToMir(roots, classes, nominalTemplates = templates)
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, candidate, classes, nominalTemplates = templates)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, providerJar, logicOrigins = selected.libraryOrigins)
            }
        }
        Files.delete(provider)
        val owner = "boxes.Box"
        val carrier = providerNominalClassEntry(owner)
        JarFile(providerJar.toFile()).use { archive ->
            val receipt = archive.getInputStream(archive.getJarEntry(JVM_TARGET_LIBRARY)).bufferedReader().use { it.readText() }
            assertFalse(receipt.lineSequence().any { it.startsWith("export.") })
            assertNotNull(archive.getJarEntry(carrier))
        }
        val providerResources = linkedJvmResources(listOf(Files.readAllBytes(providerJar)))

        fun runClient(packageName: String, body: String, argument: Int, expected: String) {
            val clientRoot = root.resolve(packageName)
            val source = Files.createDirectories(clientRoot.resolve(packageName)).resolve("Entry.lym")
            Files.writeString(source, "package $packageName\nimport boxes.Box as VendorBox\nimport boxes.Stored\n" + body.trimIndent())
            val compilation = CompilationSession(listOf(LogicLibraryInput(interfaceFile, logicDigest))).use {
                it.check(listOf(source), listOf(clientRoot))
            }
            assertNotNull(compilation.libraryOrigins[owner])
            val entry = assertNotNull(compilation.effectExecutionEntry("$packageName.entry"))
            val program = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
            val linkInput = root.resolve("$packageName-input.jar")
            val digest = compileJvmFixtureLinkInput(program, compilation.libraryOrigins).write(linkInput)
            JarFile(linkInput.toFile()).use { archive -> assertNull(archive.getJarEntry(carrier)) }
            val pending = JvmLinkInput.read(linkInput, digest)
            assertContains(assertFailsWith<KotlinBackendException> { pending.link(emptyList()) }.message.orEmpty(), owner)
            val output = root.resolve("$packageName.jar")
            pending.link(listOf(JvmLibraryInput(providerJar, jvmDigest))).writeJar(output)
            JarFile(output.toFile()).use { archive ->
                assertNull(archive.getJarEntry(carrier))
                for ((name, bytes) in providerResources) {
                    val resource = assertNotNull(archive.getJarEntry(name))
                    assertContentEquals(bytes, archive.getInputStream(resource).use { it.readBytes() })
                }
            }
            withJvmFixture(output) { runtime -> assertEquals(expected, runtime.display(argument)) }
        }

        runClient("numbers", """
            public fun entry(value: Nat): Pair<Nat, Pair<Nat, Nat>> #nothrow {
                val box = VendorBox<Nat>(value, 8, 41)
                box.payload = Nat.Succ(box.payload)
                return (box.initial, (box.payload, box.tag))
            }
        """, 5, "(5, (9, 41))")
        runClient("objects", """
            private class Cell(var value: Nat)
            public fun entry(value: Nat): Pair<Nat, Pair<Nat, Nat>> #nothrow {
                val original = Cell(5)
                val previous = Cell(17)
                val box = VendorBox<Cell>(original, previous, 43)
                box.payload = box.initial
                val alias = box.payload
                alias.value = value
                return (original.value, (previous.value, box.tag))
            }
        """, 73, "(73, (17, 43))")
    }

    @Test fun oneNominalCarrierPreservesIdentityAcrossLocalGenericCalls() {
        val providerRoot = root.resolve("provider")
        val source = Files.createDirectories(providerRoot.resolve("localbridge")).resolve("Entry.lym")
        val result = "Pair<Pair<Bool,Bool>,Pair<Pair<Nat,Nat>,Pair<Bool,Bool>>>"
        Files.writeString(source, """
            package localbridge
            import lym.core.*
            private class Cell<A: Type>(val initial: A, var current: A)
            private fun change<A: Type>(cell: Cell<A>, value: A): Cell<A> #nothrow {
                cell.current = value
                return cell
            }
            public fun entry(): $result #nothrow {
                val number = Cell<Nat>(7,5)
                val flag = Cell<Bool>(false,true)
                val changedNumber = change<Nat>(number,19)
                val changedFlag = change<Bool>(flag,false)
                return ((sameRef(number,changedNumber),sameRef(flag,changedFlag)),
                    ((number.initial,number.current),(flag.initial,flag.current)))
            }
        """.trimIndent())
        val expected = "((true, true), ((7, 19), (false, false)))"
        val standalone = root.resolve("standalone.jar")
        val checked = CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        val entry = assertNotNull(checked.effectExecutionEntry("localbridge.entry"))
        val lowered = lowerEffectToMir(entry)
        val owner = lowered.layouts.map { it.nominal.owner }.distinct().single { it.endsWith(".Cell") }
        generateJvmFixture(CheckedEffectMir.verifyErasure(entry, lowered)).compile().writeJar(standalone)
        withJvmFixture(standalone) { assertEquals(expected, it.display()) }
        JarFile(standalone.toFile()).use {
            val cell = it.entries().asSequence().single { entry -> entry.name.startsWith("localbridge/") && entry.name.endsWith(".class") }
            assertEquals(providerNominalClassEntry(owner), cell.name)
        }

        val (logic, library) = publishJvmFixtureLibrary(source, providerRoot, root.resolve("provider.jar"), listOf("localbridge.entry"))
        Files.delete(source)
        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Main.lym")
        Files.writeString(client, """
            package use
            import lym.core.*
            import localbridge.entry
            public fun main(): $result #nothrow = entry()
        """.trimIndent())
        val detached = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val target = assertNotNull(detached.effectExecutionEntry("use.main"))
        val linked = root.resolve("linked.jar")
        generateJvmFixture(CheckedEffectMir.verifyErasure(target, lowerEffectToMir(target)), listOf(library), detached.libraryOrigins)
            .compile().writeJar(linked)
        withJvmFixture(linked) { assertEquals(expected, it.display()) }
    }

    @Test fun dependentFieldsUseOneGenericCarrierInSeparateLibraries() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("boxes")).resolve("Box.lym")
        Files.writeString(provider, """
            package boxes
            import lym.core.*
            public class Box<A: Type>(var payload: A)

            public fun update(number: Box<Nat>, flag: Box<Bool>, next: Nat, enabled: Bool): Bool #nothrow {
                val previous = flag.payload
                flag.payload = enabled
                number.payload = next
                return previous
            }
        """.trimIndent())
        val providerJar = root.resolve("boxes.jar")
        val (input, published) = publishJvmFixtureLibrary(provider, providerRoot, providerJar, listOf("boxes.update")) { selected ->
            val workerEntry = assertIs<CheckedExecutable.Effect>(selected.programs.getValue(FixtureFunctions(selected.programs.keys)["boxes.update"])).entry
            val program = lowerEffectLibraryToMir(workerEntry)
            val layout = program.layouts.first()
            val changed = MirNominalLayout(layout.nominal, layout.fields, layout.exceptionMessage,
                erasedStorage = mapOf(0 to 1))
            val wrongBinder = MirProgram(program.functions, listOf(changed) + program.layouts.drop(1))
            assertContains(assertFailsWith<IllegalArgumentException> {
                CheckedEffectMir.verifyLibraryErasure(workerEntry, wrongBinder)
            }.message.orEmpty(), "changed erased constructor storage")
        }
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val source = Files.createDirectories(clientRoot.resolve("client")).resolve("Main.lym")
        Files.writeString(source, """
            package client
            import lym.core.*
            import boxes.*
            public fun main(next: Nat, initial: Bool, enabled: Bool): Pair<Bool, Pair<Nat, Bool>> #nothrow {
                val number = Box<Nat>(3)
                val flag = Box<Bool>(initial)
                val previous = update(number,flag,next,enabled)
                return (previous, (number.payload, flag.payload))
            }
        """.trimIndent())
        val checked = CompilationSession(listOf(input)).use { it.check(listOf(source), listOf(clientRoot)) }
        val entry = checkNotNull(checked.effectExecutionEntry("client.main"))
        val candidate = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val generated = generateJvmFixture(candidate, listOf(published), checked.libraryOrigins)
        val clientJar = root.resolve("client.jar")
        generated.compile().writeJar(clientJar)
        withJvmFixture(clientJar) { executable ->
            assertEquals("(true, (37, false))", executable.display(37, true, false))
            assertEquals("(false, (5, true))", executable.display(5, false, true))
        }

        JarFile(providerJar.toFile()).use { provided ->
            val carrier = provided.getJarEntry(providerNominalClassEntry("boxes.Box"))
            val bytes = provided.getInputStream(carrier).use { it.readBytes() }
            val field = ClassReader(bytes).let { carrierClass ->
                var descriptor: Pair<String, String?>? = null
                carrierClass.accept(object : ClassVisitor(Opcodes.ASM9) {
                    override fun visitField(
                        access: Int, name: String, desc: String, signature: String?, value: Any?,
                    ): FieldVisitor? {
                        if (desc == "Ljava/lang/Object;") descriptor = desc to signature
                        return null
                    }
                }, ClassReader.SKIP_CODE or ClassReader.SKIP_DEBUG or ClassReader.SKIP_FRAMES)
                descriptor
            }
            assertEquals("Ljava/lang/Object;" to "TP0;", field)
            JarFile(clientJar.toFile()).use { executable ->
                val dependency = executable.getJarEntry("META-INF/lym/launch-libraries/0.jar")
                assertContentEquals(Files.readAllBytes(providerJar), executable.getInputStream(dependency).use { it.readBytes() })
            }
        }
    }

    @Test fun independentIndexedInstancesShareTheProviderCarrierAndKeepExactSourceTypes() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("stamps")).resolve("Stamp.lym")
        Files.writeString(provider, """
            package stamps
            import lym.core.*
            public class Stamp<n: Nat>(var value: Nat)

            public fun update(first: Stamp<0>, second: Stamp<1>, number: Nat): Unit #nothrow {
                first.value = number
                second.value = 17
            }
        """.trimIndent())
        val providerJar = root.resolve("stamps.jar")
        val (input, published) = publishJvmFixtureLibrary(provider, providerRoot, providerJar, listOf("stamps.update"))
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val source = Files.createDirectories(clientRoot.resolve("client")).resolve("Main.lym")
        val clientText = """
            package client
            import lym.core.*
            import stamps.*
            public fun main(number: Nat): List<Nat> #nothrow {
                val first = Stamp<0>(3)
                val second = Stamp<1>(5)
                val local = Stamp<2>(23)
                update(first,second,number)
                return [first.value,second.value,local.value]
            }
        """.trimIndent()
        Files.writeString(source, clientText)
        val client = CompilationSession(listOf(input)).use { it.check(listOf(source), listOf(clientRoot)) }
        val entry = checkNotNull(client.effectExecutionEntry("client.main"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val generated = generateJvmFixture(checked, listOf(published), client.libraryOrigins)
        val clientJar = root.resolve("client.jar")
        generated.compile().writeJar(clientJar)
        withJvmFixture(clientJar) { assertEquals("[9, 17, 23]", it.display(9)) }

        JarFile(providerJar.toFile()).use { provided ->
            val carrier = provided.getJarEntry(providerNominalClassEntry("stamps.Stamp"))
            val descriptor = "L${carrier.name.removeSuffix(".class")};"
            val receipt = provided.getInputStream(provided.getJarEntry(JVM_TARGET_LIBRARY)).bufferedReader().use { it.readText() }
            assertContains(receipt, "descriptor=(${descriptor.repeat(2)}Ljava/math/BigInteger;)V")
            JarFile(clientJar.toFile()).use { executable ->
                val dependency = executable.getJarEntry("META-INF/lym/launch-libraries/0.jar")
                assertContentEquals(Files.readAllBytes(providerJar), executable.getInputStream(dependency).use { it.readBytes() })
                assertFalse(executable.entries().asSequence().any { it.name.startsWith("lym/generated/LymEntry\$Nominal") })
            }
        }

        Files.writeString(source, clientText.replace("update(first,second,number)", "update(second,first,number)"))
        val rejected = assertFailsWith<IllegalArgumentException> {
            CompilationSession(listOf(input)).use { it.check(listOf(source), listOf(clientRoot)) }
        }
        assertContains(rejected.message.orEmpty(), "stamps.Stamp")
    }

    @Test fun linksDifferentRecursiveMemberSignaturesAndPreservesThePeersObject() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("rounds")).resolve("Rounds.lym")
        Files.writeString(provider, """
            package rounds
            import lym.math.nat.compare.natEqual
            import lym.math.nat.compare.natPredecessor

            public class Cell(var visits: Nat, var unwinds: Nat)
            mutual {
                public fun step(cell: Cell, remaining: Nat, early: Bool): Nat {
                    if (natEqual(remaining, 0)) { return cell.visits }
                    val before = cell.visits
                    bump(early, cell, prior(remaining), before)
                    cell.unwinds = Nat.Succ(cell.unwinds)
                    return cell.visits
                }

                private fun bump(early: Bool, cell: Cell, remaining: Nat, before: Nat): Unit {
                    val next = Nat.Succ(before)
                    cell.visits = next
                    if (early && natEqual(next, 9)) { return Unit.unit }
                    val saved = step(cell, remaining, early)
                    cell.visits = saved
                }
            }
            private fun prior(value: Nat): Nat #total = natPredecessor(value)
        """.trimIndent())
        val symbol = FixtureFunctions(provider)["rounds.step"]
        val providerJar = root.resolve("rounds.jar")
        val (input, published) = publishJvmFixtureLibrary(provider, providerRoot, providerJar, listOf("rounds.step")) { selected ->
            val step = assertIs<CheckedExecutable.Effect>(selected.programs.getValue(symbol)).entry
            val bump = checkNotNull(step.calleeOf(step.executionTargets.single()))
            assertSame(step, bump.calleeOf(step.sir.name))

            val mir = lowerEffectLibraryToMir(step)
            val worker = mir.functions[mir.roots.single()]
            val callBlock = worker.blocks.single { block -> block.instructions.any { it is MirEffectInstruction.Call } }
            val call = callBlock.instructions.filterIsInstance<MirEffectInstruction.Call>().single()
            assertEquals(bump.sir.name.value, mir.functions[call.function].name)
            assertNull(call.target)
            val reverse = mir.functions[call.function].blocks.flatMap { it.instructions }
                .filterIsInstance<MirEffectInstruction.Call>().single()
            assertSame(worker, mir.functions[reverse.function])

            val swapped = MirEffectInstruction.Call(call.target, call.function,
                call.arguments.take(2) + listOf(call.arguments[3], call.arguments[2]), call.exceptional, call.publicException)
            val wrongBlocks = worker.blocks.map { block ->
                if (block !== callBlock) block else MirEffectBlock(block.id, block.parameters,
                    block.instructions.map { if (it === call) swapped else it }, block.terminator)
            }
            val wrongWorker = MirFunction(worker.name, worker.parameterTypes, worker.returnType, wrongBlocks, worker.exceptionType,
                mayEscape = worker.mayEscape, publicExceptionType = worker.publicExceptionType)
            val wrongMir = MirProgram(listOf(wrongWorker) + mir.functions.drop(1), mir.layouts)
            assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyLibraryErasure(step, wrongMir) }
                .message.orEmpty(), "changed direct call argument 3")
        }
        Files.delete(provider)
        val clientRoot = root.resolve("consumer")
        val source = Files.createDirectories(clientRoot.resolve("client")).resolve("Main.lym")
        Files.writeString(source, """
            package client
            import rounds.Cell
            import rounds.step

            public fun main(remaining: Nat, early: Bool): Pair<Nat, Pair<Nat, Nat>> {
                val cell = Cell(7, 0)
                val result = try { step(cell, remaining, early) } catch {
                    case caught: RuntimeException => 99
                }
                return (result, (cell.visits, cell.unwinds))
            }
        """.trimIndent())
        val client = CompilationSession(listOf(input)).use { it.check(listOf(source), listOf(clientRoot)) }
        val entry = checkNotNull(client.effectExecutionEntry("client.main"))
        val app = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val generated = generateJvmFixture(app, listOf(published), client.libraryOrigins)
        assertEquals(setOf(symbol), generated.checked.target.effectExternals.keys)
        assertEquals(listOf(client.declarationName("client.main").value), generated.checked.target.functions.map { it.sourceName })
        val output = root.resolve("client.jar")
        generated.compile().writeJar(output)
        withJvmFixture(output) { executable ->
            assertEquals("(7, (7, 0))", executable.display(0, false))
            assertEquals("(11, (11, 4))", executable.display(4, false))
            assertEquals("(9, (9, 2))", executable.display(4, true))
        }
    }

    @Test fun independentlyPublishedPrivateErrorsShareThePublicCatch() {
        val providerRoot = root.resolve("provider")
        fun publish(packageName: String, issue: String): Triple<LogicLibraryInput, JvmLibraryInput, String> {
            val provider = Files.createDirectories(providerRoot.resolve(packageName)).resolve("Worker.lym")
            Files.writeString(provider, """
                package $packageName
                private class $issue(): RuntimeException("$packageName")
                public fun update(value: Nat, fail: Bool): Nat {
                    if (fail) { throw $issue() }
                    return Nat.Succ(value)
                }
            """.trimIndent())
            val (logic, jvm, functions) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("$packageName.jar"),
                listOf("$packageName.update"))
            val update = functions["$packageName.update"]
            Files.delete(provider)
            return Triple(logic, jvm, update)
        }
        val (firstLogic, firstJvm, firstUpdate) = publish("first", "FirstIssue")
        val (secondLogic, secondJvm, secondUpdate) = publish("second", "SecondIssue")

        val clientRoot = root.resolve("consumer")
        val clientFile = Files.createDirectories(clientRoot.resolve("client")).resolve("Main.lym")
        Files.writeString(clientFile, """
            package client
            import first.update as firstUpdate
            import second.update as secondUpdate
            private class Progress(var value: Nat)
            public fun entry(firstFails: Bool, secondFails: Bool): Nat #nothrow {
                val progress = Progress(3)
                return try {
                    val next = firstUpdate(11, firstFails)
                    progress.value = next
                    secondUpdate(next, secondFails)
                } catch { case caught: RuntimeException => progress.value }
            }
        """.trimIndent())
        val client = CompilationSession(listOf(firstLogic, secondLogic)).use { it.check(listOf(clientFile), listOf(clientRoot)) }
        val source = checkNotNull(client.effectExecutionEntry("client.entry"))
        val mir = CheckedEffectMir.verifyErasure(source, lowerEffectToMir(source))
        val application = generateJvmFixture(mir, listOf(firstJvm, secondJvm), client.libraryOrigins)
        val externals = application.checked.target.effectExternals
        assertEquals(setOf(firstUpdate, secondUpdate), externals.keys)
        assertEquals(externals.getValue(firstUpdate).exceptionLayout, externals.getValue(secondUpdate).exceptionLayout)
        val output = root.resolve("client.jar")
        application.compile().writeJar(output)
        withJvmFixture(output) {
            assertEquals("13", it.display(false, false))
            assertEquals("3", it.display(true, false))
            assertEquals("12", it.display(false, true))
        }
    }

    @Test fun differentPublishedErrorCarriersPreserveTheExceptionAndPostWriteState() {
        val firstRoot = root.resolve("first-provider")
        val first = Files.createDirectories(firstRoot.resolve("first")).resolve("Worker.lym")
        Files.writeString(first, """
            package first
            import lym.collections.array.*
            public class Cell(var value: Nat)
            public fun update(cell: Cell, issue: RuntimeException, fail: Bool): Nat
                #reads {} #modifies { cell.value } #ensures { cell.value == result } {
                if (fail) {
                    cell.value = 11
                    throw issue
                }
                cell.value = 22
                return 22
            }
            public fun makeCell(issue: RuntimeException, fail: Bool): Cell #terminating #reads {} #modifies {} {
                if (fail) { throw issue }
                return Cell(22)
            }
            public fun putArray(xs: MutableArray<Nat,3>, i: Index<3>, n: Nat, issue: RuntimeException, fail: Bool): Nat
                #terminating #reads {} #modifies { xs[i] } #ensures { xs.getIndexed(i) == result } {
                if (fail) {
                    xs.setIndexed(i, 3)
                    throw issue
                }
                xs.setIndexed(i, n)
                return n
            }
        """.trimIndent())
        val (firstLogic, firstJvm, firstNames) = publishJvmFixtureLibrary(first, firstRoot, root.resolve("first.jar"),
            listOf("first.update", "first.makeCell", "first.putArray"))
        Files.delete(first)

        val secondRoot = root.resolve("second-provider")
        val second = Files.createDirectories(secondRoot.resolve("second")).resolve("Worker.lym")
        Files.writeString(second, """
            package second
            import first.Cell
            public class Signal(message: String): Exception(message)
            public fun update(cell: Cell, issue: Signal, value: Nat, fail: Bool): Nat
                #throws Signal #terminating #reads {} #modifies { cell.value } {
                cell.value = value
                if (fail) { throw issue }
                return 33
            }
        """.trimIndent())
        val secondSurface = root.resolve("second.lymlib")
        val secondJar = root.resolve("second.jar")
        val (secondLogic, secondJvm) = CompilationSession(listOf(firstLogic)).use { session ->
            val (logic, jvm) = session.publishExecutables(listOf(second), listOf(secondRoot), secondSurface, listOf("second.update")) { selected ->
                val programs = selected.programs.values.toList()
                val mir = lowerLibraryToMir(programs, selected.publicClasses, nominalTemplates = selected.nominalTemplates)
                val checked = CheckedExecutableMir.verifyLibraryErasure(programs, mir, selected.publicClasses,
                    nominalTemplates = selected.nominalTemplates)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, secondJar, logicOrigins = selected.libraryOrigins)
            }
            LogicLibraryInput(secondSurface, logic) to JvmLibraryInput(secondJar, jvm)
        }
        val secondUpdate = FixtureFunctions(LibrarySnapshot.read(secondJvm).exports.keys)["second.update"]
        Files.delete(second)

        val clientRoot = root.resolve("consumer")
        val source = Files.createDirectories(clientRoot.resolve("client")).resolve("Main.lym")
        val main = """
            package client
            import lym.collections.array.*
            import first.Cell
            import first.makeCell
            import first.putArray
            import first.update as firstUpdate
            import second.Signal
            import second.update as secondUpdate

            public fun route(cell: Cell, first: RuntimeException, second: Signal, firstFails: Bool, secondFails: Bool):
                Pair<Bool, Nat> #nothrow #reads { cell.value } #modifies { cell.value } {
                return try {
                    val next = firstUpdate(cell, first, firstFails)
                    Pair(false, secondUpdate(cell, second, next, secondFails))
                } catch {
                    case caught: RuntimeException => (sameRef(first, caught), cell.value)
                    case caught: Signal => (sameRef(second, caught), cell.value)
                    case other: Exception => (false, cell.value)
                }
            }

            public fun entry(firstFails: Bool, secondFails: Bool): Pair<Bool, Nat> #nothrow =
                route(Cell(3), RuntimeException("first"), Signal("second"), firstFails, secondFails)

            public fun verified(cell: Cell, first: RuntimeException, second: Signal, firstFails: Bool, secondFails: Bool): Cell
                #nothrow #terminating #modifies { cell.value } {
                return try {
                    val ignored = secondUpdate(cell, second, 33, secondFails)
                    makeCell(first, firstFails)
                } catch {
                    case failure: Exception => cell
                }
            }

            public fun verifiedHeap(xs: MutableArray<Nat,3>, i: Index<3>, cell: Cell,
                first: RuntimeException, second: Signal, firstFails: Bool, secondFails: Bool): Nat
                #nothrow #terminating #reads {} #modifies { xs[i], cell.value }
                #ensures { xs.getIndexed(i) == result } {
                return try {
                    val ignored = secondUpdate(cell, second, 33, secondFails)
                    putArray(xs, i, 7, first, firstFails)
                } catch {
                    case failure: Exception => {
                        xs.setIndexed(i, 9)
                        9
                    }
                }
            }

            public fun propagates(cell: Cell, first: RuntimeException, second: Signal, firstFails: Bool, secondFails: Bool): Nat
                #throws Signal #reads {} #modifies { cell.value } {
                val next = firstUpdate(cell, first, firstFails)
                return secondUpdate(cell, second, next, secondFails)
            }

            public fun verifiedField(cell: Cell, first: RuntimeException, second: Signal, useSecond: Bool, firstFails: Bool): Nat
                #throws Signal #reads {} #modifies { cell.value } #ensures { cell.value == result } {
                if (useSecond) { throw second }
                return firstUpdate(cell, first, firstFails)
            }
        """.trimIndent()
        Files.writeString(source, main)
        val client = CompilationSession(listOf(firstLogic, secondLogic)).use { session ->
            val compiled = session.check(listOf(source), listOf(clientRoot))
            Files.writeString(source, main + "\n" + """
                public fun unhandled(cell: Cell, issue: Signal): Nat = secondUpdate(cell, issue, 22, true)
            """.trimIndent())
            val failure = assertFailsWith<IllegalArgumentException> { session.check(listOf(source), listOf(clientRoot)) }
            assertContains(failure.message.orEmpty(), "may let 'second.Signal' escape outside the implicit RuntimeException bound")
            Files.writeString(source, main.replace("#modifies { cell.value }", "#modifies {}"))
            val write = assertFailsWith<IllegalArgumentException> { session.check(listOf(source), listOf(clientRoot)) }
            assertContains(write.message.orEmpty(), "callee #modifies is not contained in the caller's entry #modifies range")
            Files.writeString(source, main.replace("return firstUpdate(cell, first, firstFails)", """
                return try { firstUpdate(cell, first, firstFails) } catch { case caught: RuntimeException => 22 }
            """.trimIndent()))
            val recovered = assertFailsWith<IllegalArgumentException> { session.check(listOf(source), listOf(clientRoot)) }
            val verifiedName = compiled.declarationName("client.verifiedField")
            assertContains(recovered.message.orEmpty(), "program '$verifiedName' could not establish #ensures")
            assertContains(recovered.message.orEmpty(), "no established nominal field observation matches this normal exit")
            compiled
        }
        val entry = assertNotNull(client.effectExecutionEntry("client.entry"))
        assertFalse(entry.mayEscape)
        val route = assertNotNull(client.effectExecutionEntry("client.route"))
        assertNotNull(route.sourceInterface.access)
        for ((target, carrier) in listOf(firstNames["first.update"] to "RuntimeException", secondUpdate to "Exception")) {
            val imported = assertIs<CheckedExternalEffectTarget>(route.targetOf(LName(target)))
            assertEquals(LName("lym.core.$carrier"), imported.publicExceptionBound)
        }
        val verifiedHeap = assertNotNull(client.effectExecutionEntry("client.verifiedHeap"))
        assertIs<SirHeapPost>(verifiedHeap.sourceInterface.postconditions.single())
        val putArray = assertIs<CheckedExternalEffectTarget>(verifiedHeap.targetOf(LName(firstNames["first.putArray"])))
        assertIs<SirHeapPost>(putArray.sourceInterface.postconditions.single())
        val verifiedField = assertNotNull(client.effectExecutionEntry("client.verifiedField"))
        assertEquals(LymTerm.Const(LName("lym.core.Exception")), verifiedField.sir.coreErrorType)
        assertIs<SirFieldPost>(verifiedField.sourceInterface.postconditions.single())
        val fieldUpdater = assertIs<CheckedExternalEffectTarget>(verifiedField.targetOf(LName(firstNames["first.update"])))
        assertEquals(LName("lym.core.RuntimeException"), fieldUpdater.publicExceptionBound)
        assertIs<SirFieldPost>(fieldUpdater.sourceInterface.postconditions.single())
        val propagates = assertNotNull(client.effectExecutionEntry("client.propagates"))
        assertTrue(propagates.mayEscape)
        assertEquals(setOf(LName("lym.core.RuntimeException"), LName("second.Signal")),
            propagates.sourceInterface.contract.exceptions.toSet())
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val output = root.resolve("client.jar")
        compileJvmFixtureLinkInput(checked, client.libraryOrigins).link(listOf(firstJvm, secondJvm)).writeJar(output)
        withJvmFixture(output) {
            assertEquals("(true, 11)", it.display(true, false))
            assertEquals("(true, 22)", it.display(false, true))
            assertEquals("(false, 33)", it.display(false, false))
        }
    }

    @Test fun aPublishedExceptionConstructorAndCatchUseTheSameProviderObjectAfterAWrite() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("signals")).resolve("Signal.lym")
        Files.writeString(provider, """
            package signals
            public class Signal(message: String): Exception(message)
            public class Cell(var value: Nat)
            public fun stop(cell: Cell, signal: Signal, newValue: Nat): Unit #throws Signal
                #modifies { cell.value } {
                cell.value = newValue
                throw signal
            }
        """.trimIndent())
        val classEntry = providerNominalClassEntry("signals.Signal")
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("signals.jar"), listOf("signals.stop"))
        Files.delete(provider)
        assertEquals(classEntry, LibrarySnapshot.read(library).nominalClasses.getValue("signals.Signal").classEntry)

        val clientRoot = root.resolve("consumer")
        val source = Files.createDirectories(clientRoot.resolve("client")).resolve("Main.lym")
        Files.writeString(source, """
            package client
            import signals.Cell
            import signals.Signal
            import signals.stop

            public fun entry(): Pair<Bool, Nat> #nothrow {
                val cell = Cell(3)
                val signal = Signal("same object")
                return try {
                    stop(cell, signal, 41)
                    Pair(false, cell.value)
                } catch {
                    case caught: Signal => (sameRef(signal, caught), cell.value)
                    case other: Exception => (false, cell.value)
                }
            }
        """.trimIndent())
        val client = CompilationSession(listOf(logic)).use { it.check(listOf(source), listOf(clientRoot)) }
        val entry = assertNotNull(client.effectExecutionEntry("client.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val imported = checked.program.layouts.single { it.nominal.owner == "signals.Signal" }
        assertTrue(imported.isException)
        assertEquals(MirParentConstructor.Imported, imported.parentConstructor)
        assertNull(imported.exceptionMessage)

        val portable = root.resolve("client.link.jar")
        val digest = compileJvmFixtureLinkInput(checked, client.libraryOrigins).write(portable)
        JarFile(portable.toFile()).use { unlinked -> assertNull(unlinked.getJarEntry(classEntry)) }
        val output = root.resolve("client.jar")
        JvmLinkInput.read(portable, digest).link(listOf(library)).writeJar(output)
        withJvmFixture(output) { assertEquals("(true, 41)", it.display()) }
    }

    @Test fun aNoThrowEntryCatchesTheOriginalErrorFromASeparateRecursiveLibrary() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("rounds")).resolve("Walk.lym")
        Files.writeString(provider, """
            package rounds
            import lym.math.nat.compare.natEqual
            import lym.math.nat.compare.natPredecessor

            public class Progress(var marker: Nat, var resumed: Nat)
            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun walk(progress: Progress, signal: RuntimeException, remaining: Nat, abort: Bool): Nat #throws RuntimeException {
                if (natEqual(remaining, 0)) {
                    if (abort) { throw signal }
                    return progress.marker
                }
                progress.marker = Nat.Succ(progress.marker)
                val result = walk(progress, signal, prior(remaining), abort)
                progress.resumed = Nat.Succ(progress.resumed)
                return result
            }
        """.trimIndent())
        val symbol = FixtureFunctions(provider)["rounds.walk"]
        val providerJar = root.resolve("rounds.jar")
        val (input, published) = publishJvmFixtureLibrary(provider, providerRoot, providerJar, listOf("rounds.walk")) { selected ->
            assertTrue(assertIs<CheckedExecutable.Effect>(selected.programs.getValue(symbol)).entry.mayEscape)
        }
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val source = Files.createDirectories(clientRoot.resolve("client")).resolve("Main.lym")
        Files.writeString(source, """
            package client
            import rounds.Progress
            import rounds.walk

            public fun entry(remaining: Nat, abort: Bool): Pair<Nat, Pair<Nat, Nat>> #nothrow {
                val progress = Progress(17, 0)
                val signal = RuntimeException("stop")
                val result = try {
                    walk(progress, signal, remaining, abort)
                } catch { case caught: RuntimeException => {
                    val seen = progress.marker
                    progress.marker = 73
                    Nat.Succ(seen)
                } }
                return (result, (progress.marker, progress.resumed))
            }

            public fun unprotected(remaining: Nat, abort: Bool): Nat {
                val progress = Progress(17, 0)
                return walk(progress, RuntimeException("stop"), remaining, abort)
            }
        """.trimIndent())
        val client = CompilationSession(listOf(input)).use { it.check(listOf(source), listOf(clientRoot)) }
        val unprotected = checkNotNull(client.effectExecutionEntry("client.unprotected"))
        assertTrue(unprotected.mayEscape)
        assertContains(assertFailsWith<IllegalArgumentException> { lowerEffectToMir(unprotected) }.message.orEmpty(),
            "entry may let an exception escape")

        val entry = checkNotNull(client.effectExecutionEntry("client.entry"))
        assertFalse(entry.mayEscape)
        val app = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val parkedJar = Files.move(providerJar, root.resolve("unselected.jar"))
        val pending = compileJvmFixtureLinkInput(app, client.libraryOrigins)
        assertContains(assertFailsWith<KotlinBackendException> { pending.link(emptyList()) }.message.orEmpty(),
            "missing JVM implementation")
        Files.move(parkedJar, providerJar)
        val method = LibrarySnapshot.read(published).exports.getValue(symbol)
        URLClassLoader(arrayOf(providerJar.toUri().toURL()), javaClass.classLoader).use { loader ->
            val walk = loader.exportedMethod(method)
            val progress = walk.parameterTypes[0].getConstructor(BigInteger::class.java, BigInteger::class.java)
                .newInstance(BigInteger.valueOf(17), BigInteger.ZERO)
            val signal = walk.parameterTypes[1].getConstructor(String::class.java).newInstance("stop")
            val thrown = assertFailsWith<InvocationTargetException> { walk.invoke(null, progress, signal, BigInteger.TWO, true) }
            assertSame(signal, thrown.cause)
        }
        val output = root.resolve("client.jar")
        pending.link(listOf(published)).writeJar(output)
        withJvmFixture(output) { executable ->
            assertEquals("(19, (19, 2))", executable.display(2, false))
            assertEquals("(20, (73, 0))", executable.display(2, true))
        }
    }

    @Test fun checksPublishedRecursivePremisesOnTheReachedHeap() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("steps")).resolve("Walk.lym")
        Files.writeString(provider, """
            package steps
            public class Cell(var value: Nat, var resumed: Nat)
            public class GuardFailure(val marker: Nat): RuntimeException("guard failed")

            public fun walk(cell: Cell, remaining: Nat, expected: Nat, stale: Bool): Nat #throws RuntimeException
                #requires { cell.value == expected } else throw GuardFailure(17) = when (remaining) {
                    case Zero => cell.value
                    case Succ(smaller) => {
                        val next = Nat.Succ(expected)
                        cell.value = next
                        val result = walk(cell, smaller, if (stale) expected else next, stale)
                        cell.resumed = Nat.Succ(cell.resumed)
                        result
                    }
                }
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("steps.jar"), listOf("steps.walk"))
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import steps.Cell
            import steps.GuardFailure
            import steps.walk

            public fun entry(remaining: Nat, stale: Bool): Pair<Nat, Pair<Nat, Nat>> #nothrow {
                val cell = Cell(0, 0)
                val result = try { walk(cell, remaining, 0, stale) } catch {
                    case caught: GuardFailure => caught.marker
                    case other: RuntimeException => 99
                }
                return (result, (cell.value, cell.resumed))
            }
        """.trimIndent())
        val output = root.resolve("client.jar")
        val checked = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(checked.effectExecutionEntry("use.entry"))
        val mir = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        compileJvmFixtureLinkInput(mir, checked.libraryOrigins).link(listOf(library)).writeJar(output)
        withJvmFixture(output) { runtime ->
            assertEquals("(3, (3, 3))", runtime.display(3, false))
            assertEquals("(17, (1, 0))", runtime.display(3, true))
        }
    }

    @Test fun passesTheOriginalMutableObjectToASeparatelyPublishedEffectWorker() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("model")).resolve("Model.lym")
        Files.writeString(provider, """
            package model
            import lym.core.*
            public class Cell(var value: Nat)
            public class Head(var next: Cell)
            private fun prepare(value: Nat): Nat #total {
                val checked: Size = Size(value)
                return Nat.Succ(value)
            }
            public fun child(head: Head, value: Nat): Unit #nothrow #reads { head.next } #modifies { head.next.value } {
                val nextValue = prepare(value)
                head.next.value = nextValue
            }
        """.trimIndent())
        val child = FixtureFunctions(provider)["model.child"]
        val archive = root.resolve("model.lymlib")
        val providerJar = root.resolve("model.jar")

        val clientRoot = root.resolve("consumer")
        val source = Files.createDirectories(clientRoot.resolve("client")).resolve("Main.lym")
        Files.writeString(source, """
            package client
            import model.*
            fun parent(head: Head,other: Cell,value: Nat): Unit #nothrow #reads {head.next} #modifies {head.next, head.next.value} {
                child(head,value)
            }
            public fun main(value: Nat): List<Nat> #nothrow {
                val first = Cell(3)
                val second = Cell(5)
                val head = Head(first)
                parent(head,second,value)
                return [first.value,second.value]
            }
        """.trimIndent())
        val (client, published) = CompilationSession().use { session ->
            val (logic, jvm) = session.publishExecutables(listOf(provider), listOf(providerRoot), archive) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val worker = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots, classes), classes)
                assertContains(assertFailsWith<IllegalArgumentException> {
                    generateJvmFixture(worker)
                }.message.orEmpty(), "no checked application entry")
                publishJvmInterfaceLibrary(worker, selected.logicSha256, providerJar, logicOrigins = selected.libraryOrigins)
            }
            Files.delete(provider)
            // Publication retains the checked Prelude for the session. The client imports the thin interface.
            session.replaceLibraries(listOf(LogicLibraryInput(archive, logic)))
            session.check(listOf(source), listOf(clientRoot)) to JvmLibraryInput(providerJar, jvm)
        }
        val installed = checkNotNull(client.effectExecutionEntry("client.main"))
        val app = CheckedEffectMir.verifyErasure(installed, lowerEffectToMir(installed))
        assertTrue(app.program.functions.single { it.name == child }.importedInterface)
        val link = compileJvmFixtureLinkInput(app, client.libraryOrigins)
        val output = root.resolve("client.jar")
        link.link(listOf(published)).writeJar(output)
        withJvmFixture(output) { executable ->
            assertEquals("[9, 5]", executable.display(8))
            val overflow = 2147483648L
            val error = assertFailsWith<LymExecutionError> { executable.call(overflow) }
            assertContains(error.message.orEmpty(), "Size $overflow exceeds native capacity")
        }

        val shared = JarFile(providerJar.toFile()).use { provided ->
            val receipt = provided.getInputStream(provided.getJarEntry(JVM_TARGET_LIBRARY)).bufferedReader().useLines { lines ->
                lines.filter(String::isNotBlank).associate { it.substringBefore('=') to it.substringAfter('=') }
            }
            JarFile(output.toFile()).use { executable ->
                val metadata = executable.getInputStream(executable.getJarEntry(JVM_METADATA_FILE))
                    .bufferedReader().use { it.readText() }
                assertContains(metadata, "$JVM_LINKED_LIBRARY_COUNT=1\n")
                assertContains(metadata, "runtime.lym=lym-runtime\n")
                val entry = executable.getInputStream(executable.getJarEntry("lym/generated/LymEntry.class")).use { it.readBytes() }
                val call = Triple(receipt.getValue("export.0.owner").replace('.', '/'),
                    receipt.getValue("export.0.method"), receipt.getValue("export.0.descriptor"))
                val clientCalls = staticCalls(entry)
                assertContains(clientCalls, call)
                assertTrue(clientCalls.none { it.first == call.first && it != call })
                val providerClass = provided.getInputStream(provided.getJarEntry("${call.first}.class")).use { it.readBytes() }
                val pure = Triple(call.first, "prepare", "(Ljava/math/BigInteger;)Ljava/math/BigInteger;")
                assertContains(staticCalls(providerClass), pure)
                val dependency = executable.getJarEntry("META-INF/lym/launch-libraries/0.jar")
                assertContentEquals(Files.readAllBytes(providerJar), executable.getInputStream(dependency).use { it.readBytes() })
                val expected = setOf("model/Cell.class", "model/Head.class")
                val carriers = provided.entries().asSequence().filter {
                    it.name.startsWith("model/") && it.name.endsWith(".class") && '$' !in it.name
                }.toList()
                assertEquals(expected, carriers.mapTo(mutableSetOf()) { it.name })
                for (carrier in carriers) {
                    assertContentEquals(provided.getInputStream(carrier).use { it.readBytes() },
                        executable.getInputStream(executable.getJarEntry(carrier.name)).use { it.readBytes() })
                }
                carriers.first().name
            }
        }
        val altered = root.resolve("changed.jar")
        val changedDigest = overwriteSharedClass(providerJar, shared, altered)
        assertContains(assertFailsWith<KotlinBackendException> {
            link.link(listOf(JvmLibraryInput(altered, changedDigest)))
        }.message.orEmpty(), "public JVM ABI digest differs")
    }

    private fun staticCalls(bytes: ByteArray): List<Triple<String, String, String>> = buildList {
        ClassReader(bytes).accept(object : ClassVisitor(Opcodes.ASM9) {
            override fun visitMethod(
                access: Int, name: String, descriptor: String, signature: String?, exceptions: Array<out String>?,
            ): MethodVisitor = object : MethodVisitor(Opcodes.ASM9) {
                override fun visitMethodInsn(opcode: Int, owner: String, name: String, descriptor: String, isInterface: Boolean) {
                    if (opcode == Opcodes.INVOKESTATIC) add(Triple(owner, name, descriptor))
                }
            }
        }, ClassReader.SKIP_DEBUG or ClassReader.SKIP_FRAMES)
    }

    @Test fun callsOneOpenSortExportWithDataAndErasedInstances() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("sorts")).resolve("Functions.lym")
        Files.writeString(provider, """
            package sorts
            import lym.core.*
            universe u

            public fun apply<S: Sort u>(value: S, action: S -> Nat): Nat #total = action(value)
            public fun feed<S: Sort u>(make: Nat -> S, consume: S -> Nat, seed: Nat): Nat #total = consume(make(seed))
            public fun restore<S: Sort u>(action: S -> Nat): S -> Nat #total = action
            public fun knownProof<P: Prop>(evidence: P, action: P -> Nat): Nat #total = action(evidence)
        """.trimIndent())
        val providerNames = FixtureFunctions(provider)
        val surface = root.resolve("sorts.lymlib")
        val library = root.resolve("sorts.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(provider), listOf(providerRoot), surface) { selected ->
                val roots = selected.programs.values.toList()
                val candidate = lowerLibraryToMir(roots)
                val knownProof = candidate.functions.single { it.name == providerNames["sorts.knownProof"] }
                assertEquals(listOf(MirCallable(null, MirBuiltinScalars.naturalType)), knownProof.ordinaryParameterTypes)
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, candidate)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, library)
            }
        }
        val providerLibrary = JvmLibraryInput(library, jvm)
        val exports = LibrarySnapshot.read(providerLibrary).exports
        assertEquals(listOf("sorts.apply", "sorts.feed", "sorts.knownProof", "sorts.restore").mapTo(mutableSetOf(), providerNames::get), exports.keys)
        Files.delete(provider)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import lym.core.*
            import lym.math.nat.plus
            import lym.math.nat.times
            import sorts.*
            universe u

            public fun forward<S: Sort u>(value: S, action: S -> Nat): Nat #total = apply.{u}<S>(value, action)
            private fun proofItems(): List.{0}<True> #total = [True.intro]
            private fun nonempty(xs: List.{0}<True>): Nat #total = when (xs) {
                case List.nil => 0
                case List.cons(_, _) => 1
            }

            public fun entry(value: Nat): Nat #nothrow {
                val ordinary = apply.{1}<Nat>(value, { argument: Nat -> Nat.Succ(argument) })
                val proven = apply.{1}<True>(True.intro, { _: True -> value })
                val composed = feed.{0}<True>({ _: Nat -> True.intro }, { _: True -> Nat.Succ(value) }, 19)
                val composedAgain = feed.{0}<True>({ _: Nat -> True.intro }, { _: True -> value }, 20)
                val restored = restore.{0}<True>({ _: True -> Nat.Succ(Nat.Succ(value)) })
                val items = proofItems()
                val present = apply.{1}<List.{0}<True>>(items, { xs: List.{0}<True> -> nonempty(xs) })
                val known = knownProof<True>(True.intro, { _: True -> value })
                val summary = plus(plus(times(ordinary, 1000), times(proven, 100)), plus(times(composed, 10), restored(True.intro)))
                return plus(summary, plus(present, plus(known, composedAgain)))
            }
        """.trimIndent())
        val clientNames = FixtureFunctions(client)
        val clientJar = root.resolve("client.jar")
        val (_, clientJvm) = CompilationSession(listOf(LogicLibraryInput(surface, logic))).use { publisher ->
            publisher.publishExecutables(listOf(client), listOf(clientRoot), root.resolve("client.lymlib")) { selected ->
                val roots = selected.programs.values.toList()
                val candidate = lowerLibraryToMir(roots)
                val apply = candidate.functions.withIndex().single { it.value.name == providerNames["sorts.apply"] }
                assertTrue(apply.value.importedInterface)
                val forwarding = assertIs<MirValue.Call>(candidate.functions.single { it.name == clientNames["use.forward"] }.returnExpression)
                assertEquals(apply.index, forwarding.target)
                assertEquals(mapOf(0 to MirTypeParameter(0)), forwarding.typeArguments)
                assertEquals(listOf(MirValue.Parameter(0), MirValue.Parameter(1)), forwarding.arguments)
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, candidate)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, clientJar, listOf(providerLibrary), selected.libraryOrigins)
            }
        }
        val clientExports = LibrarySnapshot.read(JvmLibraryInput(clientJar, clientJvm)).exports
        JarFile(clientJar.toFile()).use { archive ->
            val entries = archive.entries().asSequence().filter { it.name.endsWith(".class") }.toList()
            val placeholder = entries.single { "\$ErasedCallable" in it.name }.name.removeSuffix(".class")
            var uses = 0
            for (file in entries.filterNot { it.name == "$placeholder.class" }) {
                val bytes = archive.getInputStream(file).use { it.readBytes() }
                ClassReader(bytes).accept(object : ClassVisitor(Opcodes.ASM9) {
                    override fun visitMethod(
                        access: Int, name: String, descriptor: String, signature: String?, exceptions: Array<out String>?,
                    ): MethodVisitor = object : MethodVisitor(Opcodes.ASM9) {
                        override fun visitTypeInsn(opcode: Int, type: String) {
                            assertFalse(opcode == Opcodes.NEW && type == placeholder)
                        }

                        override fun visitFieldInsn(opcode: Int, owner: String, name: String, descriptor: String) {
                            if (opcode == Opcodes.GETSTATIC && owner == placeholder && name == "INSTANCE") uses++
                        }
                    }
                }, ClassReader.SKIP_DEBUG or ClassReader.SKIP_FRAMES)
            }
            assertEquals(2, uses)
        }
        URLClassLoader(arrayOf(clientJar.toUri().toURL(), library.toUri().toURL()), javaClass.classLoader).use { loader ->
            val entry = clientExports.getValue(clientNames["use.entry"])
            val method = loader.loadClass(entry.getValue("owner")).getMethod(entry.getValue("method"), BigInteger::class.java)
            assertEquals(8804.toBigInteger(), method.invoke(null, 7.toBigInteger()))

            val open = clientExports.getValue(clientNames["use.forward"])
            val relay = loader.exportedMethod(open)
            assertEquals(Any::class.java, relay.parameterTypes.first())
            for (value in listOf(7.toBigInteger(), Unit)) {
                val callback = Proxy.newProxyInstance(loader, arrayOf(relay.parameterTypes[1])) { _, _, arguments ->
                    assertSame(value, arguments.single())
                    BigInteger.ONE
                }
                assertEquals(BigInteger.ONE, relay.invoke(null, value, callback))
            }
        }
    }

    @Test fun instantiatesAnOpenParentFromThePublishedClass() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("parent")).resolve("Base.lym")
        Files.writeString(provider, """
            package parent
            import lym.core.*
            universe u
            public open class Base<A: Type u>(val marker: A, var current: A)
            public class Child(value: Nat, var visits: Nat): Base<Nat>(value,value)
            public fun update(child: Child,next: Nat): Nat #nothrow
                #reads {} #modifies {child.current} #ensures {child.current == result} {
                val alias: Base<Nat> = child
                alias.current = next
                return next
            }
        """.trimIndent())
        val surface = root.resolve("base.lymi")
        val jar = root.resolve("base.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(provider), listOf(providerRoot), surface) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val templates = selected.nominalTemplates
                val candidate = lowerLibraryToMir(roots, classes, nominalTemplates = templates)
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, candidate, classes, nominalTemplates = templates)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, jar, logicOrigins = selected.libraryOrigins)
            }
        }
        Files.delete(provider)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("caller")).resolve("Entry.lym")
        val source = """
            package caller
            import lym.core.*
            import parent.*
            public fun readBack(child: Child,next: Nat): Nat #nothrow
                #reads {child.current} #modifies {child.current} #ensures {child.current == result} {
                val _ = update(child,next)
                return child.current
            }
            public fun entry(value: Nat): List<Nat> #nothrow {
                val child = Child(value,Nat.Zero)
                val idle = Child(11,7)
                val alias: Base<Nat> = child
                child.current = 13
                val before = alias.current
                alias.current = 17
                val after = child.current
                child.visits = Nat.Succ(child.visits)
                val written = readBack(child,19)
                return [alias.marker,before,after,alias.current,child.visits,idle.current,written]
            }
        """.trimIndent()
        Files.writeString(client, source)
        CompilationSession(listOf(LogicLibraryInput(surface, logic))).use { compiler ->
            val compiled = compiler.check(listOf(client), listOf(clientRoot))
            val read = compiled.declarationName("caller.readBack")
            val module = compiled.modules.single { read in it.exports }
            val replay = module.replayDependencies(read)
            assertContains(replay.certificates.keys, read.child("\$ensures\$0"))
            val entry = assertNotNull(compiled.effectExecutionEntry("caller.entry"))
            val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
            val output = root.resolve("client.jar")
            generateJvmFixture(checked, listOf(JvmLibraryInput(jar, jvm)), compiled.libraryOrigins).compile().writeJar(output)
            withJvmFixture(output) { assertEquals("[9, 13, 17, 19, 1, 11, 19]", it.display(9)) }

            Files.writeString(client, source.replace("val alias: Base<Nat>", "val alias: Base<Bool>"))
            val wrongParent = assertFailsWith<RuntimeException> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(wrongParent.message.orEmpty(), "type mismatch")
            Files.writeString(client, source.replace("#modifies {child.current}", "#modifies {child.visits}"))
            val wrongField = assertFailsWith<RuntimeException> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(wrongField.message.orEmpty(), "callee #modifies is not contained")
        }
    }

    @Test fun forwardsGenericHeapCallsToThePublishedWorker() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("boxes")).resolve("Box.lym")
        Files.writeString(provider, """
            package boxes
            import lym.core.*
            universe u
            public class Box<A: Type u>(var value: A)
            public inductive class Stored<A: Type, x: A>(value: A, same: value == x): Type
            public fun store<A: Type>(box: Box<A>, next: A): Stored<A,next> #terminating #nothrow
                #reads {} #modifies {box.value}
                #ensures {result.value == next} by proof { @exact(result.same) } {
                box.value = next
                return Stored<A,next>(next,eqRefl(next))
            }
            public fun update<A: Type u>(box: Box<A>, next: A): A #terminating #nothrow
                #reads {} #modifies {box.value} #ensures {box.value == result} {
                box.value = next
                return next
            }
        """.trimIndent())
        val surface = root.resolve("boxes.lymi")
        val jar = root.resolve("boxes.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(provider), listOf(providerRoot), surface) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val templates = selected.nominalTemplates
                val candidate = lowerLibraryToMir(roots, classes, nominalTemplates = templates)
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, candidate, classes, nominalTemplates = templates)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, jar, logicOrigins = selected.libraryOrigins)
            }
        }
        Files.delete(provider)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Main.lym")
        Files.writeString(client, """
            package use
            import lym.core.*
            import boxes.*
            universe u
            public fun relay<A: Type u>(box: Box<A>, next: A): A #terminating #nothrow
                #reads {} #modifies {box.value} #ensures {box.value == result} = update(box,next)
            public fun entry(): Pair<Pair<Nat,Bool>,Pair<Nat,Bool>> #nothrow {
                val natural = Box<Nat>(0)
                val boolean = Box<Bool>(false)
                val before = (relay(natural,9),relay(boolean,true))
                val first = store(natural,11)
                val second = store(boolean,false)
                return (before,(first.value,second.value))
            }
        """.trimIndent())
        val compiled = CompilationSession(listOf(LogicLibraryInput(surface, logic))).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compiled.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val output = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(JvmLibraryInput(jar, jvm)), compiled.libraryOrigins).compile().writeJar(output)
        withJvmFixture(output) { assertEquals("((9, true), (11, false))", it.display()) }
    }

    @Test fun publishesOneEffectEntryForOpenSort() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("effectsorts")).resolve("Functions.lym")
        Files.writeString(provider, """
            package effectsorts
            import lym.core.*
            universe u

            public class Cell(var value: Nat)
            public fun writeAndReturn<A: Sort u>(cell: Cell, value: A, next: Nat): A
                #nothrow #requires static { valid: next == next } #reads {} #modifies {cell.value} {
                cell.value = next
                return value
            }
        """.trimIndent())
        val surface = root.resolve("effectsorts.lymlib")
        val jar = root.resolve("effectsorts.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(provider), listOf(providerRoot), surface) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots, classes), classes)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, jar, logicOrigins = selected.libraryOrigins)
            }
        }
        val writeAndReturn = FixtureFunctions(provider)["effectsorts.writeAndReturn"]
        Files.delete(provider)
        val library = JvmLibraryInput(jar, jvm)
        assertEquals(setOf(writeAndReturn), LibrarySnapshot.read(library).exports.keys)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("caller")).resolve("Entry.lym")
        Files.writeString(client, """
            package caller
            import lym.core.*
            import effectsorts.*

            public fun entry(value: Nat): Pair<Nat, Pair<Nat, Nat>> #nothrow {
                val cell = Cell(0)
                val alias = cell
                val data = writeAndReturn.{1}<Nat>(cell, value, 11) using (valid = eqRefl(11))
                val first = alias.value
                val checked = writeAndReturn.{1}<True>(cell, True.intro, 29) using (valid = eqRefl(29))
                return (data, (first, alias.value))
            }
        """.trimIndent())
        val compiled = CompilationSession(listOf(LogicLibraryInput(surface, logic))).use {
            it.check(listOf(client), listOf(clientRoot))
        }
        val entry = assertNotNull(compiled.effectExecutionEntry("caller.entry"))
        val candidate = lowerEffectToMir(entry)
        val worker = candidate.functions.withIndex().single { it.value.name == writeAndReturn }
        assertTrue(worker.value.importedInterface)
        val calls = candidate.functions.single { it.name == entry.sir.name.value }.blocks.flatMap { it.instructions }
            .filterIsInstance<MirEffectInstruction.Call>().filter { it.function == worker.index }
        assertEquals(2, calls.size)
        assertNotNull(calls[0].target)
        assertNull(calls[1].target)
        assertEquals(MirValue.ErasedOperand, calls[1].arguments[1])
        val checked = CheckedEffectMir.verifyErasure(entry, candidate)
        val output = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compiled.libraryOrigins).compile().writeJar(output)
        withJvmFixture(output) { assertEquals("(7, (11, 29))", it.display(7)) }
    }

    @Test fun callsOnePublishedGenericClosureAbiInBothDirections() {
        val providerRoot = root.resolve("provider")
        val source = Files.createDirectories(providerRoot.resolve("higher")).resolve("Functions.lym")
        Files.writeString(source, """
            package higher
            public class Counter(var value: Nat)
            public class Box<A: Type>(var value: A)

            public fun counterIdentity(): (formal: Counter) -> Counter #total = { actual: Counter -> actual }
            public fun boxIdentity(): (formal: Box<Nat>) -> Box<Nat> #total = { actual: Box<Nat> -> actual }
            public fun keep<A: Type, B: Type>(operation: A -> A -> B): A -> A -> B #total = operation
            public fun apply<A: Type, B: Type>(operation: A -> B, input: A): B #total {
                val closure: A -> B = { argument: A -> operation(argument) }
                return closure(input)
            }
            private fun observe<T: Type>(callback: (T -> T) -> Bool): Bool #total = callback({ value: T -> value })
            public fun preserveFlag<A: Type>(flag: Bool): Bool #total {
                val callback: (A -> A) -> Bool = { ignored -> flag }
                return observe<A>(callback)
            }
            public fun applyAndCount<A: Type, B: Type>(operation: A -> B, input: A, cell: Counter, next: Nat): B
                #nothrow #reads {} #modifies {cell.value} {
                cell.value = next
                return operation(input)
            }
        """.trimIndent())
        val providerNames = FixtureFunctions(source)
        val surface = root.resolve("higher.lymlib")
        val library = root.resolve("higher.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(source), listOf(providerRoot), surface) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val templates = selected.nominalTemplates
                val candidate = lowerLibraryToMir(roots, classes, nominalTemplates = templates)
                val preserveFlag = candidate.functions.single { it.name == providerNames["higher.preserveFlag"] }
                assertEquals(setOf(0), preserveFlag.typeBinders)
                assertEquals(listOf(MirBuiltinScalars.booleanType), preserveFlag.ordinaryParameterTypes)
                assertEquals(MirBuiltinScalars.booleanType, preserveFlag.ordinaryReturnType)
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, candidate, classes, nominalTemplates = templates)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, library, logicOrigins = selected.libraryOrigins)
            }
        }
        Files.delete(source)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import higher.Box
            import higher.Counter
            import higher.apply
            import higher.applyAndCount
            import higher.boxIdentity
            import higher.counterIdentity
            import higher.keep
            import higher.preserveFlag

            private fun relay<A: Type, B: Type>(input: A, captured: B): B #total {
                val closure: A -> A -> B = { first: A -> { second: A -> captured } }
                val restored = keep(closure)
                val partial = restored(input)
                return apply(partial, input)
            }

            private fun capture(value: Nat): Bool -> Nat #total = { flag: Bool ->
                if (flag) value else Nat.Succ(Nat.Succ(value))
            }
            public fun entry(value: Nat, enabled: Bool): Pair<Nat, Pair<Bool, Pair<Nat, Nat>>> #nothrow {
                val cell = Counter(0)
                val other = Counter(0)
                val closure = capture(value)
                val reply = applyAndCount(closure, enabled, cell, Nat.Succ(value))
                val alias = apply(counterIdentity(), other)
                alias.value = Nat.Succ(cell.value)
                val box = Box<Nat>(0)
                val boxedAlias = applyAndCount(boxIdentity(), box, cell, cell.value)
                boxedAlias.value = other.value
                val preserved = preserveFlag<Nat>(enabled)
                return (relay(false, reply), (relay(value, preserved), (cell.value, box.value)))
            }
        """.trimIndent())
        val output = root.resolve("client.jar")
        val providers = listOf(JvmLibraryInput(library, jvm))
        CompilationSession(listOf(LogicLibraryInput(surface, logic))).use { session ->
            val compilation = session.check(listOf(client), listOf(clientRoot))
            val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
            val candidate = lowerEffectToMir(entry)
            for (name in listOf("higher.apply", "higher.applyAndCount", "higher.keep")) {
                assertTrue(candidate.functions.single { it.name == providerNames[name] }.importedInterface)
            }
            val preserveFlag = candidate.functions.withIndex().single { it.value.name == providerNames["higher.preserveFlag"] }
            assertTrue(preserveFlag.value.importedInterface)
            assertEquals(setOf(0), preserveFlag.value.typeBinders)
            val preserveCall = candidate.functions[candidate.roots.single()].blocks.flatMap { it.instructions }
                .filterIsInstance<MirEffectInstruction.Bind>().mapNotNull { it.value as? MirValue.Call }
                .single { it.target == preserveFlag.index }
            assertTrue(preserveCall.typeArguments.isEmpty())
            val nominalFactory = candidate.functions.single { it.name == providerNames["higher.counterIdentity"] }
            assertTrue(nominalFactory.importedInterface)
            val callable = assertIs<MirCallable>(nominalFactory.returnType)
            val counter = MirNominalType("higher.Counter")
            assertEquals(counter, callable.parameter)
            assertEquals(counter, callable.result)
            val genericFactory = candidate.functions.single { it.name == providerNames["higher.boxIdentity"] }
            assertTrue(genericFactory.importedInterface)
            val boxCallback = assertIs<MirCallable>(genericFactory.returnType)
            val box = assertIs<MirNominalType>(boxCallback.parameter)
            assertEquals("higher.Box", box.owner)
            assertNotNull(box.instance)
            assertEquals(box, boxCallback.result)
            val checked = CheckedEffectMir.verifyErasure(entry, candidate)
            compileJvmFixtureLinkInput(checked, compilation.libraryOrigins).link(providers).writeJar(output)
        }
        withJvmFixture(output) { runtime ->
            assertEquals("(17, (true, (18, 19)))", runtime.display(17, true))
            assertEquals("(7, (false, (6, 7)))", runtime.display(5, false))
        }
    }

    @Test fun linksOneCarrierForGenericRecursiveVariants() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("chains")).resolve("Chain.lym")
        Files.writeString(provider, """
            package chains
            public inductive class Chain<A: Type>: Type {
                case empty: Chain<A>
                case link(first: A, second: A, tail: Chain<A>): Chain<A>
            }

            public fun prepend<A: Type>(first: A, second: A, tail: Chain<A>): Chain<A> #total =
                Chain.link<A>(first, second, tail)

            public fun counted<A: Type>(chain: Chain<A>, count: Nat): Pair<Chain<A>,Nat> #nothrow = (chain,count)

            public fun select<A: Type>(chain: Chain<A>, right: Bool, fallback: A): A #total = when (chain) {
                case Chain.empty => fallback
                case Chain.link(first, second, tail) => if (right) second else first
            }
        """.trimIndent())
        val surface = root.resolve("chains.lymlib")
        val providerJar = root.resolve("chains.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(provider), listOf(providerRoot), surface) { selected ->
                val roots = selected.programs.values.toList()
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots))
                publishJvmInterfaceLibrary(checked, selected.logicSha256, providerJar)
            }
        }
        val providerNames = FixtureFunctions(provider)
        Files.delete(provider)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import chains.*
            import lym.math.nat.plus
            import lym.math.nat.times

            public fun entry(right: Bool): Pair<Bool, Pair<Nat, Chain<Nat>>> #nothrow {
                val flags = prepend<Bool>(true, false, Chain.empty<Bool>)
                val values = prepend<Nat>(4, 9, Chain.link<Nat>(35, 70, Chain.empty<Nat>))
                val selected: Nat = when (values) {
                    case Chain.empty => 0
                    case Chain.link(first, second, tail) =>
                        plus(plus(times(first, 100), times(second, 10)), select<Nat>(tail, right, 0))
                }
                val report = counted<Nat>(values,selected)
                return (select<Bool>(flags, right, false), (report.second, report.first))
            }
        """.trimIndent())
        val output = root.resolve("client.jar")
        CompilationSession(listOf(LogicLibraryInput(surface, logic))).use { session ->
            val compilation = session.check(listOf(client), listOf(clientRoot))
            val source = assertNotNull(compilation.effectExecutionEntry("use.entry"))
            val candidate = lowerEffectToMir(source)
            for (name in listOf("chains.prepend", "chains.select")) {
                assertTrue(candidate.functions.single { it.name == providerNames[name] }.importedInterface)
            }
            val checked = CheckedEffectMir.verifyErasure(source, candidate)
            compileJvmFixtureLinkInput(checked, compilation.libraryOrigins)
                .link(listOf(JvmLibraryInput(providerJar, jvm))).writeJar(output)
        }
        withJvmFixture(output) { runtime ->
            val chain = "Chain.link(4, 9, Chain.link(35, 70, Chain.empty))"
            assertEquals("(true, (525, $chain))", runtime.display(false))
            assertEquals("(false, (560, $chain))", runtime.display(true))
        }

        JarFile(providerJar.toFile()).use { providerArchive ->
            val internalName = "chains/Chain"
            providerArchive.assertVariantClasses(internalName, "empty", "link")
            val linkCase = assertNotNull(providerArchive.getJarEntry("$internalName\$link.class"))
            val bytes = providerArchive.getInputStream(linkCase).use { it.readBytes() }
            val storage = buildMap {
                ClassReader(bytes).accept(object : ClassVisitor(Opcodes.ASM9) {
                    override fun visitField(
                        access: Int, name: String, descriptor: String, signature: String?, value: Any?,
                    ): FieldVisitor? {
                        put(name, descriptor)
                        return null
                    }
                }, ClassReader.SKIP_CODE or ClassReader.SKIP_DEBUG or ClassReader.SKIP_FRAMES)
            }
            assertEquals(mapOf("f0" to "Ljava/lang/Object;", "f1" to "Ljava/lang/Object;", "f2" to "L$internalName;"), storage)
            JarFile(output.toFile()).use { executable ->
                executable.assertVariantClasses(internalName, "empty", "link")
                assertContentEquals(bytes, executable.getInputStream(executable.getJarEntry(linkCase.name)).use { it.readBytes() })
            }
        }
    }

    @Test fun linksOnePreludeListCarrierForAClientDefinedElement() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("listapi")).resolve("Lists.lymx")
        Files.writeString(provider, """
            package listapi
            import lym.core.*
            import lym.collections.listAppend
            universe u

            public fun concatenate<A: Type u>(left: List<A>, right: List<A>): List<A> = listAppend(left, right)
            public fun firstOr<A: Type u>(values: List<A>, fallback: A): A = when (values) {
                case List.nil => fallback
                case List.cons(head, tail) => head
            }
        """.trimIndent())
        val interfaceFile = root.resolve("lists.lymlib")
        val providerJar = root.resolve("lists.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(provider), listOf(providerRoot), interfaceFile) { selected ->
                val roots = selected.programs.values.toList()
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots))
                publishJvmInterfaceLibrary(checked, selected.logicSha256, providerJar)
            }
        }
        val providerNames = FixtureFunctions(provider)
        Files.delete(provider)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import lym.core.*
            import lym.collections.listDrop
            import listapi.*

            private inductive class Badge(code: Nat, approved: Bool): Type
            private class Cell(var value: Nat)

            public fun entry(flag: Bool): Pair<Bool, List<Nat>> #nothrow {
                val flags = concatenate<Bool>([flag], [false])
                val badges = concatenate<Badge>([Badge(8, true), Badge(13, false)], [Badge(21, true)])
                val fallback = Badge(0, false)
                val first = firstOr<Badge>(badges, fallback)
                val second = firstOr<Badge>(listDrop(badges, 1), fallback)
                val third = firstOr<Badge>(listDrop(badges, 2), fallback)
                val original = Cell(3)
                val tail = Cell(5)
                val missing = Cell(7)
                val cells = concatenate<Cell>([original], [tail])
                val selected = firstOr<Cell>(cells, missing)
                selected.value = 34
                when (cells) {
                    case List.nil => {}
                    case List.cons(head, rest) => { head.value = Nat.Succ(head.value) }
                }
                return (firstOr<Bool>(flags, false), [first.code, second.code, third.code, original.value, tail.value, missing.value])
            }
        """.trimIndent())
        val output = root.resolve("client.jar")
        CompilationSession(listOf(LogicLibraryInput(interfaceFile, logic))).use { session ->
            val compilation = session.check(listOf(client), listOf(clientRoot))
            val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
            val candidate = lowerEffectToMir(entry)
            for (name in listOf("listapi.concatenate", "listapi.firstOr")) {
                assertTrue(candidate.functions.single { it.name == providerNames[name] }.importedInterface)
            }
            val checked = CheckedEffectMir.verifyErasure(entry, candidate)
            compileJvmFixtureLinkInput(checked, compilation.libraryOrigins)
                .link(listOf(JvmLibraryInput(providerJar, jvm))).writeJar(output)
        }
        withJvmFixture(output) { runtime ->
            assertEquals("(true, [8, 13, 21, 35, 5, 7])", runtime.display(true))
            assertEquals("(false, [8, 13, 21, 35, 5, 7])", runtime.display(false))
        }

        JarFile(providerJar.toFile()).use { providerArchive ->
            providerArchive.assertVariantClasses("lym/core/List", "nil", "cons")
            val case = assertNotNull(providerArchive.getJarEntry("lym/core/List\$cons.class"))
            JarFile(output.toFile()).use { linked ->
                linked.assertVariantClasses("lym/core/List", "nil", "cons")
                assertContentEquals(providerArchive.getInputStream(case).use { it.readBytes() },
                    linked.getInputStream(assertNotNull(linked.getJarEntry(case.name))).use { it.readBytes() })
            }
        }
    }

    @Test fun linksPreludeOptionAndResultFromActualIndexAndFloatOperations() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("fallback")).resolve("Fallback.lymx")
        Files.writeString(provider, """
            package fallback
            import lym.core.*
            universe u, v

            public fun optionValue<A: Type u>(reply: Option<A>, default: A): A = when (reply) {
                case Option.some(value) => value
                case Option.none => default
            }

            public fun resultValue<A: Type u, E: Type v>(reply: Result<A, E>, default: A): A = when (reply) {
                case Result.ok(value) => value
                case Result.err(_) => default
            }

            public fun resultError<A: Type u, E: Type v>(reply: Result<A, E>, default: E): E = when (reply) {
                case Result.ok(_) => default
                case Result.err(error) => error
            }
        """.trimIndent())
        val surface = root.resolve("fallback.lymlib")
        val library = root.resolve("fallback.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(provider), listOf(providerRoot), surface) { selected ->
                val roots = selected.programs.values.toList()
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots))
                publishJvmInterfaceLibrary(checked, selected.logicSha256, library)
            }
        }
        val providerNames = FixtureFunctions(provider)
        Files.delete(provider)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import fallback.*
            import lym.collections.*
            import lym.core.*
            import lym.text.*

            public fun entry(hasValues: Bool, text: String, index: Nat, value: Float64):
                Pair<Pair<Nat, Nat>, Pair<Nat, Int>> #nothrow {
                val xs: List<Nat> = if (hasValues) [31, 32] else []
                val offset = Size(index)
                val found = optionValue<Nat>(xs.getOrNone(offset), 42)
                val letter = optionValue<Char>(text.getOrNone(offset), 'Q')
                val conversion = float64ToNatExact(value)
                val converted = resultValue<Nat, Float64IntegerFailure>(conversion, 58)
                val problem = resultError<Nat, Float64IntegerFailure>(conversion, Float64IntegerFailure.nan)
                val truncated: Int = when (problem) {
                    case Float64IntegerFailure.fractional(integer) => integer
                    case _ => 0
                }
                return ((found, charCode(letter)), (converted, truncated))
            }
        """.trimIndent())
        val output = root.resolve("client.jar")
        CompilationSession(listOf(LogicLibraryInput(surface, logic))).use { session ->
            val compilation = session.check(listOf(client), listOf(clientRoot))
            val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
            val candidate = lowerEffectToMir(entry)
            for (name in listOf("fallback.optionValue", "fallback.resultValue", "fallback.resultError")) {
                assertTrue(candidate.functions.single { it.name == providerNames[name] }.importedInterface)
            }
            val checked = CheckedEffectMir.verifyErasure(entry, candidate)
            compileJvmFixtureLinkInput(checked, compilation.libraryOrigins)
                .link(listOf(JvmLibraryInput(library, jvm))).writeJar(output)
        }
        withJvmFixture(output) { runtime ->
            assertEquals("((31, 55357), (26, 0))", runtime.display(true, "😀", 0, 26.0))
            assertEquals("((42, 81), (58, 3))", runtime.display(false, "A", 1, 3.5))
        }
    }

    @Test fun traversesWithThePublishedViewAndDependentPull() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("pullapi")).resolve("Pull.lym")
        Files.writeString(provider, """
            package pullapi
            import lym.core.*
            import lym.math.nat.order.*
            import lym.program.iteration.*

            public class Cell(var visits: Nat)
            public ghost fun spec(): TraversalSpec.{0, 0}<Nat> #transparent =
                TraversalSpec.{0, 0}<Nat>(Nat, 2, { before, item, after -> item == Nat.Succ(after) }, { at -> natLe(0, at) })
            public ghost fun advances(next: Bool, at: Bool): Prop #transparent = True

            private fun positions(finalPosition: Nat): TraversalPositions.{0, 0, 0}<Nat, spec(), Bool, advances> #total =
                TraversalPositions.{0, 0, 0}<Nat, spec(), Bool, advances>(
                    false, { at -> if (at) finalPosition else 2 }, eqRefl<Nat>(2))

            public fun openView(cell: Cell, finalPosition: Nat): EffectTraversalView.{0, 0, 0, 0}<Cell, Nat, spec(), Bool, advances> #nothrow =
                EffectTraversalView.{0, 0, 0, 0}<Cell, Nat, spec(), Bool, advances>(cell, positions(finalPosition))

            private fun reply(model: Bool -> Nat, at: Bool): SpecifiedPull.{0, 0, 0}<Nat, spec(), Bool, model, advances, at> #total =
                if (at) SpecifiedPull.end.{0, 0, 0}<Nat, spec(), Bool, model, advances, at>(leZero(model(at)))
                else {
                    val item = Nat.Succ(model(true))
                    SpecifiedPull.item.{0, 0, 0}<Nat, spec(), Bool, model, advances, at>(
                        item, true, True.intro, eqRefl(item))
                }

            public fun next(this: EffectTraversalView.{0, 0, 0, 0}<Cell, Nat, spec(), Bool, advances>, at: Bool):
                SpecifiedPull.{0, 0, 0}<Nat, spec(), Bool, this.positions.model, advances, at> #nothrow {
                val cell = this.receiver
                cell.visits = Nat.Succ(cell.visits)
                return reply(this.positions.model, at)
            }
        """.trimIndent())
        val surface = root.resolve("pull.lymlib")
        val providerJar = root.resolve("pull.jar")
        val (logicDigest, jvmDigest) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(provider), listOf(providerRoot), surface) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots, classes), classes)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, providerJar, logicOrigins = selected.libraryOrigins)
            }
        }
        val openView = FixtureFunctions(provider)["pullapi.openView"]
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import lym.core.*
            import lym.math.nat.order.natLe
            import lym.program.iteration.*
            import pullapi.*

            private theorem completionAt(position: Nat, evidence: natLe(0, position)): True by proof { @exact(True.intro) }

            public fun entry(stop: Bool, finalPosition: Nat): Pair<Nat, Pair<Nat, Nat>> #nothrow {
                val cell = Cell(0)
                val view = openView(cell, finalPosition)
                var previous: Nat = 0
                var nextPosition: Nat = 0
                for (item in view) progress (_, before) yield (following, valid) done (finished)
                    #exits { True } by proof { @exact(completionAt(before, finished)) } {
                    check { item == Nat.Succ(following) } by proof { @exact(valid) }
                    previous = before
                    nextPosition = following
                    if (stop) {
                        check { True } by proof { @exact(True.intro) }
                        break
                    }
                }
                return (previous, (nextPosition, cell.visits))
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(LogicLibraryInput(surface, logicDigest))).use {
            it.check(listOf(client), listOf(clientRoot))
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        assertTrue(checked.program.functions.single { it.name == openView }.importedInterface)
        val link = compileJvmFixtureLinkInput(checked, compilation.libraryOrigins)
        val jar = root.resolve("client.jar")
        link.link(listOf(JvmLibraryInput(providerJar, jvmDigest))).writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(2, (7, 2))", runtime.display(false, 7))
            assertEquals("(2, (11, 1))", runtime.display(true, 11))
        }
        JarFile(providerJar.toFile()).use { providerArchive ->
            val view = assertNotNull(providerArchive.getJarEntry(providerNominalClassEntry("lym.program.iteration.EffectTraversalView")))
            val viewStorage = buildMap {
                ClassReader(providerArchive.getInputStream(view).use { it.readBytes() }).accept(object : ClassVisitor(Opcodes.ASM9) {
                    override fun visitField(
                        access: Int, name: String, descriptor: String, signature: String?, value: Any?,
                    ): FieldVisitor? {
                        if (name == "s0" || name == "s1") put(name, descriptor)
                        return null
                    }
                }, ClassReader.SKIP_CODE or ClassReader.SKIP_DEBUG or ClassReader.SKIP_FRAMES)
            }
            assertEquals(mapOf("s0" to "Ljava/lang/Object;", "s1" to "Ljava/lang/Object;"), viewStorage)
            val pull = "lym/program/iteration/SpecifiedPull\$sXNZ"
            providerArchive.assertVariantClasses(pull, "end", "item")
            val pairs = providerArchive.entries().asSequence().filter { it.name.startsWith("lym/abi/Pair\$") }.toList()
            assertTrue(pairs.isNotEmpty(), "missing published pair carrier")
            val shared = pairs + providerArchive.entries().asSequence().filter { it.name.startsWith(pull) }
            JarFile(jar.toFile()).use { linked ->
                for (carrier in shared + view) {
                    val installed = assertNotNull(linked.getJarEntry(carrier.name))
                    assertContentEquals(providerArchive.getInputStream(carrier).use { it.readBytes() },
                        linked.getInputStream(installed).use { it.readBytes() })
                }
            }
        }
    }

    @Test fun aPublishedGenericConstructorKeepsPrivateStorageInTheLinkedProvider() {
        val providerRoot = root.resolve("provider")
        val source = Files.createDirectories(providerRoot.resolve("boxes")).resolve("Vault.lym")
        val surface = root.resolve("vault.lymlib")
        val constructor = "boxes.Vault.\$construct"
        fun publish(field: String): Pair<String, JvmLibraryInput> {
            Files.writeString(source, """
                package boxes
                public class Vault<A: Type>(private var left: A, private var right: A) {
                    public fun exchange(value: A): A #nothrow {
                        val old = this.$field
                        this.$field = value
                        return old
                    }
                }
            """.trimIndent())
            val jar = root.resolve("vault-$field.jar")
            val (logic, jvm) = CompilationSession().use { publisher ->
                publisher.publishExecutables(listOf(source), listOf(providerRoot), surface) { selected ->
                    assertEquals(setOf(constructor, "boxes.Vault.exchange"), selected.programs.keys)
                    val roots = selected.programs.values.toList()
                    val classes = selected.publicClasses
                    val templates = selected.nominalTemplates
                    val candidate = lowerLibraryToMir(roots, classes, nominalTemplates = templates)
                    val checked = CheckedExecutableMir.verifyLibraryErasure(roots, candidate, classes, nominalTemplates = templates)
                    publishJvmInterfaceLibrary(checked, selected.logicSha256, jar, logicOrigins = selected.libraryOrigins)
                }
            }
            return logic to JvmLibraryInput(jar, jvm)
        }
        val (logic, original) = publish("left")
        val (replacementInterface, replacement) = publish("right")
        assertEquals(logic, replacementInterface)
        Files.delete(source)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import boxes.Vault
            public inductive class Token(payload: Nat)
            private type View(A: Type) = Vault<A>
            private fun identity<A: Type>(value: View<A>): View<A> #nothrow = value
            public fun entry(): Pair<Bool, Pair<Bool, Pair<Nat, Nat>>> #nothrow {
                val flags = Vault<Bool>(right = true, left = false)
                val alias = identity<Bool>(flags)
                val before = flags.exchange(true)
                val after = alias.exchange(false)
                val tokens = Vault(right = Token(19), left = Token(4))
                val previous = tokens.exchange(Token(25))
                val current = tokens.exchange(Token(55))
                return (before, (after, (previous.payload, current.payload)))
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(LogicLibraryInput(surface, logic))).use {
            it.check(listOf(client), listOf(clientRoot))
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val portable = root.resolve("vault-client.link.jar")
        val digest = compileJvmFixtureLinkInput(checked, compilation.libraryOrigins).write(portable)
        JarFile(portable.toFile()).use { unlinked ->
            assertNull(unlinked.getJarEntry(providerNominalClassEntry("boxes.Vault")))
        }
        val link = JvmLinkInput.read(portable, digest)
        val cases = listOf("(false, (true, (4, 25)))" to original, "(true, (true, (19, 25)))" to replacement)
        for ((index, case) in cases.withIndex()) {
            val (target, provider) = case
            val jar = root.resolve("vault-client-$index.jar")
            link.link(listOf(provider)).writeJar(jar)
            withJvmFixture(jar) { runtime -> assertEquals(target, runtime.display()) }
        }
    }

    @Test fun aGenericMemberLinksOneWorkerAndKeepsTheOriginalReceiver() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("boxes")).resolve("Box.lym")
        Files.writeString(provider, """
            package boxes
            public class Box<A: Type>(var kept: A, var spare: A) {
                public fun exchange(value: A): A #nothrow {
                    val old = this.kept
                    this.kept = value
                    return old
                }
            }
        """.trimIndent())
        val surface = root.resolve("boxes.lymlib")
        val library = root.resolve("boxes.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(provider), listOf(providerRoot), surface) { selected ->
                val roots = selected.programs.values.toList()
                val classes = selected.publicClasses
                val templates = selected.nominalTemplates
                assertEquals(setOf("boxes.Box.exchange"), selected.programs.keys)
                val candidate = lowerLibraryToMir(roots, classes, nominalTemplates = templates)
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, candidate, classes, nominalTemplates = templates)
                publishJvmInterfaceLibrary(checked, selected.logicSha256, library, logicOrigins = selected.libraryOrigins)
            }
        }
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lym")
        Files.writeString(client, """
            package use
            import boxes.Box
            public inductive class Token(value: Nat)
            public fun entry(): Pair<Bool, Pair<Bool, Pair<Nat, Nat>>> #nothrow {
                val flags = Box<Bool>(false, true)
                val alias = flags
                val initial = flags.exchange(true)
                val updated = alias.exchange(false)
                val tokens = Box<Token>(Token(4), Token(666))
                val before = tokens.exchange(Token(19))
                val after = tokens.exchange(Token(25))
                return (initial, (updated, (before.value, after.value)))
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(LogicLibraryInput(surface, logic))).use {
            it.check(listOf(client), listOf(clientRoot))
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        compileJvmFixtureLinkInput(checked, compilation.libraryOrigins)
            .link(listOf(JvmLibraryInput(library, jvm))).writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(false, (true, (4, 19)))", runtime.display())
        }
    }

    @Test fun aSeparatelyPublishedEffectWorkerCallsTheClientsCapturedFunction() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("callbacks")).resolve("Callbacks.lym")
        Files.writeString(provider, """
            package callbacks
            public class Cell<A: Type>(var state: A)
            public fun applySaved(cell: Cell<Bool>, callback: Bool -> Nat, flag: Bool): Nat #nothrow {
                cell.state = flag
                val state = cell.state
                return callback(state)
            }
        """.trimIndent())
        val symbol = FixtureFunctions(provider)["callbacks.applySaved"]
        val providerJar = root.resolve("callbacks.jar")
        val (input, published) = publishJvmFixtureLibrary(provider, providerRoot, providerJar, listOf("callbacks.applySaved"))
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val clientFile = Files.createDirectories(clientRoot.resolve("client")).resolve("Main.lym")
        Files.writeString(clientFile, """
            package client
            import callbacks.*
            private fun make(saved: Nat): Bool -> Nat #total = { flag: Bool -> if (flag) saved else 0 }
            public fun main(flag: Bool): Pair<Nat,Nat> #nothrow {
                val cell = Cell<Bool>(false)
                val first = make(11)
                val second = make(17)
                val left = applySaved(cell, first, flag)
                val right = applySaved(cell, second, flag)
                return (left, right)
            }
        """.trimIndent())
        val client = CompilationSession(listOf(input)).use { it.check(listOf(clientFile), listOf(clientRoot)) }
        val entry = checkNotNull(client.effectExecutionEntry("client.main"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val generated = generateJvmFixture(checked, listOf(published), client.libraryOrigins)
        val obsoleteReceipt = root.resolve("obsolete-receipt.jar")
        val obsoleteDigest = rewriteJar(providerJar, obsoleteReceipt) { files ->
            val receipt = files.getValue(JVM_TARGET_LIBRARY).decodeToString()
            files[JVM_TARGET_LIBRARY] = receipt.replace(Regex("(?m)^format=.*$"), "format=2").encodeToByteArray()
        }
        assertContains(assertFailsWith<IllegalArgumentException> {
            generateJvmFixture(checked, listOf(JvmLibraryInput(obsoleteReceipt, obsoleteDigest)), client.libraryOrigins)
        }.message.orEmpty(), "unsupported JVM library receipt")
        assertEquals(setOf(symbol), generated.checked.target.effectExternals.keys)
        val output = root.resolve("client.jar")
        generated.compile().writeJar(output)
        withJvmFixture(output) {
            assertEquals("(11, 17)", it.display(true))
            assertEquals("(0, 0)", it.display(false))
        }

        val shared = generated.valueAbi.classes.keys.single()
        assertEquals("lym/abi/Fn\$ZN.class", shared)
        val providerSnapshot = LibrarySnapshot.read(published)
        val receipt = providerSnapshot.exports.getValue(symbol)
        val nominal = providerNominalClassEntry("callbacks.Cell")
        val descriptor = "(L${nominal.removeSuffix(".class")};L${shared.removeSuffix(".class")};Z)Ljava/math/BigInteger;"
        assertEquals(descriptor, receipt.getValue("descriptor"))
        val target = Triple(receipt.getValue("owner").replace('.', '/'), receipt.getValue("method"), descriptor)
        JarFile(output.toFile()).use { executable ->
            val entryBytes = executable.getInputStream(executable.getJarEntry("lym/generated/LymEntry.class")).use { it.readBytes() }
            assertEquals(2, staticCalls(entryBytes).count { it == target })
            assertContentEquals(providerSnapshot.classes.getValue(shared),
                executable.getInputStream(executable.getJarEntry(shared)).use { it.readBytes() })
        }
        val changed = root.resolve("changed-callbacks.jar")
        val changedDigest = overwriteSharedClass(providerJar, shared, changed)
        assertContains(assertFailsWith<KotlinBackendException> {
            generateJvmFixture(checked, listOf(JvmLibraryInput(changed, changedDigest)), client.libraryOrigins)
        }.message.orEmpty(), "public JVM ABI digest differs")
    }

    @Test fun aSeparatelyPublishedEffectWorkerReturnsItsCapturedFunction() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("closures")).resolve("Closures.lym")
        Files.writeString(provider, """
            package closures
            public class Cell<A: Type>(var state: A)
            private fun capture(saved: Nat): Bool -> Nat #total = { flag: Bool -> if (flag) saved else 0 }
            public fun snapshot(cell: Cell<Nat>): Bool -> Nat #nothrow {
                val saved = cell.state
                cell.state = 17
                return capture(saved)
            }
        """.trimIndent())
        val symbol = FixtureFunctions(provider)["closures.snapshot"]
        val providerJar = root.resolve("closures.jar")
        val (input, published) = publishJvmFixtureLibrary(provider, providerRoot, providerJar, listOf("closures.snapshot")) { selected ->
            val worker = assertIs<CheckedExecutable.Effect>(selected.programs.getValue(symbol)).entry
            val program = lowerEffectLibraryToMir(worker)
            val result = program.functions[program.roots.single()].returnType
            assertContains(assertFailsWith<IllegalArgumentException> {
                lowerJvmCommandResult(result, defaultJvmTarget(JvmStaticMethod("example.Closure", "snapshot")))
            }.message.orEmpty(), "no host result adapter for a function value")
        }
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val clientFile = Files.createDirectories(clientRoot.resolve("client")).resolve("Main.lym")
        Files.writeString(clientFile, """
            package client
            import closures.*
            public fun main(flag: Bool): Pair<Nat, Pair<Nat, Nat>> #nothrow {
                val cell = Cell<Nat>(9)
                val readSaved = snapshot(cell)
                val after = cell.state
                cell.state = 73
                return (readSaved(flag), (after, cell.state))
            }
        """.trimIndent())
        val client = CompilationSession(listOf(input)).use { it.check(listOf(clientFile), listOf(clientRoot)) }
        val entry = checkNotNull(client.effectExecutionEntry("client.main"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val generated = generateJvmFixture(checked, listOf(published), client.libraryOrigins)
        assertEquals(setOf(symbol), generated.checked.target.effectExternals.keys)
        val output = root.resolve("client.jar")
        generated.compile().writeJar(output)
        withJvmFixture(output) {
            assertEquals("(9, (17, 73))", it.display(true))
            assertEquals("(0, (17, 73))", it.display(false))
        }

        val shared = generated.valueAbi.classes.keys.single()
        assertEquals("lym/abi/Fn\$ZN.class", shared)
        val providerSnapshot = LibrarySnapshot.read(published)
        val receipt = providerSnapshot.exports.getValue(symbol)
        val nominal = providerNominalClassEntry("closures.Cell")
        val descriptor = "(L${nominal.removeSuffix(".class")};)L${shared.removeSuffix(".class")};"
        assertEquals(descriptor, receipt.getValue("descriptor"))
        assertContentEquals(generated.valueAbi.classes.getValue(shared), providerSnapshot.classes.getValue(shared))
        JarFile(output.toFile()).use { executable ->
            val entryBytes = executable.getInputStream(executable.getJarEntry("lym/generated/LymEntry.class")).use { it.readBytes() }
            val call = Triple(receipt.getValue("owner").replace('.', '/'), receipt.getValue("method"), descriptor)
            assertEquals(1, staticCalls(entryBytes).count { it == call })
        }
        val changed = root.resolve("changed-closure-result.jar")
        val changedDigest = overwriteSharedClass(providerJar, shared, changed)
        assertContains(assertFailsWith<KotlinBackendException> {
            generateJvmFixture(checked, listOf(JvmLibraryInput(changed, changedDigest)), client.libraryOrigins)
        }.message.orEmpty(), "public JVM ABI digest differs")
    }
}
