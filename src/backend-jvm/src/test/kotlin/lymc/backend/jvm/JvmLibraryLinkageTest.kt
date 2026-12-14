package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarFile
import lymc.artifact.ArtifactIdentity
import lymc.backend.jvm.application.JvmLibraryInput
import lymc.backend.jvm.application.JvmLinkInput
import lymc.backend.jvm.application.LibrarySnapshot
import lymc.backend.jvm.application.publishJvmInterfaceLibrary
import lymc.backend.jvm.ir.JvmValue
import lymc.compiler.backend.KotlinBackendException
import lymc.compiler.backend.writeJvmArchive
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.bound
import lymc.core.type
import lymc.erasure.lowerToMir
import lymc.installation.CheckedModule
import lymc.installation.ModuleInstallation
import lymc.installation.InstallationTransaction
import lymc.launcher.JVM_TARGET_LIBRARY
import lymc.sir.SirFunction
import lymc.sir.SirValue
import lymc.translation.validation.CheckedMir
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class JvmLibraryLinkageTest {
    @TempDir lateinit var root: Path

    private val selected = LName("provider.select")

    private val helper = LName("provider.helper")

    private val entry = LName("client.entry")

    private val logicIdentity = ArtifactIdentity.content(byteArrayOf(1)).hex

    @Test fun targetCallsThePublishedMethodAndKeepsItsPrivateHelperInTheDependency() {
        val (provider, client) = programs()
        val provided = root.resolve("provider.jar")
        val digest = publishJvmInterfaceLibrary(provider, logicIdentity, provided)
        val generated = generateJvmFixture(
            client, listOf(JvmLibraryInput(provided, digest)), mapOf(selected.value to logicIdentity),
        )
        val target = generated.checked.target
        assertEquals(listOf(entry.value), target.functions.map { it.sourceName })
        val external = target.externals.single()
        assertEquals(external.method, assertIs<JvmValue.Call>(target.entry.returnExpression).method)
        val output = root.resolve("client.jar")
        generated.compile().writeJar(output)
        JarFile(output.toFile()).use { archive ->
            val dependency = archive.getJarEntry("META-INF/lym/launch-libraries/0.jar")
            assertContentEquals(Files.readAllBytes(provided), archive.getInputStream(dependency).use { it.readBytes() })
            val owner = external.method.className.replace('.', '/')
            assertEquals("provider/\$Fns", owner)
            assertTrue(archive.entries().asSequence().none { it.name == "$owner.class" || it.name.startsWith("$owner\$") })
        }
    }

    @Test fun linksASecondaryLibraryAndReplacesItsTransitiveImplementation() {
        val bool = CorePrelude.BOOL
        val domain = LymTerm.Const(bool)
        val middle = LName("middle.forward")
        val middleIdentity = ArtifactIdentity.content(byteArrayOf(2)).hex
        val origins = mapOf(selected.value to logicIdentity, middle.value to middleIdentity)
        val installation = ModuleInstallation()
        val basis = installation.install("basis") {
            inductive(UncheckedInductive(bool, type(0), listOf(
                UncheckedConstructor(bool.child("false"), domain), UncheckedConstructor(bool.child("true"), domain),
            )))
        }
        fun provider(name: String, result: Boolean, parameters: List<LymTerm> = listOf(domain)): CheckedModule =
            installation.install(name, listOf(basis)) {
                val value = bool.child(result.toString())
                publish(SirFunction(selected, emptyList(), parameters, domain, SirValue.Constructor(bool, value), 0),
                    LymTerm.Const(value))
            }
        fun call(name: LName) = SirValue.Call(name, emptyList(), emptyList(), listOf(SirValue.Local(0)))
        fun invocation(name: LName) = LymTerm.App(LymTerm.Const(name), bound(0))
        fun archive(
            name: String, module: CheckedModule, symbol: LName, dependencies: List<JvmLibraryInput> = emptyList(),
        ): JvmLibraryInput {
            val file = root.resolve("$name.jar")
            return JvmLibraryInput(file, publishJvmInterfaceLibrary(checkedMir(module, symbol), origins.getValue(symbol.value),
                file, dependencies, origins))
        }

        val first = provider("first", false)
        val original = archive("first", first, selected)
        val dependency = installation.imported("api", first, listOf(basis))
        val forwarding = installation.install("forwarding", listOf(basis, dependency)) {
            publish(SirFunction(middle, emptyList(), listOf(domain), domain, call(selected), 0), invocation(selected))
        }
        val forward = archive("forwarding", forwarding, middle, listOf(original))
        JarFile(forward.file.toFile()).use { jar ->
            val receipt = jar.getInputStream(jar.getJarEntry(JVM_TARGET_LIBRARY)).use { it.readAllBytes().decodeToString() }
            assertContains(receipt, "requires.${selected.value}=$logicIdentity:")
            assertEquals(1, jar.entries().asSequence().count { it.name.endsWith(".class") })
        }
        val api = installation.imported("bridge", forwarding, listOf(basis, dependency))
        val consumer = installation.install("consumer", listOf(basis, api)) {
            publish(SirFunction(entry, emptyList(), listOf(domain), domain, call(middle), 0), invocation(middle))
        }
        val input = checkedMir(consumer, entry)
        assertContains(assertFailsWith<KotlinBackendException> {
            generateJvmFixture(input, listOf(forward), origins)
        }.message.orEmpty(), "missing JVM dependency '$selected'")
        assertContains(assertFailsWith<KotlinBackendException> {
            generateJvmFixture(input, listOf(forward, original), origins + (selected.value to middleIdentity))
        }.message.orEmpty(), "differs from the selected logical interface")
        val pending = root.resolve("consumer-link-input.jar")
        val pendingDigest = compileJvmFixtureLinkInput(input, origins).write(pending)
        val compiled = JvmLinkInput.read(pending, pendingDigest).link(listOf(original, forward))
        val replacement = archive("second", provider("second", true), selected)
        val wrongAbi = archive("wrong", provider("wrong", true, emptyList()), selected)
        assertContains(assertFailsWith<KotlinBackendException> {
            compiled.relink(listOf(forward, wrongAbi))
        }.message.orEmpty(), "differs from its required public interface or ABI")

        val independent = installation.install("independent", listOf(basis)) {
            publish(SirFunction(middle, emptyList(), listOf(domain), domain, SirValue.Local(0), 0), bound(0))
        }
        val independentJar = archive("independent", independent, middle)
        val before = root.resolve("consumer-before.jar")
        val after = root.resolve("consumer-after.jar")
        val withoutDependency = root.resolve("consumer-independent.jar")
        val reopened = JvmLinkInput.read(before, compiled.writeJar(before))
        reopened.link(listOf(forward, replacement)).writeJar(after)
        reopened.link(listOf(independentJar)).writeJar(withoutDependency)
        fun clientClasses(file: Path): Map<String, ByteArray> = JarFile(file.toFile()).use { jar ->
            jar.entries().asSequence().filter { it.name.endsWith(".class") }.associate { entry ->
                entry.name to jar.getInputStream(entry).use { it.readAllBytes() }
            }
        }
        val unlinkedClasses = clientClasses(pending)
        for (file in listOf(before, after, withoutDependency)) {
            val linkedClasses = clientClasses(file)
            assertEquals(unlinkedClasses.keys, linkedClasses.keys)
            for ((name, bytes) in unlinkedClasses) assertContentEquals(bytes, linkedClasses.getValue(name), name)
        }
        for ((file, result) in listOf(before to "false", after to "true", withoutDependency to "true")) {
            withJvmFixture(file) { assertEquals(result, it.display(true)) }
        }
    }

    @Test fun aPinnedJarWithTheSameParameterAndResultLayoutsNeedsTheSelectedPublicInterface() {
        val (provider, client) = programs()
        val path = root.resolve("different.jar")
        val otherIdentity = ArtifactIdentity.content(byteArrayOf(2)).hex
        val digest = publishJvmInterfaceLibrary(provider, otherIdentity, path)
        assertContains(assertFailsWith<KotlinBackendException> {
            generateJvmFixture(client, listOf(JvmLibraryInput(path, digest)), mapOf(selected.value to logicIdentity))
        }.message.orEmpty(), "public interface or ABI differs for '$selected'")
    }

    @Test fun anAuthenticatedLibraryStillNeedsTheCurrentTargetAndCompilerAbi() {
        val (provider, _) = programs()
        val published = root.resolve("provider.jar")
        val digest = publishJvmInterfaceLibrary(provider, logicIdentity, published)
        assertEquals(setOf(selected.value), LibrarySnapshot.read(JvmLibraryInput(published, digest)).exports.keys)
        val files = JarFile(published.toFile()).use { archive ->
            archive.entries().asSequence().associate { it.name to archive.getInputStream(it).use { input -> input.readBytes() } }
        }
        val receipt = files.getValue(JVM_TARGET_LIBRARY).decodeToString().lineSequence().filter { it.isNotEmpty() }
            .associate { it.substringBefore('=') to it.substringAfter('=') }
        assertEquals("", receipt.getValue("export.0.shared"))
        val noSharedClasses = ArtifactIdentity.build("v0.43 JVM library classes") { count(0) }
        fun rejected(key: String, fields: Map<String, String>, contents: Map<String, ByteArray> = files): String {
            val encoded = fields.entries.joinToString("\n", postfix = "\n") { "${it.key}=${it.value}" }.encodeToByteArray()
            val incompatible = root.resolve("provider-$key.jar")
            val hash = writeJvmArchive(incompatible, contents + (JVM_TARGET_LIBRARY to encoded))
            return assertFailsWith<KotlinBackendException> {
                LibrarySnapshot.read(JvmLibraryInput(incompatible, hash))
            }.message.orEmpty()
        }
        val noClasses = files.filterKeys { !it.endsWith(".class") }
        assertContains(rejected("missing", receipt + ("classes" to noSharedClasses.hex), noClasses), "missing published JVM owner")
        for ((key, previous) in listOf("target" to "25", "kotlin" to "2.0.0", "descriptor" to "()V")) {
            val changed = receipt.toMutableMap()
            changed["export.0.$key"] = previous
            changed["export.0.abi"] = ArtifactIdentity.build("JVM library exported ABI") {
                text(changed.getValue("interface"))
                for (field in listOf("symbol", "owner", "method", "hint", "descriptor", "generic", "target", "kotlin")) {
                    text(changed.getValue("export.0.$field"))
                }
                hash(noSharedClasses)
            }.hex
            val message = rejected(key, changed)
            assertContains(message, if (key == "descriptor") "lacks the checked JVM descriptor" else "unsupported JVM ABI for '$selected'")
            assertContains(message, previous)
        }
    }

    @Test fun separatelyPublishedLibrariesPassAClosureAndRetainItsActualCapture() {
        val factory = LName("factory.capture")
        val consumer = LName("consumer.apply")
        val bool = CorePrelude.BOOL
        val domain = LymTerm.Const(bool)
        val callback = LymTerm.Pi(domain, domain)
        val yes = bool.child("true")
        val installation = ModuleInstallation()
        val basis = installation.install("basis") {
            inductive(UncheckedInductive(bool, type(0), listOf(
                UncheckedConstructor(bool.child("false"), domain), UncheckedConstructor(yes, domain),
            )))
        }
        val factoryModule = installation.install("factory", listOf(basis)) {
            val closure = SirValue.Lambda(listOf(domain), SirValue.Local(0))
            publish(SirFunction(factory, emptyList(), listOf(domain), callback, closure, 0), LymTerm.Lam(domain, bound(1)))
        }
        val consumerModule = installation.install("consumer", listOf(basis)) {
            val body = SirValue.Apply(SirValue.Local(0), listOf(SirValue.Local(1)))
            publish(SirFunction(consumer, emptyList(), listOf(callback, domain), domain, body, 0), LymTerm.App(bound(1), bound(0)))
        }
        val factoryApi = installation.imported("factory-api", factoryModule, listOf(basis))
        val consumerApi = installation.imported("consumer-api", consumerModule, listOf(basis))
        val client = installation.install("client", listOf(basis, factoryApi, consumerApi)) {
            val closure = SirValue.Call(factory, emptyList(), emptyList(), listOf(SirValue.Local(0)))
            val arguments = listOf(closure, SirValue.Constructor(bool, yes))
            val body = SirValue.Call(consumer, emptyList(), emptyList(), arguments)
            publish(SirFunction(entry, emptyList(), listOf(domain), domain, body, 0),
                apply(consumer, LymTerm.App(LymTerm.Const(factory), bound(0)), LymTerm.Const(yes)))
        }
        val factoryJar = root.resolve("factory.jar")
        val consumerJar = root.resolve("consumer.jar")
        val factoryIdentity = logicIdentity
        val consumerIdentity = ArtifactIdentity.content(byteArrayOf(2)).hex
        val factoryDigest = publishJvmInterfaceLibrary(checkedMir(factoryModule, factory), factoryIdentity, factoryJar)
        val consumerDigest = publishJvmInterfaceLibrary(checkedMir(consumerModule, consumer), consumerIdentity, consumerJar)
        val origins = mapOf(factory.value to factoryIdentity, consumer.value to consumerIdentity)
        val clientMir = checkedMir(client, entry)
        val provided = listOf(JvmLibraryInput(factoryJar, factoryDigest), JvmLibraryInput(consumerJar, consumerDigest))
        val generated = generateJvmFixture(clientMir, provided, origins)
        assertEquals(listOf(entry.value), generated.checked.target.functions.map { it.sourceName })
        assertEquals(2, generated.checked.target.externals.size)

        val shared = generated.valueAbi.classes.keys.single()
        JarFile(factoryJar.toFile()).use { first ->
            JarFile(consumerJar.toFile()).use { second ->
                val factoryClass = first.getInputStream(first.getJarEntry(shared)).use { it.readBytes() }
                val consumerClass = second.getInputStream(second.getJarEntry(shared)).use { it.readBytes() }
                assertContentEquals(factoryClass, consumerClass)
            }
        }
        val sources = root.resolve("sources")
        generated.writeSources(sources)
        assertContains(Files.readString(sources.resolve("lym-jvm.properties")), "runtime.lym=lym-runtime\n")
        assertContentEquals(generated.valueAbi.classes.getValue(shared),
            Files.readAllBytes(sources.resolve("callable-abi").resolve(shared)))
        val output = root.resolve("client.jar")
        generated.compile().writeJar(output)
        withJvmFixture(output) {
            assertEquals("false", it.display(false))
            assertEquals("true", it.display(true))
        }

        val changed = root.resolve("changed.jar")
        val changedDigest = overwriteSharedClass(factoryJar, shared, changed)
        val changedInputs = listOf(JvmLibraryInput(changed, changedDigest), provided[1])
        assertContains(assertFailsWith<KotlinBackendException> {
            generateJvmFixture(clientMir, changedInputs, origins)
        }.message.orEmpty(), "public JVM ABI digest differs")
    }

    private fun checkedMir(module: CheckedModule, name: LName): CheckedMir {
        val prepared = checkNotNull(module.programOf(name)).prepare()
        return CheckedMir.verifyErasure(prepared, lowerToMir(prepared))
    }

    private fun programs(): Pair<CheckedMir, CheckedMir> {
        val bool = CorePrelude.BOOL
        val domain = LymTerm.Const(bool)
        val no = bool.child("false")
        val yes = bool.child("true")
        val parameters = listOf(domain, domain)
        val installation = ModuleInstallation()
        val basis = installation.install("basis") {
            inductive(UncheckedInductive(bool, type(0), listOf(UncheckedConstructor(no, domain), UncheckedConstructor(yes, domain))))
        }
        val provider = installation.install("provider", listOf(basis)) {
            publish(SirFunction(helper, emptyList(), parameters, domain, SirValue.Local(1), 0), bound(0), exported = false)
            val body = SirValue.Call(helper, emptyList(), emptyList(), listOf(SirValue.Local(0), SirValue.Local(1)))
            publish(SirFunction(selected, emptyList(), parameters, domain, body, 0), apply(helper, bound(1), bound(0)))
        }
        val api = installation.imported("api", provider, listOf(basis))
        val client = installation.install("client", listOf(basis, api)) {
            val arguments = listOf(SirValue.Constructor(bool, yes), SirValue.Constructor(bool, no))
            val body = SirValue.Call(selected, emptyList(), emptyList(), arguments)
            publish(SirFunction(entry, emptyList(), emptyList(), domain, body, 0), apply(selected, LymTerm.Const(yes), LymTerm.Const(no)))
        }
        return checkedMir(provider, selected) to checkedMir(client, entry)
    }

    private fun ModuleInstallation.imported(name: String, module: CheckedModule, dependencies: List<CheckedModule>): CheckedModule =
        installInterface(name, dependencies, dependencies.flatMapTo(mutableSetOf()) { it.exports },
            module.exports, module.publicationInterface())

    private fun apply(selected: LName, first: LymTerm, second: LymTerm): LymTerm =
        LymTerm.App(LymTerm.App(LymTerm.Const(selected), first), second)

    private fun InstallationTransaction.publish(sir: SirFunction, body: LymTerm, exported: Boolean = true) {
        val signature = sir.parameterTypes.foldRight(sir.returnType, LymTerm::Pi)
        val code = sir.parameterTypes.foldRight(body, LymTerm::Lam)
        program(sir, UncheckedDeclaration(sir.name, signature, code), exported = exported)
    }
}
