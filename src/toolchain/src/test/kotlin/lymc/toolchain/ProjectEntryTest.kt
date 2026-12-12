package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarEntry
import java.util.jar.JarOutputStream
import javax.tools.ToolProvider
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.cli.check.renderCheckReport
import lymc.core.LName
import lymc.installation.CheckedExecutable
import org.junit.jupiter.api.io.TempDir

class ProjectEntryTest {
    @TempDir lateinit var root: Path

    @Test fun selectsThePublishedStandardLibraryContractWithoutSource() {
        val version = "0.1.0-fixture"
        val vendor = root.resolve("vendor")
        source("vendor/lym-stdlib.properties", "name=LymStdlib\nversion=$version")
        val provider = source("vendor/stdlib/lym/acceptance/Selected.lym", """
            package lym.acceptance
            public fun selected(): Nat #total #ensures { result == 9 } = 9
        """)
        val authority = StandardLibrarySources.open(vendor)
        val home = root.resolve("installation")
        val release = home.resolve("extensions/LymStdlib/$version").createDirectories()
        val interfaceFile = release.resolve("selected.lymlib")
        val executable = release.resolve("selected.jar")
        val (interfaceDigest, jvmDigest) = authority.publish(interfaceFile, executable) {
            CompilationSession().use { session ->
                session.publishExecutables(listOf(provider), emptyList(), interfaceFile, standardLibrarySources = authority) { targets ->
                    assertEquals(setOf(provider.functionName("lym.acceptance.selected").value), targets.programs.keys)
                    // Executable bytecode and target linking are verified in the installed-toolchain check.
                    JarOutputStream(Files.newOutputStream(executable)).use { }
                    ArtifactIdentity.file(executable).hex
                }
            }
        }
        Files.delete(provider)
        val manifest = source("client/lym.project", """
            source "src"
            dependency stdlib LymStdlib "$version"
            run client "src/app/Main.lym" main
        """)
        source("client/src/app/Main.lym", """
            package app
            import lym.acceptance.selected
            public fun main(): Nat #total #ensures { result == 9 } = selected()
        """)
        val plan = discoverProject(manifest.parent)
        val extension = InstalledStandardLibrary.resolve(checkNotNull(plan.extension), home)
        assertEquals(jvmDigest, extension.jvmDigest)
        val checked = CompilationSession.forProject(emptyList(), extension, persist = false).use { it.checkProject(plan) }
        assertIs<CheckedExecutable.Pure>(checked.executable("client"))
        assertEquals(interfaceDigest, checked.compilation.trustedInterfacePublications().single().sha256)
        assertFailsWith<IllegalArgumentException> { authority.publish(executable, executable) { error("must check outputs before building") } }
    }

    @Test fun checksPinnedHostBindingWithoutInstallingTheAssumption() {
        val javaSource = source("host/Bridge.java", """
            public class Bridge {
                public static java.math.BigInteger keep(java.math.BigInteger n) { return n; }
                public boolean wrong(boolean value) { return value; }
            }
        """)
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, javaSource.toString()))
        val host = root.resolve("project/src/adapter/host.jar")
        host.parent.createDirectories()
        JarOutputStream(Files.newOutputStream(host)).use { jar ->
            jar.putNextEntry(JarEntry("Bridge.class"))
            Files.copy(javaSource.resolveSibling("Bridge.class"), jar)
            jar.closeEntry()
        }
        val digest = ArtifactIdentity.file(host).hex
        val manifest = source("project/lym.project", """
            source "src"
            run reference "src/app/Main.lym" main
            run fast "src/app/Main.lym" main
            use-native fast adapter.accelerator
        """)
        source("project/src/app/Main.lym", """
            package app
            public fun keep(n: Nat): Nat #total = n
            public fun main(): Nat #total = keep(42)
        """)
        val declaration = """
            trusted package adapter
            import app.keep
            native accelerator for keep using jvm "host.jar" "$digest" "Bridge#keep" assumes equivalent
        """
        val adapter = source("project/src/adapter/Adapter.lym", declaration)
        val plan = discoverProject(manifest.parent)
        CompilationSession().use { session ->
            val checked = session.checkProject(plan)
            val target = checked.compilation.nativeTargets.getValue("fast")
            val binding = target.bindings.single()
            assertEquals(LName("adapter.equivalent"), binding.assumption)
            assertEquals(checked.compilation.declarationName("app.keep"), binding.reference.name)
            assertEquals(listOf("(Ljava/math/BigInteger;)Ljava/math/BigInteger;"), binding.descriptors)
            assertEquals(digest, ArtifactIdentity.content(binding.archiveBytes()).hex)
            assertIs<CheckedExecutable.Pure>(checked.executable("reference"))
            assertEquals(target, checked.selectJvmTarget("fast").nativeTarget)
            assertTrue(target.sourceAxioms.isEmpty())
            assertTrue(checked.compilation.modules.all { binding.assumption !in it.trustedAxioms })
            val report = renderCheckReport(checked.compilation)
            assertTrue("\"trustSummary\":{\"entries\":[],\"executionTargets\"" in report)
            assertTrue("\"identity\":\"${target.identity}\"" in report)
            assertTrue("\"assumption\":\"adapter.equivalent\"" in report)
            assertTrue("\"artifactSha256\":\"$digest\"" in report)
            assertEquals("project.native-target",
                assertFailsWith<ProjectConfigurationException> { checked.executable("fast") }.diagnostic.code)

            adapter.writeText(declaration.trimIndent().replace("Bridge#keep", "Bridge#wrong"))
            val wrong = assertFailsWith<ProjectConfigurationException> { session.checkProject(plan) }
            assertTrue("has no public static method" in wrong.diagnostic.message)
            adapter.writeText(declaration.trimIndent())
            Files.write(host, byteArrayOf(0), java.nio.file.StandardOpenOption.APPEND)
            val changed = assertFailsWith<ProjectConfigurationException> { session.checkProject(plan) }
            assertTrue("SHA-256 mismatch" in changed.diagnostic.message)
        }
    }

    @Test fun publishesOnlyTheRootProjectAndRequiresArtifactsForPublicDependencies() {
        source("provider/lym.project", """
            source "src"
            check "src/api"
            dependency helper project "../helper"
        """)
        source("helper/lym.project", "source \"src\"")
        source("helper/src/helper/Proof.lymx", """
            package helper
            public theorem reflexive(n: Nat): n == n by proof { @exact(refl) }
            public inductive class Witness(value: Nat)
        """)
        val provider = source("provider/src/api/Proof.lymx", """
            package api
            import helper.reflexive
            public theorem published(n: Nat): n == n by proof { @exact(reflexive(n)) }
        """)
        source("provider/src/api/types/Proof.lymx", """
            package api.types
            public theorem second(n: Nat): n == n by proof { @exact(refl) }
        """)
        source("provider/src/scratch/Excluded.lymx", "not selected by the project")
        val plan = discoverProject(provider.parent)
        val archive = root.resolve("api.lymlib")
        CompilationSession().use { session ->
            val digest = session.publishProjectInterface(plan, archive, module = "provider").sha256
            val selected = LogicLibraryInput(archive, digest)
            assertEquals(setOf("api", "api.types"), PublishedLogicLibrary.read(selected).contents.packageModules.keys)
            CompilationSession(listOf(selected)).use { downstream ->
                val checked = downstream.checkLibraryFor("api.published").modules.single()
                assertTrue(checked.typeOf(LName("api.published")) != null)
                assertTrue(checked.typeOf(LName("helper.reflexive")) == null)
            }

            Files.writeString(provider, """
                package api
                import helper.Witness
                public fun expose(witness: Witness): Witness #total = witness
            """.trimIndent())
            val rejected = assertFailsWith<LogicInputError> {
                session.publishProjectInterface(plan, root.resolve("rejected.lymlib"))
            }
            assertTrue("public interface references 'helper.Witness'" in rejected.message.orEmpty())
        }
    }

    @Test fun discoversTheProjectAndBindsTargetsInTheirActualFiles() {
        val manifest = source("app/lym.project", """
            source "src"
            check "src/app"
            dependency helper project "../helper"
            run start "src/app/Start.lym" start
        """)
        val helperManifest = source("helper/lym.project", "source \"src\"")
        val helper = source("helper/src/helper/Keep.lym", """
            package helper
            public fun keep(n: Nat): Nat #total = n
        """)
        source("app/src/app/Start.lym", """
            package app
            import helper.keep
            private fun start(n: Nat): Nat #total = keep(n)
        """)
        source("app/src/app/Other.lym", """
            package app
            private fun elsewhere(n: Nat): Nat #total = n
        """)
        source("app/src/unselected/Broken.lym", "not valid Lym")
        val nested = root.resolve("app/src/app/nested").createDirectories()
        val plan = discoverProject(nested)
        assertEquals(manifest.toRealPath(), plan.manifest)
        assertEquals(helperManifest.toRealPath(), plan.packageOwners.getValue("helper"))
        assertEquals(listOf(helperManifest.toRealPath()), plan.projectDependencies.getValue(plan.manifest))

        CompilationSession().use { session ->
            val checked = session.checkProject(plan)
            assertEquals(setOf("app", "helper"), checked.compilation.rebuiltModules.toSet() - "<prelude>")
            assertIs<CheckedExecutable.Pure>(checked.executable())
            val unknown = assertFailsWith<ProjectConfigurationException> { checked.executable("other") }
            assertEquals("project.target-selection", unknown.diagnostic.code)

            val request = plan.runTargets.getValue("start")
            val changed = request.copy(entry = request.entry.copy(name = "elsewhere"))
            val inAnotherFile = assertFailsWith<ProjectConfigurationException> {
                session.checkProject(plan.copy(runTargets = mapOf("start" to changed)))
            }
            assertEquals("project.target-entry", inAnotherFile.diagnostic.code)
            assertTrue("has no checked source function 'elsewhere'" in inAnotherFile.diagnostic.message)

            source("peer/lym.project", "source \"src\"")
            source("peer/src/peer/Keep.lym", """
                package peer
                public fun keep(n: Nat): Nat #total = n
            """)
            Files.writeString(manifest, "\ndependency peer project \"../peer\"\n", java.nio.file.StandardOpenOption.APPEND)
            helper.writeText("""
                package helper
                import peer.keep
                public fun keep(n: Nat): Nat #total = n
            """.trimIndent())
            val sibling = assertFailsWith<ProjectConfigurationException> { session.checkProject(discoverProject(nested)) }
            assertEquals("project.import-owner", sibling.diagnostic.code)
            assertTrue("package 'peer'" in sibling.diagnostic.message)
        }

        source("helper/src/app/Conflict.lym", "package app")
        val conflicting = assertFailsWith<ProjectConfigurationException> { discoverProject(nested) }
        assertEquals("project.package-owner", conflicting.diagnostic.code)
    }

    private fun source(path: String, text: String): Path = root.resolve(path).also {
        Files.createDirectories(it.parent)
        it.writeText(text.trimIndent())
    }
}
