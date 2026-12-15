import java.util.Properties
import org.gradle.language.jvm.tasks.ProcessResources
import org.jetbrains.kotlin.gradle.dsl.KotlinJvmProjectExtension

plugins {
    kotlin("jvm") version "2.5.0-RC2"
}

group = "lym"
val toolchainManifest = layout.projectDirectory.file("lym-toolchain.properties")
fun toolchainVersion(manifest: RegularFile): Provider<String> = providers.fileContents(manifest).asText.map { content ->
    Properties().apply { load(content.reader()) }.getProperty("version")
}
version = toolchainVersion(toolchainManifest).get()

allprojects {
    plugins.withId("org.jetbrains.kotlin.jvm") {
        extensions.configure<KotlinJvmProjectExtension> {
            jvmToolchain(28)
            compilerOptions {
                freeCompilerArgs.addAll("-Xjvm-enable-preview", "-Xfull-value-classes", "-Xvalhalla-value-classes")
            }
        }
    }
}

subprojects {
    tasks.withType<Test>().configureEach {
        useJUnitPlatform()
        jvmArgs("--enable-preview")
        maxHeapSize = "512m"
    }
}

val previewJava = javaToolchains.launcherFor { languageVersion = JavaLanguageVersion.of(28) }

tasks.assemble {
    description = "Assembles the checker, JVM compiler and launcher distributions."
    setDependsOn(listOf(":toolchain:assemble", ":runtime-jvm:assemble"))
}

val installedToolchain = project(":toolchain").layout.buildDirectory.dir("install").get()
val launcherSuffix = if (System.getProperty("os.name").startsWith("Windows")) ".bat" else ""
val installedCheckerHome = installedToolchain.dir("lymc-checker")
val installedChecker = installedCheckerHome.file("bin/lymc$launcherSuffix").asFile
val installedMaintenance = installedCheckerHome.file("libexec/lym-maintenance$launcherSuffix").asFile

tasks.register<Exec>("buildPrelude") {
    description = "Checks the bundled Prelude with the installed logical toolchain."
    group = "build"
    dependsOn(":toolchain:installDist")
    environment("JAVA_HOME", previewJava.get().metadata.installationPath.asFile)
    environment("JAVA_OPTS", "-Xmx512m")
    if (launcherSuffix.isNotEmpty()) commandLine("cmd", "/d", "/c", installedMaintenance, "prelude", "--work")
    else commandLine(installedMaintenance, "prelude", "--work")
}

tasks.register<Exec>("measureColdPrelude") {
    description = "Times checking all bundled Prelude sources with the installed checker in a fresh JVM (macOS/Linux)."
    group = "verification"
    dependsOn(":toolchain:installDist")
    commandLine("python3", layout.projectDirectory.file("tools/measure_cold_prelude.py").asFile,
        "--java", previewJava.get().executablePath.asFile, "--checker", installedChecker,
        "--toolchain-manifest", toolchainManifest.asFile,
        "--reports", layout.buildDirectory.dir("reports/prelude-cold").get().asFile)
}

// Keep paths relative to their resource roots, including package directories.
// Only these selected files enter the test classpaths or installed verification.
fun suiteResources(suite: String) = copySpec {
    val manifest = layout.projectDirectory.file("tests/suites/$suite.txt")
    val patterns = providers.fileContents(manifest).asText.get().lineSequence()
        .map(String::trim).filter(String::isNotEmpty).groupBy { it.substringBefore('/') }
    for ((prefix, paths) in patterns) {
        val root = when (prefix) {
            "fixtures" -> layout.projectDirectory.dir("tests/fixtures")
            "examples" -> layout.projectDirectory.dir("examples")
            else -> error("Unknown test resource root '$prefix' in $manifest")
        }
        from(root) {
            into(prefix)
            include(paths.map { it.substringAfter('/') })
            includeEmptyDirs = false
        }
    }
}

project(":toolchain").tasks.withType<ProcessResources>().matching { it.name == "processTestResources" }.configureEach {
    with(suiteResources("toolchain"))
}
project(":backend-jvm").tasks.withType<ProcessResources>().matching { it.name == "processIntegrationTestResources" }.configureEach {
    with(suiteResources("jvm"))
}

val installedResources = layout.buildDirectory.dir("verification/installed-toolchain")
val prepareInstalledResources = tasks.register<Sync>("prepareInstalledResources") {
    with(suiteResources("installed"))
    into(installedResources)
}

val checkInstalledToolchain = tasks.register<Exec>("checkInstalledToolchain") {
    // Keep the 30-second cold check clear of concurrent host compilers on small machines.
    if (Runtime.getRuntime().availableProcessors() <= 4) mustRunAfter(":backend-jvm:integrationTest", ":toolchain:test")
    description = "Verifies installed Prelude evidence, independent JVM clients, and extension loading."
    group = "verification"
    dependsOn(":toolchain:installDist", ":toolchain:installJvmDist", ":runtime-jvm:installDist")
    val runtime = project(":runtime-jvm").layout.buildDirectory.dir("install/lym").get().asFile
    val verifier = layout.projectDirectory.file("tools/check_installed_toolchain.py")
    val report = layout.buildDirectory.file("reports/installed-toolchain/evidence.json")
    val distributionLicense = layout.projectDirectory.file("LICENSE")
    val preludeSourceRoot = layout.projectDirectory.dir("prelude")
    val sourceManifests = project(":toolchain").layout.projectDirectory.dir("src/main/resources/META-INF")
    val preludeManifest = sourceManifests.file("lym-prelude-sources")
    val optInManifest = sourceManifests.file("lym-opt-in-sources")
    inputs.file(verifier)
    inputs.file(toolchainManifest)
    inputs.file(distributionLicense)
    inputs.files(preludeSourceRoot.asFileTree.matching {
        include { it.isDirectory || it.name.endsWith(".lym", ignoreCase = true) || it.name.endsWith(".lymx", ignoreCase = true) }
    })
    for (manifest in listOf(preludeManifest, optInManifest)) {
        inputs.file(manifest)
    }
    inputs.dir(installedCheckerHome)
    inputs.dir(installedToolchain.dir("lymc"))
    inputs.dir(runtime)
    inputs.files(prepareInstalledResources).withPathSensitivity(PathSensitivity.RELATIVE)
    inputs.property("javaRuntime", previewJava.map { it.metadata.javaRuntimeVersion })
    outputs.file(report)
    environment("JAVA_HOME", previewJava.get().metadata.installationPath.asFile)
    environment("JAVA_OPTS", "-Xmx512m")
    commandLine(if (launcherSuffix.isEmpty()) "python3" else "python", verifier.asFile, installedChecker,
        installedToolchain.file("lymc/bin/lymc$launcherSuffix").asFile, runtime.resolve("bin/lym$launcherSuffix"),
        toolchainManifest.asFile, distributionLicense.asFile, preludeSourceRoot.asFile, preludeManifest.asFile,
        optInManifest.asFile, report.get().asFile, installedResources.get().asFile)
}

val foundation = sourceSets.create("foundationTest")
dependencies {
    add(foundation.implementationConfigurationName, kotlin("test-junit5"))
    add(foundation.runtimeOnlyConfigurationName, "org.junit.platform:junit-platform-launcher")
}

tasks.register<Test>(foundation.name) {
    description = "Checks production package and project dependency boundaries without building a distribution."
    group = "verification"
    testClassesDirs = foundation.output.classesDirs
    classpath = foundation.runtimeClasspath
    useJUnitPlatform()
    javaLauncher.set(previewJava)
    jvmArgs("--enable-preview")
    inputs.files(subprojects.map { it.fileTree("src/main/kotlin") { include("**/*.kt") } })
    inputs.files(project(":toolchain").fileTree("src/jvm/kotlin") { include("**/*.kt") })
}

val compilerModuleTests = subprojects.map { "${it.path}:test" }

tasks.check {
    setDependsOn(listOf(foundation.name) + compilerModuleTests)
}

// The two source-checking suites are class-isolated and start with small heaps. Separate
// JVMs let the longest classes run concurrently without changing individual cases.
val availableProcessors = Runtime.getRuntime().availableProcessors()
project(":toolchain").tasks.withType<Test>().configureEach {
    maxParallelForks = (availableProcessors / 2).coerceIn(1, 4)
}
project(":backend-jvm").tasks.withType<Test>().matching { it.name == "integrationTest" }.configureEach {
    maxParallelForks = (availableProcessors / 4).coerceIn(1, 3)
}

tasks.register("releaseCheck") {
    description = "Builds the distributions and checks compiler modules, JVM integration and installed toolchain."
    group = "verification"
    dependsOn(tasks.assemble, tasks.check, ":backend-jvm:integrationTest", checkInstalledToolchain)
}

// Compile only the syntax layer for the build-time index. Linking against the full
// frontend here would introduce a cycle through the installation of the Prelude.
val preludeIndex = sourceSets.create("preludeIndex")
kotlin.sourceSets.named(preludeIndex.name) {
    kotlin.srcDir("src/frontend/src/main/kotlin")
    kotlin.include("lymc/frontend/**", "lymc/indexer/**")
}
dependencies {
    add(preludeIndex.implementationConfigurationName, "org.jetbrains.kotlinx:kotlinx-collections-immutable:0.4.0")
}
val indexPrelude = tasks.register<JavaExec>("indexPrelude") {
    val root = layout.projectDirectory.dir("prelude")
    val manifest = layout.projectDirectory.file("src/toolchain/src/main/resources/META-INF/lym-prelude-sources")
    val output = layout.buildDirectory.file("generated/prelude-index/META-INF/lym-prelude-callables")
    inputs.file(manifest)
    val sources = providers.fileContents(manifest).asText.get().lineSequence().filter(String::isNotBlank).toList()
    inputs.files(root.asFileTree.matching { include(sources) }).withPathSensitivity(PathSensitivity.RELATIVE)
    outputs.file(output)
    javaLauncher.set(previewJava)
    jvmArgs("--enable-preview")
    classpath = preludeIndex.runtimeClasspath
    mainClass.set("lymc.indexer.PreludeIndexKt")
    args(root.asFile, manifest.asFile, output.get().asFile)
}
