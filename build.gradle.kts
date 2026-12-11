import java.util.Properties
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
    description = "Checks the v0.1.0 Prelude with the installed logical toolchain."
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

val checkInstalledToolchain = tasks.register<Exec>("checkInstalledToolchain") {
    description = "Verifies installed Prelude evidence and independent JVM library and LymStdlib clients."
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
    val stdlibSourceRelease = providers.environmentVariable("LYM_STDLIB_SOURCE_RELEASE").orElse("")
    inputs.file(verifier)
    inputs.file(layout.projectDirectory.file("tools/lym-stdlib-release-inputs.json"))
    inputs.file(toolchainManifest)
    inputs.file(distributionLicense)
    inputs.files(preludeSourceRoot.asFileTree.matching {
        include { it.isDirectory || it.name.endsWith(".lym", ignoreCase = true) || it.name.endsWith(".lymx", ignoreCase = true) }
    })
    inputs.file(layout.projectDirectory.file("examples/math/target/src/euclidtarget/Euclid.lym"))
    inputs.property("stdlibSourceRelease", stdlibSourceRelease)
    inputs.files(stdlibSourceRelease.map { root ->
        if (root.isEmpty()) files() else fileTree(root) {
            include("lym-stdlib.properties", "stdlib/**", "examples/**")
        }
    })
    for (manifest in listOf(preludeManifest, optInManifest)) {
        inputs.file(manifest)
    }
    inputs.dir(installedCheckerHome)
    inputs.dir(installedToolchain.dir("lymc"))
    inputs.dir(runtime)
    inputs.property("javaRuntime", previewJava.map { it.metadata.javaRuntimeVersion })
    outputs.file(report)
    environment("LYM_STDLIB_SOURCE_RELEASE", stdlibSourceRelease.get())
    environment("JAVA_HOME", previewJava.get().metadata.installationPath.asFile)
    environment("JAVA_OPTS", "-Xmx512m")
    commandLine(if (launcherSuffix.isEmpty()) "python3" else "python", verifier.asFile, installedChecker,
        installedToolchain.file("lymc/bin/lymc$launcherSuffix").asFile, runtime.resolve("bin/lym$launcherSuffix"),
        toolchainManifest.asFile, distributionLicense.asFile, preludeSourceRoot.asFile, preludeManifest.asFile,
        optInManifest.asFile, report.get().asFile)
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
    maxParallelForks = (availableProcessors / 3).coerceIn(1, 4)
}
project(":backend-jvm").tasks.withType<Test>().matching { it.name == "integrationTest" }.configureEach {
    maxParallelForks = (availableProcessors / 4).coerceIn(1, 3)
}

tasks.register("releaseCheck") {
    description = "Builds the distributions and checks compiler modules, JVM integration and installed toolchain."
    group = "verification"
    dependsOn(tasks.assemble, tasks.check, ":backend-jvm:integrationTest", checkInstalledToolchain)
}
