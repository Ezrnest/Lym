import org.gradle.jvm.application.tasks.CreateStartScripts

plugins {
    kotlin("jvm")
    application
}

version = rootProject.version
val toolchainManifest = rootProject.file("lym-toolchain.properties")
val distributionLicense = rootProject.file("LICENSE")
val previewJvmOptions = listOf("--enable-preview")
val compilerCommand = "lymc"

// The same mathematical libraries exercise the in-process checker and the installed distributions.
sourceSets.test {
    resources.srcDir(rootProject.file("tests/installed-toolchain/polynomial"))
    resources.srcDir(rootProject.file("tests/installed-toolchain/structures"))
}

// Most cross-package tests copy fixture sources into fresh, isolated roots.
// Changes to those files must invalidate a previous in-process test result.
tasks.test {
    inputs.files(rootProject.fileTree("examples/program-contracts/user-proofs") {
        include("**/*.lym", "**/*.lymx")
    }).withPathSensitivity(PathSensitivity.RELATIVE)
    inputs.files(rootProject.fileTree("tests") {
        include("installed-toolchain/**/*.lymx", "installed-toolchain/**/*.lym")
        include("fixtures/language/packages/**/*.lymx", "fixtures/language/checked-well-founded-recursion.lym")
        include("fixtures/program-contracts/surface/MeasuredPeerReturns.lym", "fixtures/program-contracts/surface/SumMapped*.lym")
        include("fixtures/program-contracts/surface/MeasuredHeapPeers.lym")
        exclude("installed-toolchain/polynomial/**", "installed-toolchain/structures/**")
    }).withPathSensitivity(PathSensitivity.RELATIVE)
}

val jvm = sourceSets.create("jvm")
jvm.compileClasspath += sourceSets.main.get().output
configurations.named(jvm.implementationConfigurationName) { extendsFrom(configurations.implementation.get()) }

dependencies {
    implementation(project(":frontend"))
    add(jvm.implementationConfigurationName, project(":backend-jvm"))
    testImplementation(kotlin("test-junit5"))
    testRuntimeOnly("org.junit.platform:junit-platform-launcher")
}

application {
    applicationName = compilerCommand
    mainClass.set("lymc.cli.check.MainKt")
    applicationDefaultJvmArgs = previewJvmOptions
}

tasks.startScripts {
    outputDir = layout.buildDirectory.dir("checker-scripts").get().asFile
}

val preludeReplayFile = layout.buildDirectory.file("generated/prelude/lym-prelude.replay")
val compileBundledPrelude = tasks.register<JavaExec>("compileBundledPrelude") {
    description = "Checks the distributed Prelude and encodes its recheckable declaration inputs."
    classpath = sourceSets.main.get().runtimeClasspath
    mainClass.set("lymc.toolchain.BundledPreludeReplay")
    javaLauncher.set(javaToolchains.launcherFor { languageVersion = JavaLanguageVersion.of(28) })
    jvmArgs("--enable-preview")
    maxHeapSize = "1g"
    args(preludeReplayFile.get().asFile)
    outputs.file(preludeReplayFile)
}
tasks.jar {
    from(compileBundledPrelude) { into("META-INF") }
}

val maintenanceScripts = tasks.register<CreateStartScripts>("maintenanceStartScripts") {
    applicationName = "lym-maintenance"
    mainClass.set("lymc.cli.check.MaintenanceKt")
    defaultJvmOpts = previewJvmOptions
    outputDir = layout.buildDirectory.dir("maintenance-scripts").get().asFile
    classpath = files(tasks.startScripts.map { it.classpath })
}

val jvmCommandsJar = tasks.register<Jar>("jvmCommandsJar") {
    archiveClassifier.set("jvm")
    from(jvm.output)
}
val jvmDistribution = files(tasks.jar, jvmCommandsJar, configurations.named(jvm.runtimeClasspathConfigurationName))
val jvmScripts = tasks.register<CreateStartScripts>("jvmStartScripts") {
    applicationName = compilerCommand
    mainClass.set("lymc.cli.jvm.MainKt")
    defaultJvmOpts = previewJvmOptions
    outputDir = layout.buildDirectory.dir("jvm-scripts").get().asFile
    classpath = jvmDistribution
}
distributions {
    main {
        distributionBaseName.set("lymc-checker")
        contents {
            from(distributionLicense)
            from(toolchainManifest)
            from(maintenanceScripts) {
                into("libexec")
                filePermissions { unix("rwxr-xr-x") }
            }
        }
    }
    create("jvm") {
        distributionBaseName.set(compilerCommand)
        contents {
            from(distributionLicense)
            from(toolchainManifest)
            from(jvmDistribution) { into("lib") }
            from(jvmScripts) {
                into("bin")
                filePermissions { unix("rwxr-xr-x") }
            }
        }
    }
}

sourceSets.main {
    val manifests = listOf("META-INF/lym-prelude-sources", "META-INF/lym-opt-in-sources")
    val sources = manifests.flatMap { manifest ->
        providers.fileContents(layout.projectDirectory.file("src/main/resources/$manifest")).asText.get()
            .lineSequence().filter(String::isNotBlank).toList()
    }
    resources.srcDir(rootProject.file("prelude"))
    resources.include(sources + manifests)
}
