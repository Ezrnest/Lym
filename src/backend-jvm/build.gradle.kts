plugins {
    kotlin("jvm")
    `java-library`
}

val integrationTest = sourceSets.create("integrationTest")
kotlin.target.compilations.named(integrationTest.name) {
    associateWith(kotlin.target.compilations.getByName("main"))
}
for (suite in listOf("test", integrationTest.name)) {
    kotlin.sourceSets.named(suite) { kotlin.srcDir("src/testFixtures/kotlin") }
}
configurations.named(integrationTest.implementationConfigurationName) {
    extendsFrom(configurations.testImplementation.get())
}
configurations.named(integrationTest.runtimeOnlyConfigurationName) {
    extendsFrom(configurations.testRuntimeOnly.get())
}

dependencies {
    api(project(":compiler"))
    implementation(project(":runtime-jvm"))
    implementation(kotlin("compiler-embeddable", kotlin.coreLibrariesVersion))
    add(integrationTest.implementationConfigurationName, project(":toolchain"))
    add(integrationTest.implementationConfigurationName, project(":frontend"))
    testImplementation(kotlin("test-junit5"))
    testRuntimeOnly("org.junit.platform:junit-platform-launcher")
}

tasks.register<Test>(integrationTest.name) {
    description = "Checks JVM compilation and linking from Lym source fixtures."
    group = "verification"
    testClassesDirs = integrationTest.output.classesDirs
    classpath = integrationTest.runtimeClasspath
    inputs.files(rootProject.fileTree("tests/fixtures/program-contracts") {
        include("quicksort/jvm/**/*.lym", "measured-linked-loop/**/*.lym", "sorting/**/*.lymx",
            "surface/*.lym", "factories/**/*.lym")
    }).withPathSensitivity(PathSensitivity.RELATIVE)
    inputs.files(rootProject.fileTree("examples/program-contracts/sorting") {
        include("**/*.lym", "**/*.lymx")
    }).withPathSensitivity(PathSensitivity.RELATIVE)
    inputs.files(rootProject.fileTree("tests/installed-toolchain") {
        include("recursion/stride/Countdown.lymx", "recursion/client/Countdown.lymx", "indexed/**/*.lymx",
            "worker-evidence/*/nested/*.lym", "formalization/provider/companions/Induct.lymx")
    }).withPathSensitivity(PathSensitivity.RELATIVE)
    shouldRunAfter(tasks.test)
}

tasks.processResources {
    from(rootProject.file("LICENSE")) { into("META-INF/lym") }
}
