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
    inputs.files(rootProject.fileTree("examples/program-contracts") {
        for (example in listOf("buffer", "composition", "sorting")) {
            include("$example/**/*.lym", "$example/**/*.lymx")
        }
    }).withPathSensitivity(PathSensitivity.RELATIVE)
    inputs.files(rootProject.fileTree("examples/verified-collections") {
        include("tree-map/stdlib/**/*.lym", "tree-map/stdlib/**/*.lymx")
        include("tree-map/lym-stdlib.properties", "tree-map-client/lym.project")
    }).withPathSensitivity(PathSensitivity.RELATIVE)
    inputs.files(rootProject.fileTree("tests/installed-toolchain") {
        include("formalization/**/*.lymx", "indexed/**/*.lymx", "recursion/**/*.lymx")
        include("worker-evidence/*/nested/*.lym")
    }).withPathSensitivity(PathSensitivity.RELATIVE)
    inputs.file(rootProject.file("tests/fixtures/language/checked-well-founded-recursion.lym"))
        .withPathSensitivity(PathSensitivity.RELATIVE)
    shouldRunAfter(tasks.test)
}

tasks.processResources {
    from(rootProject.file("LICENSE")) { into("META-INF/lym") }
}
