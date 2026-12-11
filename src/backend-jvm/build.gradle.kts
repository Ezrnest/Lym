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
    testImplementation(kotlin("test-junit5"))
    testRuntimeOnly("org.junit.platform:junit-platform-launcher")
}

tasks.register<Test>(integrationTest.name) {
    description = "Checks JVM compilation and linking from Lym source fixtures."
    group = "verification"
    testClassesDirs = integrationTest.output.classesDirs
    classpath = integrationTest.runtimeClasspath
    shouldRunAfter(tasks.test)
}

tasks.processResources {
    from(rootProject.file("LICENSE")) { into("META-INF/lym") }
}
