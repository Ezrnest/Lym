plugins {
    kotlin("jvm")
    `java-library`
}

dependencies {
    api(project(":kernel"))
    testImplementation(kotlin("test-junit5"))
    testRuntimeOnly("org.junit.platform:junit-platform-launcher")
}

tasks.processResources {
    from(rootProject.tasks.named("indexPrelude")) { into("META-INF") }
}
