plugins {
    kotlin("jvm")
    `java-library`
}

dependencies {
    api(project(":semantics"))
    implementation("org.jetbrains.kotlinx:kotlinx-collections-immutable:0.4.0")
    testImplementation(kotlin("test-junit5"))
    testRuntimeOnly("org.junit.platform:junit-platform-launcher")
}
