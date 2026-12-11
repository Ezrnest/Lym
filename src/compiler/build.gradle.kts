plugins {
    kotlin("jvm")
    `java-library`
}

dependencies {
    api(project(":semantics"))
    testImplementation(kotlin("test-junit5"))
    testRuntimeOnly("org.junit.platform:junit-platform-launcher")
}
