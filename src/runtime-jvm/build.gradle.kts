plugins {
    kotlin("jvm")
    `java-library`
    application
}

version = rootProject.version

application {
    applicationName = "lym"
    mainClass.set("lymc.launcher.MainKt")
    applicationDefaultJvmArgs = listOf("--enable-preview")
}

distributions.main {
    distributionBaseName.set(application.applicationName)
    contents {
        from(rootProject.file("LICENSE"))
        from(rootProject.file("lym-toolchain.properties"))
    }
}

dependencies {
    testImplementation(kotlin("test-junit5"))
    testRuntimeOnly("org.junit.platform:junit-platform-launcher")
}

tasks.jar {
    archiveBaseName.set("lym-runtime")
    from(rootProject.file("LICENSE")) { into("META-INF/lym") }
}
