pluginManagement {
    repositories {
        gradlePluginPortal()
        mavenCentral()
    }
}

dependencyResolutionManagement {
    repositoriesMode.set(RepositoriesMode.FAIL_ON_PROJECT_REPOS)
    repositories {
        mavenCentral()
    }
}

rootProject.name = "lym"

for (module in listOf(
    "kernel", "semantics", "frontend", "compiler",
    "backend-jvm", "runtime-jvm", "toolchain",
)) {
    include(":$module")
    project(":$module").projectDir = file("src/$module")
}
