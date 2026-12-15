package lymc.testing

import java.nio.file.Path

/** Lym tests need real paths for source roots, package discovery and isolated project copies. */
internal fun testResource(path: String): Path {
    val resource = checkNotNull(Thread.currentThread().contextClassLoader.getResource(path)) {
        "Missing test resource '$path'. Check the suite selection under tests/suites/."
    }
    return Path.of(resource.toURI())
}
