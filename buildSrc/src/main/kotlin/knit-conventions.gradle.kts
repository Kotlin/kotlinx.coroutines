import kotlinx.knit.KnitTask
import java.util.Properties
import kotlin.io.path.inputStream
import kotlin.io.path.isRegularFile
import kotlin.io.path.name
import kotlin.io.path.walk

plugins {
    id("kotlinx-knit")
}

knit {
    siteRoot = "https://kotlinlang.org/api/kotlinx.coroutines"
    moduleRoots = listOf(".", "integration", "reactive", "ui")
    moduleDocs = "build/dokka-module/html/module"
    dokkaMultiModuleRoot = "build/dokka/html/"
}

tasks.named("knitPrepare") {
    dependsOn("dokkaGenerate")
}

val knitClean = tasks.register("knitClean", Delete::class) {
    group = "documentation"
    description = "Remove all knit-generated files"

    val knitDirs = project.rootDir.toPath().walk()
        .filter { it.isRegularFile() && it.name == "knit.properties" }
        .mapNotNull { file ->
            file.inputStream().use { stream ->
                Properties().apply { load(stream) }["knit.dir"]
            }?.let { file.resolveSibling(it.toString()) }
        }.toList()
    logger.debug("Directories {} will clean are: {}", path, knitDirs)
    delete(knitDirs)
}

tasks.named<KnitTask>("knit").configure {
    dependsOn(knitClean)
}
