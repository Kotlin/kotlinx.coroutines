@file:JvmName("Projects")

import org.gradle.api.*

fun Project.version(target: String): String {
    if (target == "kotlin") {
        getOverriddenKotlinVersion(this)?.let { return it }
    }
    return providers.gradleProperty("${target}_version").get()
}

val Project.jdkToolchainVersion: Int get() =
    providers.gradleProperty("jdk_toolchain_version").get().toInt()

/**
 * Looks up a property that may be injected into the build from the outside.
 *
 * Properties are looked up in a wider scope compared to `Project.providers.gradleProperty` and besides
 * `gradle.properties` content and properties explicitly set on the command line, the scope also include
 * properties injected via build scripts. The latter in how TeamCity injects build parameters.
 *
 * Consider using [.providers.gradleProperty][org.gradle.api.provider.ProviderFactory.gradleProperty] instead of this
 * function unless you're actually expecting properties injected by a CI system.
 *
 * And it's an allies to [findProperty].
 */
fun Project.injectableGradleProperty(name: String): Any? = findProperty(name)

val coreModule = "kotlinx-coroutines-core"
val jdk8ObsoleteModule = "kotlinx-coroutines-jdk8"
val testUtilsModule = "test-utils"

// Not applicable for Kotlin plugin
val sourceless = setOf("kotlinx.coroutines", "kotlinx-coroutines-bom")

// Not published
val unpublished = setOf("kotlinx.coroutines", "benchmarks", "android-unit-tests", testUtilsModule)

val Project.isMultiplatform: Boolean get() = name in setOf(coreModule, "kotlinx-coroutines-test", testUtilsModule)
val Project.isBom: Boolean get() = name == "kotlinx-coroutines-bom"

val Project.abiCheckEnabled get() = name !in unpublished + "kotlinx-coroutines-bom"

// Projects that we do not check for Android API level 14 check due to various limitations
val androidNonCompatibleProjects = setOf(
    "kotlinx-coroutines-debug",
    "kotlinx-coroutines-swing",
    "kotlinx-coroutines-javafx",
    "kotlinx-coroutines-jdk8",
    "kotlinx-coroutines-jdk9",
    "kotlinx-coroutines-reactor",
    "kotlinx-coroutines-test"
)
