apply(from = "../buildSrc/src/main/kotlin/repositories.settings.gradle.kts")

val cacheRedirectorEnabled = System.getenv("CACHE_REDIRECTOR")?.toBoolean() == true

val cacheRedirectorDomainPrefix = if (cacheRedirectorEnabled) "cache-redirector.jetbrains.com/" else ""

dependencyResolutionManagement {
    repositories {
        maven(rootProject.projectDir.toURI().resolve("../build/build-local-repository/"))
        // The public `android.jar` of each API level, from Google's SDK repository, e.g. `com.android.sdk:platform:28_r06@zip`
        exclusiveContent {
            forRepository {
                ivy("https://${cacheRedirectorDomainPrefix}dl.google.com/android/repository/") {
                    name = "Android SDK platforms"
                    patternLayout { artifact("[module]-[revision].[ext]") }
                    metadataSources { artifact() }
                }
            }
            filter { includeModule("com.android.sdk", "platform") }
        }
    }
}

include("smokeTest")
include("safeDebugAgentTest")
include("java8Test")
include(":jpmsTest")
include("r8Test")
include("androidConsumerTest")

rootProject.name = "kotlinx-coroutines-integration-testing"
