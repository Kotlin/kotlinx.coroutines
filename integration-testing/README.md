# Integration tests

This is a supplementary project that provides integration tests.

The tests are the following:
* `mavenTest` depends on the published artifacts and tests artifacts binary content for absence of atomicfu in the classpath.
* `jvmCoreTest` miscellaneous tests that check the behaviour of `kotlinx-coroutines-core` dependency in a smoke manner.
* `coreAgentTest` checks that `kotlinx-coroutines-core` can be run as a Java agent.
* `debugAgentTest` checks that the coroutine debugger can be run as a Java agent.
* `debugDynamicAgentTest` checks that `kotlinx-coroutines-debug` agent can self-attach dynamically to JVM as a standalone dependency.
* `debugDynamicAgentJpmsTest` checks that `kotlinx-coroutines-debug` agent can self-attach dynamically to JVM as a standalone dependency  (with JPMS)
* `smokeTest` builds the multiplatform test project that depends on coroutines.
* `java8Test` checks that some APIs built with Java 9+ can be used with Java 8.
* `r8Test` checks that R8 keeps what `kotlinx-coroutines-core` needs at runtime.
* `androidConsumerTest` builds an application depending on `kotlinx-coroutines-android` as a consumer would:
  it runs it on the real Android framework (via Robolectric), both as is and after shrinking it
  with classic ProGuard and with R8 for several `compileSdk` and `minSdk` levels, using only the rules shipped in the libraries.

The `integration-testing` project is expected to be in a subdirectory of the main `kotlinx.coroutines` project.

To run all the available tests: `./gradlew publishAllPublicationsToBuildLocalRepository` + `cd integration-testing` + `./gradlew check`.
