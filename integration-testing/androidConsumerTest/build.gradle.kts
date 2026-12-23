import java.nio.file.Files
import java.util.zip.ZipFile

plugins {
    kotlin("jvm")
}

/*
 * An Android application depending on the published `kotlinx-coroutines-android`, checked as a consumer would build it:
 * - `test` runs it as is on the real Android framework (via Robolectric);
 * - `testProguardCompileSdk*` shrink it with classic ProGuard against the public SDK of several `compileSdk` levels,
 *   using only the rules shipped in the libraries, and run the result;
 * - `testR8CompileSdk*MinSdk*` do the same with R8 for several `compileSdk`/`minSdk` combinations.
 *
 * ProGuard fails the build when the library references an Android member absent from the public SDK
 * (for example, a hidden API, or an API newer than `compileSdk`) unless the shipped rules acknowledge it.
 * R8 is lenient about missing members, but it can still change what the code does,
 * which is why the shrunk code is run.
 */

val coroutinesVersion = providers.gradleProperty("coroutines_version").get()

/**
 * The `compileSdk` levels to build against, with the revisions of the platform packages in Google's SDK repository:
 * - 27: the last level without `Handler.createAsync`;
 * - 28: the first level with `Handler.createAsync`;
 * - 36: the latest level.
 */
val platforms = mapOf(27 to "27_r03", 28 to "28_r06", 36 to "36_r02")

/** The `compileSdk` to `minSdk` combinations to build with R8 (`minSdk` can't exceed `compileSdk`). */
val r8Builds = listOf(27 to 21, 28 to 21, 28 to 28, 36 to 21, 36 to 28)

/** The API levels `MainDispatcherTest` runs on; see its documentation. */
val testedSdks = listOf(27, 28)

// Some of Robolectric's dependencies are AARs; put the jars inside them on the classpath.
// A trimmed-down copy of `configureAarUnpacking` from the main build's `buildSrc`.
val artifactType = Attribute.of("artifactType", String::class.java)
val unpackedAar = Attribute.of("unpackedAar", Boolean::class.javaObjectType)

abstract class UnpackAar : TransformAction<TransformParameters.None> {
    @get:InputArtifact
    abstract val inputArtifact: Provider<FileSystemLocation>

    override fun transform(outputs: TransformOutputs) {
        ZipFile(inputArtifact.get().asFile).use { zip ->
            zip.entries().asSequence()
                .filter { !it.isDirectory && it.name.endsWith(".jar") }
                .forEach { entry -> zip.getInputStream(entry).use { Files.copy(it, outputs.file(entry.name).toPath()) } }
        }
    }
}

configurations.matching { it.isCanBeResolved && !it.isCanBeConsumed }.configureEach {
    attributes.attribute(unpackedAar, true)
}

val proguard: Configuration by configurations.creating
val r8: Configuration by configurations.creating
val coroutinesAndroid: Configuration by configurations.creating { isTransitive = false }
// Used by `kotlinx-coroutines-android` but only as `compileOnly`; virtually every Android app has it.
val androidxAnnotation: Configuration by configurations.creating { isTransitive = false }
val platformZips = platforms.mapValues { (sdk, revision) ->
    configurations.create("androidPlatform$sdk") { isTransitive = false }.also {
        dependencies.add(it.name, "com.android.sdk:platform:$revision@zip")
    }
}
// What the tests need besides the app; also the whole runtime classpath of the tests of R8-shrunk code.
val robolectric = configurations.dependencyScope("robolectric")
val robolectricClasspath = configurations.resolvable("robolectricClasspath") {
    extendsFrom(robolectric.get())
    attributes.attribute(unpackedAar, true)
}
configurations.testImplementation { extendsFrom(robolectric.get()) }

dependencies {
    attributesSchema { attribute(unpackedAar) }
    artifactTypes.create("aar") { attributes.attribute(unpackedAar, false) }
    registerTransform(UnpackAar::class.java) {
        from.attribute(unpackedAar, false).attribute(artifactType, "aar")
        to.attribute(unpackedAar, true).attribute(artifactType, "jar")
    }

    implementation("org.jetbrains.kotlinx:kotlinx-coroutines-android:$coroutinesVersion")
    compileOnly("com.google.android:android:4.1.1.4")

    robolectric("junit:junit:4.13.2")
    robolectric("org.robolectric:robolectric:4.9")
    robolectric("androidx.test:core:1.2.0")
    robolectric("androidx.test:monitor:1.2.0")
    // Needed by the Robolectric runner; inside the sandbox, Robolectric provides the framework of the API level under test.
    robolectric("com.google.android:android:4.1.1.4")

    proguard("com.guardsquare:proguard-base:7.10.0")
    r8("com.android.tools:r8:8.13.25")
    coroutinesAndroid("org.jetbrains.kotlinx:kotlinx-coroutines-android:$coroutinesVersion")
    androidxAnnotation("androidx.annotation:annotation:1.1.0")
}

kotlin {
    jvmToolchain(17)
}

val appJar = tasks.jar.flatMap { it.archiveFile }
val appRules = file("shrinker-rules.pro")

// The Android Gradle Plugin passes these files from the libraries' jars to the shrinkers.
val proguardConsumerRules = tasks.register<Sync>("extractProguardConsumerRules") {
    from(zipTree(coroutinesAndroid.singleFile)) {
        include("META-INF/com.android.tools/proguard/*.pro")
    }
    includeEmptyDirs = false
    into(layout.buildDirectory.dir("consumer-rules/proguard"))
}
val r8ConsumerRules = tasks.register<Sync>("extractR8ConsumerRules") {
    configurations.runtimeClasspath.get().forEach { jar ->
        from(zipTree(jar)) {
            include("META-INF/com.android.tools/r8/*.pro", "META-INF/com.android.tools/r8-from-*/*.pro")
            eachFile { path = "${jar.nameWithoutExtension}/$path" }
        }
    }
    includeEmptyDirs = false
    duplicatesStrategy = DuplicatesStrategy.FAIL
    into(layout.buildDirectory.dir("consumer-rules/r8"))
}

fun File.proFiles(): List<File> = walkTopDown().filter { it.isFile && it.extension == "pro" }.sorted().toList()

val androidJars = platformZips.mapValues { (sdk, platformZip) ->
    tasks.register<Sync>("extractAndroidJar$sdk") {
        from(zipTree(platformZip.singleFile)) {
            include("*/android.jar")
            eachFile { path = name }
        }
        includeEmptyDirs = false
        into(layout.buildDirectory.dir("android-sdk/$sdk"))
    }.map { File(it.destinationDir, "android.jar") }
}

/** Libraries that ProGuard does not process, so they are needed at runtime as they are. */
val proguardLibraries = configurations.runtimeClasspath.map { classpath ->
    classpath.filter { it.name != coroutinesAndroid.singleFile.name }
}

val shrunkTests = mutableListOf<TaskProvider<Test>>()

fun registerShrunkTest(name: String, shrink: TaskProvider<JavaExec>, libraries: Any, minSdk: Int) {
    shrunkTests += tasks.register<Test>(name) {
        description = "Runs MainDispatcherTest against the output of ${shrink.name}."
        group = "verification"
        testClassesDirs = sourceSets.test.get().output.classesDirs
        classpath = files(sourceSets.test.get().output, shrink, libraries, robolectricClasspath)
        systemProperty("robolectric.enabledSdks", testedSdks.filter { it >= minSdk }.joinToString(","))
    }
}

platforms.keys.forEach { sdk ->
    val shrink = tasks.register<JavaExec>("proguardCompileSdk$sdk") {
        description = "Shrinks the app with ProGuard against the public android.jar of API $sdk."
        val androidJar = androidJars.getValue(sdk)
        val rulesDir = proguardConsumerRules.map { it.destinationDir }
        val outputJar = layout.buildDirectory.file("shrunk/proguard-compileSdk$sdk.jar")
        val libraries = proguardLibraries
        inputs.files(appJar, coroutinesAndroid, libraries, androidxAnnotation, androidJar, rulesDir, appRules)
        outputs.file(outputJar)
        classpath = proguard
        mainClass = "proguard.ProGuard"
        argumentProviders.add(CommandLineArgumentProvider {
            buildList {
                // The application and the library under test are the program;
                // the rest are libraries, so that only their references are checked.
                add("-injars"); add(appJar.get().asFile.absolutePath)
                add("-injars"); add(coroutinesAndroid.singleFile.absolutePath)
                (libraries.get() + androidxAnnotation).forEach { add("-libraryjars"); add(it.absolutePath) }
                // The public android.jar also contains the `java.*` classes available on Android.
                add("-libraryjars"); add(androidJar.get().absolutePath)
                add("-outjars"); add(outputJar.get().asFile.absolutePath)
                (rulesDir.get().proFiles() + appRules).forEach { add("-include"); add(it.absolutePath) }
            }
        })
    }
    registerShrunkTest("testProguardCompileSdk$sdk", shrink, proguardLibraries, minSdk = 1)
}

r8Builds.forEach { (sdk, minSdk) ->
    val shrink = tasks.register<JavaExec>("r8CompileSdk${sdk}MinSdk$minSdk") {
        description = "Shrinks the app with R8 against the public android.jar of API $sdk for minSdk $minSdk."
        val androidJar = androidJars.getValue(sdk)
        val rulesDir = r8ConsumerRules.map { it.destinationDir }
        val outputJar = layout.buildDirectory.file("shrunk/r8-compileSdk$sdk-minSdk$minSdk.jar")
        val minSdkRules = layout.buildDirectory.file("shrunk/r8-minSdk$minSdk.pro")
        val program = configurations.runtimeClasspath
        inputs.files(appJar, program, androidxAnnotation, androidJar, rulesDir, appRules)
        inputs.property("minSdk", minSdk)
        outputs.file(outputJar)
        classpath = r8
        mainClass = "com.android.tools.r8.R8"
        argumentProviders.add(CommandLineArgumentProvider {
            buildList {
                // Class files instead of dex, so that the result can run on the JVM under Robolectric.
                // R8 doesn't accept `--min-api` then, so `minSdkRules` state what it would assume.
                addAll(listOf("--release", "--classfile"))
                add("--lib"); add(androidJar.get().absolutePath)
                androidxAnnotation.forEach { add("--lib"); add(it.absolutePath) }
                (rulesDir.get().proFiles() + appRules + minSdkRules.get().asFile).forEach {
                    add("--pg-conf"); add(it.absolutePath)
                }
                add("--output"); add(outputJar.get().asFile.absolutePath)
                // As in an Android build, the application and all its dependencies are the program.
                add(appJar.get().asFile.absolutePath)
                program.get().forEach { add(it.absolutePath) }
            }
        })
        doFirst {
            outputJar.get().asFile.delete()
            // When compiling to dex, R8 assumes that the code never runs below its `--min-api`.
            minSdkRules.get().asFile.writeText(
                "-assumevalues class android.os.Build\$VERSION {\n" +
                    "    int SDK_INT return $minSdk..2147483647;\n" +
                    "}\n"
            )
        }
    }
    registerShrunkTest("testR8CompileSdk${sdk}MinSdk$minSdk", shrink, files(), minSdk)
}

tasks.withType<Test>().configureEach {
    useJUnit()
    // Robolectric downloads the Android framework jars itself, bypassing Gradle's repositories.
    if (System.getenv("CACHE_REDIRECTOR")?.toBoolean() == true) {
        systemProperty("robolectric.dependency.repo.url", "https://cache-redirector.jetbrains.com/maven-central")
    }
}

tasks.register("testProguard") {
    description = "Shrinks the app with ProGuard in every configuration and runs the results."
    dependsOn(shrunkTests.filter { it.name.startsWith("testProguard") })
}

tasks.register("testR8") {
    description = "Shrinks the app with R8 in every configuration and runs the results."
    dependsOn(shrunkTests.filter { it.name.startsWith("testR8") })
}

tasks.check {
    dependsOn(shrunkTests)
}
