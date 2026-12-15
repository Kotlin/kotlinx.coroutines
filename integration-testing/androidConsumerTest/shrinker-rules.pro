# The app's own rules, used by both ProGuard and R8.
# The rules shipped in the libraries' jars are added by the build script, as the Android Gradle Plugin would.

# App entry points, called by the tests
-keep class app.ConsumerApp {
    public static <methods>;
}
-dontobfuscate

# Lambdas compiled to `invokedynamic` are desugared before shrinking in Android builds with ProGuard,
# so ProGuard never sees references to this class there; it's absent from android.jar.
-dontwarn java.lang.invoke.LambdaMetafactory
