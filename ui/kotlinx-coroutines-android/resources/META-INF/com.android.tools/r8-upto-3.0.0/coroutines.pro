# When editing this file, update the following files as well for AGP 3.6.0+:
# - META-INF/com.android.tools/proguard/coroutines.pro
# - META-INF/proguard/coroutines.pro

# After R8 3.0.0 (or probably sometime before that), R8 learned how to optimize
# classes mentioned in META-INF/services files, and explicitly -keeping them
# disables these optimizations.
# https://github.com/Kotlin/kotlinx.coroutines/issues/3111
-keep class kotlinx.coroutines.android.AndroidDispatcherFactory {*;}
-keep class kotlinx.coroutines.android.AndroidExceptionPreHandler {*;}

# `Dispatchers.Main` calls `Handler.createAsync` (absent from the public SDK before API 28) and
# the `Handler(Looper, Handler.Callback, boolean)` constructor (present on devices since API 17, but not in the public SDK).
# Both calls only happen on API levels where they exist.
-dontwarn kotlinx.coroutines.android.HandlerDispatcherKt
