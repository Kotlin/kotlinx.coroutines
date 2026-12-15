# When editing this file, update the following files as well:
# - META-INF/com.android.tools/r8-upto-3.0.0/coroutines.pro
# - META-INF/proguard/coroutines.pro

-keep class kotlinx.coroutines.android.AndroidDispatcherFactory {*;}
-keep class kotlinx.coroutines.android.AndroidExceptionPreHandler {*;}

# `Dispatchers.Main` calls `Handler.createAsync` (absent from the public SDK before API 28) and
# the `Handler(Looper, Handler.Callback, boolean)` constructor (present on devices since API 17, but not in the public SDK).
# Both calls only happen on API levels where they exist.
-dontwarn kotlinx.coroutines.android.ApiLevel17to27
-dontwarn kotlinx.coroutines.android.ApiLevelFrom28