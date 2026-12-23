package app

import kotlinx.coroutines.*
import kotlinx.coroutines.android.*
import java.util.concurrent.atomic.*

/**
 * A minimal "Android application" using `kotlinx-coroutines-android`.
 *
 * The tests call it after it was shrunk together with its dependencies,
 * so its kept API only mentions JDK types: Kotlin and coroutines classes may be gone or changed by then.
 */
object ConsumerApp {
    /** Launches a coroutine in [Dispatchers.Main] that sets [done]. */
    @JvmStatic
    fun launchOnMain(done: AtomicBoolean) {
        CoroutineScope(Dispatchers.Main).launch {
            done.set(true)
        }
    }

    /** Launches a coroutine in [Dispatchers.Main] that sets [done] after [delayMillis]. */
    @JvmStatic
    fun launchDelayedOnMain(delayMillis: Long, done: AtomicBoolean) {
        CoroutineScope(Dispatchers.Main).launch {
            delay(delayMillis)
            done.set(true)
        }
    }

    /** Launches a coroutine in [Dispatchers.Main] that stores the time of the next frame in [frameTimeNanos]. */
    @JvmStatic
    fun awaitFrameOnMain(frameTimeNanos: AtomicLong) {
        CoroutineScope(Dispatchers.Main).launch {
            frameTimeNanos.set(awaitFrame())
        }
    }
}
