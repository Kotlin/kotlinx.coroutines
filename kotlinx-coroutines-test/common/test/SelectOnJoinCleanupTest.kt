package kotlinx.coroutines.test

import kotlinx.coroutines.*
import kotlinx.coroutines.selects.*
import kotlin.test.*

class SelectOnJoinCleanupTest {
    @Test
    fun testCancellationAfterJoinDuringRegistration() = runTest {
        val target = Job()
        val job = launch {
            val receiver = currentCoroutineContext().job
            select<Unit> {
                target.onJoin { fail("Cancelled select ran its join block") }
                onTimeout(1000) { fail("Pending timeout ran") }
                target.complete()
                receiver.cancel()
            }
        }
        job.join()
        assertTrue(job.isCancelled)
        advanceUntilIdle()
        assertEquals(0L, currentTime)
    }
}
