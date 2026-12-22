package kotlinx.coroutines.selects

import kotlinx.coroutines.*
import kotlinx.coroutines.channels.*
import kotlinx.coroutines.sync.*
import kotlinx.coroutines.testing.*
import kotlin.coroutines.*
import kotlin.test.*

@Suppress("DEPRECATION")
class SelectBuilderExceptionTest : TestBase() {
    private class TrackingDelay : CoroutineDispatcher(), Delay {
        var disposed = 0

        override fun dispatch(context: CoroutineContext, block: Runnable) = block.run()

        override fun scheduleResumeAfterDelay(timeMillis: Long, continuation: CancellableContinuation<Unit>) =
            error("Unexpected delay")

        override fun invokeOnTimeout(timeMillis: Long, block: Runnable, context: CoroutineContext): DisposableHandle =
            DisposableHandle { disposed++ }
    }

    @Test
    fun testBuilderFailureAfterRegistration() = runTest {
        val delay = TrackingDelay()
        withContext(delay) {
            val failure = TestException()
            val target = Job()
            val thrown = assertFailsWith<TestException> {
                select<Unit> {
                    onTimeout(100) { expectUnreached() }
                    target.onJoin { expectUnreached() }
                    onTimeout(200) { expectUnreached() }
                    target.complete()
                    throw failure
                }
            }
            assertSame(failure, thrown)
            assertEquals(2, delay.disposed)
        }
    }

    @Test
    fun testBuilderFailureAfterReceive() = runTest {
        val dropped = mutableListOf<Int>()
        val channel = Channel<Int>(1, onUndeliveredElement = { dropped.add(it) })
        channel.send(1)
        assertFailsWith<TestException> {
            select<Unit> {
                channel.onReceive { expectUnreached() }
                throw TestException()
            }
        }
        assertEquals(listOf(1), dropped)
    }

    @Test
    fun testSelectedBlockFailureDoesNotDiscardReceivedElement() = runTest {
        val channel = Channel<Int>(1, onUndeliveredElement = { expectUnreached() })
        channel.send(1)
        assertFailsWith<TestException> {
            select<Unit> { channel.onReceive { throw TestException() } }
        }
    }

    @Test
    fun testBuilderFailureAfterLock() = runTest {
        val mutex = Mutex()
        val owner = Any()
        assertFailsWith<TestException> {
            select<Unit> {
                mutex.onLock(owner) { expectUnreached() }
                throw TestException()
            }
        }
        assertFalse(mutex.isLocked)
    }

    @Test
    fun testBuilderFailureWithAlreadyHeldLock() = runTest {
        val mutex = Mutex()
        val owner = Any()
        mutex.lock(owner)
        assertFailsWith<TestException> {
            select<Unit> {
                mutex.onLock(owner) { expectUnreached() }
                throw TestException()
            }
        }
        assertTrue(mutex.holdsLock(owner))
        mutex.unlock(owner)
    }
}
