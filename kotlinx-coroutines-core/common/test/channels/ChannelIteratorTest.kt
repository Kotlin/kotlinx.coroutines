package kotlinx.coroutines.channels

import kotlinx.coroutines.*
import kotlinx.coroutines.testing.*
import kotlin.test.*

class ChannelIteratorTest : TestBase() {
    @Test
    fun testIteratorClosedHasNextFalse() = runTest {
        TestChannelKind.entries.forEach { kind ->
            val channel = kind.create<Int>()
            val iterator = channel.iterator()
            channel.close()
            assertFalse(iterator.hasNext())
        }
    }

    @Test
    fun testIteratorClosedWithExceptionHasNextThrows() = runTest {
        TestChannelKind.entries.forEach { kind ->
            val channel = kind.create<Int>()
            val iterator = channel.iterator()
            channel.close(TestException())
            assertFailsWith<TestException> { iterator.hasNext() }
        }
    }

    @Test
    fun testCancelledHasNextDoesNotRetainUndeliveredElement() = runTest {
        val undelivered = mutableListOf<Int?>()
        val channel = Channel<Int?>(1, onUndeliveredElement = { undelivered.add(it) })
        val iterator = channel.iterator()
        val receiver = launch(start = CoroutineStart.UNDISPATCHED) {
            assertTrue(iterator.hasNext())
            expectUnreached()
        }
        assertTrue(channel.trySend(1).isSuccess)
        receiver.cancelAndJoin()
        assertEquals(listOf<Int?>(1), undelivered)

        assertTrue(channel.trySend(null).isSuccess)
        channel.close()
        assertTrue(iterator.hasNext())
        assertTrue(iterator.hasNext())
        assertNull(iterator.next())
        assertFalse(iterator.hasNext())
    }

    @Test
    fun testSuspendedHasNextReceivesNull() = runTest {
        val channel = Channel<Int?>()
        val iterator = channel.iterator()
        val receiver = async(start = CoroutineStart.UNDISPATCHED) { iterator.hasNext() }
        channel.send(null)
        channel.close()
        assertTrue(receiver.await())
        assertTrue(iterator.hasNext())
        assertNull(iterator.next())
        assertFalse(iterator.hasNext())
    }

    @Test
    fun testCloseWhileHasNextIsSuspended() = runTest {
        val channel = Channel<Int>()
        val receiver = async(start = CoroutineStart.UNDISPATCHED) { channel.iterator().hasNext() }
        channel.close()
        assertFalse(receiver.await())
    }

    @Test
    fun testCloseWithExceptionWhileHasNextIsSuspended() = runTest {
        val channel = Channel<Int>()
        val receiver = launch(start = CoroutineStart.UNDISPATCHED) {
            assertFailsWith<TestException> { channel.iterator().hasNext() }
        }
        channel.close(TestException())
        receiver.join()
    }
}
