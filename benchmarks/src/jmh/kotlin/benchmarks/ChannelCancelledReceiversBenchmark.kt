package benchmarks

import kotlinx.coroutines.*
import kotlinx.coroutines.channels.*
import org.openjdk.jmh.annotations.*
import java.util.concurrent.*

@Warmup(iterations = 5, time = 1)
@Measurement(iterations = 5, time = 1)
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@State(Scope.Thread)
@Fork(2)
open class ChannelCancelledReceiversBenchmark {
    @Param("0", "32", "320", "3200", "32000")
    @JvmField
    var cancelledReceivers = 0

    private val scope = CoroutineScope(Dispatchers.Unconfined)
    private lateinit var channel: Channel<Unit>
    private var received = false

    @Setup(Level.Invocation)
    fun setup() {
        channel = Channel()
        repeat(cancelledReceivers) {
            scope.launch(start = CoroutineStart.UNDISPATCHED) { channel.receive() }.cancel()
        }
        received = false
        scope.launch(start = CoroutineStart.UNDISPATCHED) {
            channel.receive()
            received = true
        }
    }

    @Benchmark
    fun firstSend(): Boolean = channel.trySend(Unit).isSuccess

    @TearDown(Level.Invocation)
    fun checkDelivery() {
        check(received)
    }

    @TearDown
    fun tearDown() {
        scope.cancel()
    }
}
