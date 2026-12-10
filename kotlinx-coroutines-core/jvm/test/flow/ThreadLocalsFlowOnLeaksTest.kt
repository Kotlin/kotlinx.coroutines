package kotlinx.coroutines.flow

import kotlinx.coroutines.*
import kotlinx.coroutines.testing.*
import java.lang.ref.WeakReference
import kotlin.coroutines.AbstractCoroutineContextElement
import kotlin.coroutines.Continuation
import kotlin.coroutines.ContinuationInterceptor
import kotlin.coroutines.CoroutineContext
import kotlin.test.*

/* qwwdfsad: the test relies on System.gc() actually collecting the garbage.
 * If these tests flake on CI, first check that JDK/GC setup in not an issue.
 * Tests are pretty timing-sensitive and flake ehavily on our virtualized Windows environment */
private const val ACTUALLY_CHECK_FOR_LEAKS = false

/*
 * Copy of [ThreadLocalCustomContinuationInterceptorTest].
 */
class ThreadLocalCustomContinuationInterceptorFlowOnTest : TestBase() {

    private class CustomContinuationInterceptor(private val delegate: ContinuationInterceptor) :
        AbstractCoroutineContextElement(ContinuationInterceptor), ContinuationInterceptor {

        override fun <T> interceptContinuation(continuation: Continuation<T>): Continuation<T> {
            return delegate.interceptContinuation(continuation)
        }
    }

    private class CustomNeverEqualContinuationInterceptor(private val delegate: ContinuationInterceptor) :
        AbstractCoroutineContextElement(ContinuationInterceptor), ContinuationInterceptor {

        override fun <T> interceptContinuation(continuation: Continuation<T>): Continuation<T> {
            return delegate.interceptContinuation(continuation)
        }

        override fun equals(other: Any?) = false
    }

    @Test(timeout = 20_000L)
    fun testDefaultDispatcherNoSuspension() = ensureFlowOnGCed(Dispatchers.Default, suspend = false)

    @Test(timeout = 20_000L)
    fun testDefaultDispatcher() = ensureFlowOnGCed(Dispatchers.Default, suspend = true)

    @Test(timeout = 20_000L)
    fun testNonCoroutineDispatcher() = ensureFlowOnGCed(
        CustomContinuationInterceptor(Dispatchers.Default),
        suspend = true
    )

    @Test(timeout = 20_000L)
    fun testNonCoroutineDispatcherSuspension() = ensureFlowOnGCed(
        CustomContinuationInterceptor(Dispatchers.Default),
        suspend = false
    )

    // Note asymmetric equals codepath always goes through the channel path in flowOn, thus the separate test case

    @Test(timeout = 20_000L)
    fun testNonCoroutineDispatcherAsymmetricEquals() =
        ensureFlowOnGCed(
            CustomNeverEqualContinuationInterceptor(Dispatchers.Default),
            suspend = true
        )

    @Test(timeout = 20_000L)
    fun testNonCoroutineDispatcherAsymmetricEqualsSuspension() =
        ensureFlowOnGCed(
            CustomNeverEqualContinuationInterceptor(Dispatchers.Default),
            suspend = false
        )

    @Test(timeout = 20_000L)
    fun testDefaultDispatcherThrowing() = ensureFlowOnGCed(
        Dispatchers.Default, suspend = false, throwing = true
    )

    @Test(timeout = 20_000L)
    fun testNonCoroutineDispatcherThrowing() = ensureFlowOnGCed(
        CustomContinuationInterceptor(Dispatchers.Default), suspend = false, throwing = true
    )

    @Volatile
    private var letThatSinkIn: Any = "What is my purpose? To frag the garbage collctor"

    private fun ensureFlowOnGCed(coroutineContext: CoroutineContext, suspend: Boolean, throwing: Boolean = false) {
        fun forceGcUntilRefIsCleaned(ref: WeakReference<CoroutineName>) {
            while (ref.get() != null) {
                System.gc()
                letThatSinkIn = LongArray(1024 * 1024)
            }
        }

        runTest {
            lateinit var ref: WeakReference<CoroutineName>
            val job = GlobalScope.launch(coroutineContext) {
                val coroutineName = CoroutineName("Yo")
                ref = WeakReference(coroutineName)
                try {
                    flow<Unit> {
                        if (suspend) {
                            delay(1)
                        }
                        if (throwing) {
                            throw TestException()
                        }
                    }.flowOn(coroutineName).collect()
                } catch (_: TestException) {
                    assertTrue(throwing)
                }
            }
            job.join()

            if (ACTUALLY_CHECK_FOR_LEAKS) {
                forceGcUntilRefIsCleaned(ref)
            }
        }
    }
}

