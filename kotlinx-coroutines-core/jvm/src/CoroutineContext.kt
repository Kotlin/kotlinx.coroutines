package kotlinx.coroutines

import kotlinx.coroutines.internal.*
import kotlin.coroutines.*
import kotlin.coroutines.jvm.internal.CoroutineStackFrame

/**
 * Creates a context for a new coroutine.
 *
 * See the documentation of this function's common-code implementation for a general overview.
 * Here, the JVM-specific details are described.
 *
 * - If the [debug mode][DEBUG_PROPERTY_NAME] is enabled,
 *   [newCoroutineContext] assigns a unique identifier to every coroutine for tracking it.
 *   The ID is visible in [toString] of the coroutine context or its job and in the thread name,
 *   as well as in the dumps produced by the `kotlinx-coroutines-debug` module.
 * - [CopyableThreadContextElement] values are combined.
 *   If both the parent and [context] have the same [CopyableThreadContextElement]
 *   (when their [key][CoroutineContext.Key] is equal),
 *   the values are [merged][CopyableThreadContextElement.mergeForChild].
 *   If only the parent or only the [context] has the [CopyableThreadContextElement],
 *   the value is [copied][CopyableThreadContextElement.copyForChild].
 */
@ExperimentalCoroutinesApi
public actual fun CoroutineScope.newCoroutineContext(context: CoroutineContext): CoroutineContext {
    val combined = foldCopies(coroutineContext, context)
    val debug = if (DEBUG) combined + CoroutineId(COROUTINE_ID.incrementAndGet()) else combined
    return if (combined !== Dispatchers.Default && combined[ContinuationInterceptor] == null)
        debug + Dispatchers.Default else debug
}

/**
 * Creates a context for coroutine builder functions that launch a lexically scoped coroutine with a different context,
 * e.g. [withContext].
 * @suppress
 */
@InternalCoroutinesApi
public actual fun CoroutineContext.newCoroutineContext(addedContext: CoroutineContext): CoroutineContext {
    /*
     * Fast-path: we only have to copy/merge if 'addedContext' (which typically has one or two elements)
     * contains copyable elements.
     */
    if (!addedContext.hasCopyableElements()) return this + addedContext
    // Similar to foldCopies, but because no new coroutine is launched, CTCEs existing only in the original context do
    // not need to be copied. The added context is folded into the original like the default implementation of
    // CoroutineContext.plus.
    return addedContext.fold(this) { result, element ->
        if (element !is CopyableThreadContextElement<*>) return@fold result + element // not CTCE, append normally
        val oldElement = (result[element.key] as? CopyableThreadContextElement<*>)
            ?: return@fold result + element.copyForChild() // new CTCE or overwriting non-CTCE, append copy
        // otherwise, overwrite oldElement with merged CTCE
        result.replace(element.key, oldElement.mergeForChild(element))
    }
}

private fun CoroutineContext.hasCopyableElements(): Boolean = when (this) {
    // Fast-path: avoid calling fold for single element contexts, which is the most common case for the added context.
    is CopyableThreadContextElement<*> -> true
    is CoroutineContext.Element -> false
    else -> fold(false) { result, it -> result || it is CopyableThreadContextElement<*> }
}

/**
 * Folds two contexts properly applying [CopyableThreadContextElement] rules when creating a new coroutine.
 *
 * The rules are as follows:
 * - If both contexts have the same (by key) CTCE, they are [merged][CopyableThreadContextElement.mergeForChild].
 * - The CTCEs that one context has and the other does not are [copied][CopyableThreadContextElement.copyForChild].
 * - Every non-CTCE is added to the resulting context as is.
 */
private fun foldCopies(originalContext: CoroutineContext, appendContext: CoroutineContext): CoroutineContext {
    // Fast-path: we can use a simpler fold pass over originalContext to copy CTCEs if appendContext does not contain
    // CTCEs. appendContext being empty is the most common case for new coroutines, so we check that explicitly first.
    if (appendContext === EmptyCoroutineContext || !appendContext.hasCopyableElements()) {
        // Fold originalContext into itself, overwriting CTCEs with copies while leaving other elements alone.
        return originalContext.fold(originalContext) { result, element ->
            if (element !is CopyableThreadContextElement<*>) return@fold result // not CTCE, leave it alone
            result.replace(element.key, element.copyForChild()) // CTCE, overwrite with copy
            // no merging necessary because no CTCEs in appendContext
        } + appendContext // so just append all of it normally
    }

    // Slow-path: appendContext contains one or more CTCEs. We'll need two fold passes over both originalContext and
    // appendContext to merge CTCEs found in both contexts, copy CTCEs found in one context but not the other, and
    // append any remaining elements in appendContext to originalContext.
    var leftoverContext = appendContext
    // Fold originalContext into itself, overwriting CTCEs with copies or merges while leaving other elements alone.
    val folded = originalContext.fold(originalContext) { result, element ->
        if (element !is CopyableThreadContextElement<*>) return@fold result // not CTCE, leave it alone
        val newElement = leftoverContext[element.key]
        if (newElement == null) {
            // no matching CTCE in appendContext
            result.replace(element.key, element.copyForChild()) // overwrite with copy
        } else {
            // found matching CTCE in appendContext
            leftoverContext = leftoverContext.minusKey(element.key) // remove matching element from appendContext
            result.replace(element.key, element.mergeForChild(newElement)) // then overwrite element with merged CTCE
        }
    }
    // Fold remaining elements in leftoverContext into the folded originalContext. Any remaining CTCEs are new and must
    // be copied; non-CTCE elements are appended normally.
    return leftoverContext.fold(folded) { result, element ->
        if (element !is CopyableThreadContextElement<*>) return@fold result + element // not CTCE, append normally
        result + element.copyForChild() // new CTCE, append copy
    }
}

private fun CoroutineContext.replace(key: CoroutineContext.Key<*>, replacement: CoroutineContext): CoroutineContext =
    if (replacement[key] != null) this + replacement else minusKey(key) + replacement

/**
 * Executes a block using a given coroutine context.
 */
internal actual inline fun <T> withCoroutineContext(context: CoroutineContext, countOrElement: Any?, block: () -> T): T {
    val oldValue = updateThreadContext(context, countOrElement)
    try {
        return block()
    } finally {
        restoreThreadContext(context, oldValue)
    }
}

/**
 * Executes a block using a context of a given continuation.
 */
internal actual inline fun <T> withContinuationContext(continuation: Continuation<*>, countOrElement: Any?, block: () -> T): T {
    val context = continuation.context
    val oldValue = updateThreadContext(context, countOrElement)
    val undispatchedCompletion = if (oldValue !== NO_THREAD_ELEMENTS) {
        // Only if some values were replaced we'll go to the slow path of figuring out where/how to restore them
        continuation.updateUndispatchedCompletion(context, oldValue)
    } else {
        null // fast path -- don't even try to find undispatchedCompletion as there's nothing to restore in the context
    }
    try {
        return block()
    } finally {
        if (undispatchedCompletion == null || undispatchedCompletion.clearThreadContext()) {
            restoreThreadContext(context, oldValue)
        }
    }
}

internal fun Continuation<*>.updateUndispatchedCompletion(context: CoroutineContext, oldValue: Any?): WithThreadLocalState? {
    if (this !is CoroutineStackFrame) return null
    /*
     * Fast-path to detect whether we have undispatched coroutine at all in our stack.
     *
     * Implementation note.
     * If we ever find that stackwalking for thread-locals is way too slow, here is another idea:
     * 1) Store undispatched coroutine right in the `UndispatchedMarker` instance
     * 2) To avoid issues with cross-dispatch boundary, remove `UndispatchedMarker`
     *    from the context when creating dispatched coroutine in `withContext`.
     *    Another option is to "unmark it" instead of removing to save an allocation.
     *    Both options should work, but it requires more careful studying of the performance
     *    and, mostly, maintainability impact.
     */
    val potentiallyHasUndispatchedCompletion = context[UndispatchedMarker] !== null
    if (!potentiallyHasUndispatchedCompletion) return null
    val completion = undispatchedCompletion()
    completion?.saveThreadContext(context, oldValue)
    return completion
}

internal tailrec fun CoroutineStackFrame.undispatchedCompletion(): WithThreadLocalState? {
    // Find direct completion of this continuation
    val completion: CoroutineStackFrame = when (this) {
        is DispatchedCoroutine<*> -> return null
        else -> callerFrame ?: return null // something else -- not supported
    }
    if (completion is WithThreadLocalState) return completion // found UndispatchedCoroutine or UndispatchedContinuation!
    return completion.undispatchedCompletion() // walk up the call stack with tail call
}

// Used by withContext when context changes, but dispatcher stays the same
internal actual class UndispatchedCoroutine<in T> actual constructor (
    context: CoroutineContext,
    uCont: Continuation<T>,
) : ScopeCoroutine<T>(UndispatchedMarker.install(context), uCont),
    WithThreadLocalState
{
    private val threadState: ThreadLocalState = ThreadLocalState(context, uCont.context[ContinuationInterceptor])

    override fun afterCompletionUndispatched() {
        threadState.clearThreadLocal()
    }

    override fun afterResume(state: Any?) {
        threadState.clearThreadLocal()
        // resume undispatched -- update context but stay on the same dispatcher
        val result = recoverResult(state, uCont)
        withContinuationContext(uCont, null) {
            uCont.resumeWith(result)
        }
    }

    override fun saveThreadContext(context: CoroutineContext, oldValue: Any?) =
        threadState.saveThreadContext(context, oldValue)

    override fun clearThreadContext(): Boolean =
        threadState.clearThreadContext()
}

internal actual class UndispatchedContinuation<in T> actual constructor(
    private val uCont: Continuation<T>,
    // Must have the `UndispatchedMarker` by convention.
    actual override val context: CoroutineContext,
): Continuation<T>, CoroutineStackFrame, WithThreadLocalState {
    private val threadState: ThreadLocalState = ThreadLocalState(context, uCont.context[ContinuationInterceptor])

    init {
        assert { context[UndispatchedMarker] !== null }
    }

    actual override val callerFrame: CoroutineStackFrame?
        get() = uCont as? CoroutineStackFrame

    actual override fun resumeWith(result: Result<T>) {
        threadState.clearThreadLocal()
        withContinuationContext(uCont, null) {
            uCont.resumeWith(result)
        }
    }

    actual override fun getStackTraceElement(): StackTraceElement? = null

    override fun saveThreadContext(context: CoroutineContext, oldValue: Any?) =
        threadState.saveThreadContext(context, oldValue)

    override fun clearThreadContext(): Boolean =
        threadState.clearThreadContext()

    actual fun afterResumeUndispatched() {
        threadState.clearThreadLocal()
    }
}

/**
 * Undispatched continuations capable of handling [ThreadContextElement].
 *
 * Generally, the behavior of [ThreadContextElement] is ensured by calling [ThreadContextElement.updateThreadContext]
 * when resuming a continuation and [ThreadContextElement.restoreThreadContext] when the span of code until the next
 * suspension point is done running.
 * See [DispatchedTask.run], but the simplified form is
 * ```
 * val old = contextElement.updateThreadContext()
 * try {
 *     cont.resume()
 * } finally {
 *     contextElement.restoreThreadContext(old)
 * }
 * ```
 *
 * This works well in simple scenarios.
 * An example, with comments showing the "hidden" code running after resumption and after suspension:
 *
 * ```
 * withContext(newSingleThreadContext("test") + threadLocal.asContextElement("A")) {
 *     // val old1 = updateThreadContext()
 *     println("Before yield()")
 *     // restoreThreadContext(old1)
 *     yield()
 *     // val old2 = updateThreadContext()
 *     println("After yield()")
 *     // restoreThreadContext(old2)
 * }
 * ```
 *
 * Every thread sets the correct context, runs the task, and once the task is finished, restores the original state.
 *
 * This is usually sufficient, but some scenarios fail with such a naive strategy and require the more careful handling
 * provided by this interface.
 * The problem can be illustrated by the following example:
 *
 * ```
 * println("Before: ${threadLocal.get()}")
 * withContext(threadLocal.asContextElement("A")) {
 *     // val old1 = updateThreadContext()
 *     // restoreThreadContext(old1)
 *     yield()
 *     // val old2 = updateThreadContext()
 * }
 * println("After: ${threadLocal.get()}")
 * // restoreThreadContext(old2)
 * yield()
 * ```
 *
 * Whenever the dispatcher does not change, [withContext] does not perform a dispatch on entering or leaving its block.
 * Therefore, the `After` print gets executed before `restoreThreadContext(old2)` does: this is a single section
 * uninterrupted by suspensions.
 * As a result, `After: A` would get printed if we only implemented the [DispatchedTask.run] handling.
 *
 * The purpose of this interface is to restore the original context on exiting undispatched completions:
 *
 * ```
 * println("Before: ${threadLocal.get()}")
 * withContext(threadLocal.asContextElement("A")) {
 *     // val old1 = updateThreadContext() // in withContext, on undispatched start
 *     // restoreThreadContext(old1) // in withContext, on first suspension
 *     yield()
 *     // val old2 = updateThreadContext() // in DispatchedTask.run
 * }
 * // ThreadLocalState.clearThreadLocal() -> restoreThreadContext(old2)
 * println("After: ${threadLocal.get()}")
 * // (DispatchedTask.run skips restoreThreadContext: clearThreadContext() returns false)
 * yield()
 * ```
 */
internal interface WithThreadLocalState {
    fun saveThreadContext(context: CoroutineContext, oldValue: Any?)
    fun clearThreadContext(): Boolean
}

private class ThreadLocalState(
    context: CoroutineContext,
    continuationInterceptor: ContinuationInterceptor?,
) {
    /**
     * The state of [ThreadContextElement]s associated with the current undispatched completion.
     * It is stored in a thread local because this completion can be used concurrently in suspend-resume race scenario.
     * See the following, boiled down example with inlined `withContinuationContext` body:
     * ```
     * val state = saveThreadContext(ctx)
     * try {
     *     invokeSmthWithThisCoroutineAsCompletion() // Completion implies that 'afterResume' will be called
     *     // COROUTINE_SUSPENDED is returned
     * } finally {
     *     thisCoroutine().clearThreadContext() // Concurrently the "smth" could've been already resumed on a different thread
     *     // and it also calls saveThreadContext and clearThreadContext
     * }
     * ```
     *
     * Usage note:
     *
     * This part of the code is performance-sensitive.
     * It is a well-established pattern to wrap various activities into system-specific undispatched
     * `withContext` for the sake of logging, MDC, tracing etc., meaning that there exists thousands of
     * undispatched coroutines.
     * Each access to Java's [ThreadLocal] leaves a footprint in the corresponding Thread's `ThreadLocalMap`
     * that is cleared automatically as soon as the associated thread-local (-> UndispatchedCoroutine) is garbage collected
     * when either the corresponding thread is GC'ed or it cleans up its stale entries on other TL accesses.
     * When such coroutines are promoted to old generation, `ThreadLocalMap`s become bloated and an arbitrary accesses to thread locals
     * start to consume significant amount of CPU because these maps are open-addressed and cleaned up incrementally on each access.
     * (You can read more about this effect as "GC nepotism").
     *
     * To avoid that, we attempt to narrow down the lifetime of this thread local as much as possible:
     * - It's never accessed when we are sure there are no thread context elements
     * - It's cleaned up via [ThreadLocal.remove] as soon as the completion is finished or a suspension
     *   renders the thread-local obsolete.
     */
    private val threadStateToRecover = ThreadLocal<Pair<CoroutineContext, Any?>>()

    /*
     * Indicates that a completion has at least one thread context element associated with it
     * and that 'threadStateToRecover' is going to be set in case of dispatching in order to preserve them.
     * Better than nullable thread-local for easier debugging.
     *
     * It is used as a performance optimization to avoid 'threadStateToRecover' initialization
     * (note: tl.get() initializes thread local),
     * and is prone to false-positives as it is never reset: otherwise
     * it may lead to logical data races between suspensions point where
     * an undispatched coroutine is yet being suspended in one thread while already being resumed
     * in another.
     */
    @Volatile
    private var threadLocalIsSet = false

    init {
        /*
         * This is a hack for a very specific case in #2930 unless #3253 is implemented.
         * 'ThreadLocalStressTest' covers this change properly.
         *
         * The scenario this change covers is the following:
         * 1) The execution is being started as plain non kotlinx.coroutines related suspend function,
         *    e.g. `suspend fun main` or, more importantly, Ktor `SuspendFunGun`, that is invoking
         *    `withContext(tlElement)` which creates `UndispatchedCoroutine`.
         * 2) It (original continuation) is then not wrapped into `DispatchedContinuation` via `intercept()`
         *    and goes neither through `DC.run` nor through `resumeUndispatchedWith` that both
         *    do thread context element tracking.
         * 3) So thread locals never got chance to get properly set up via `saveThreadContext`,
         *    but when `withContext` finishes, it attempts to recover thread locals in its `afterResume`.
         *
         * Here we detect precisely this situation and properly setup context to recover later.
         *
         */
        if (continuationInterceptor !is CoroutineDispatcher) {
            /*
             * We cannot just "read" the elements as there is no such API,
             * so we update-restore it immediately and use the intermediate value
             * as the initial state, leveraging the fact that thread context element
             * is idempotent and such situations are increasingly rare.
             */
            val values = updateThreadContext(context, null)
            restoreThreadContext(context, values)
            saveThreadContext(context, values)
        }
    }

    fun saveThreadContext(context: CoroutineContext, oldValue: Any?) {
        threadLocalIsSet = true // Specify that thread-local is touched at all
        threadStateToRecover.set(context to oldValue)
    }

    fun clearThreadContext(): Boolean {
        return !(threadLocalIsSet && threadStateToRecover.get() == null).also {
            threadStateToRecover.remove()
        }
    }

    fun clearThreadLocal() {
        if (threadLocalIsSet) {
            threadStateToRecover.get()?.let { (ctx, value) ->
                restoreThreadContext(ctx, value)
            }
            threadStateToRecover.remove()
        }
    }
}

internal actual val CoroutineContext.coroutineName: String? get() {
    if (!DEBUG) return null
    val coroutineId = this[CoroutineId] ?: return null
    val coroutineName = this[CoroutineName]?.name ?: "coroutine"
    return "$coroutineName#${coroutineId.id}"
}

private const val DEBUG_THREAD_NAME_SEPARATOR = " @"

@IgnoreJreRequirement // desugared hashcode implementation
@PublishedApi
internal data class CoroutineId(
    // Used by the IDEA debugger via reflection and must be kept binary-compatible, see KTIJ-24102
    val id: Long
) : ThreadContextElement<String>, AbstractCoroutineContextElement(CoroutineId) {
    // Used by the IDEA debugger via reflection and must be kept binary-compatible, see KTIJ-24102
    companion object Key : CoroutineContext.Key<CoroutineId>
    override fun toString(): String = "CoroutineId($id)"

    override fun updateThreadContext(context: CoroutineContext): String {
        val coroutineName = context[CoroutineName]?.name ?: "coroutine"
        val currentThread = Thread.currentThread()
        val oldName = currentThread.name
        var lastIndex = oldName.lastIndexOf(DEBUG_THREAD_NAME_SEPARATOR)
        if (lastIndex < 0) lastIndex = oldName.length
        currentThread.name = buildString(lastIndex + coroutineName.length + 10) {
            append(oldName.substring(0, lastIndex))
            append(DEBUG_THREAD_NAME_SEPARATOR)
            append(coroutineName)
            append('#')
            append(id)
        }
        return oldName
    }

    override fun restoreThreadContext(context: CoroutineContext, oldState: String) {
        Thread.currentThread().name = oldState
    }
}
