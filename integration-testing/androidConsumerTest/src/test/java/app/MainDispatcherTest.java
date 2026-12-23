package app;

import android.os.Build;
import android.os.Handler;
import android.os.Looper;
import android.os.Message;
import android.os.MessageQueue;
import java.lang.reflect.Constructor;
import java.lang.reflect.Field;
import java.util.Arrays;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicLong;
import org.junit.Test;
import org.junit.runner.RunWith;
import org.robolectric.annotation.Config;
import org.robolectric.annotation.LooperMode;
import org.robolectric.shadow.api.Shadow;
import org.robolectric.shadows.ShadowLooper;

import static org.junit.Assert.*;

/**
 * Runs {@link ConsumerApp} on the real Android framework of several API levels,
 * either as is or after shrinking it together with its dependencies.
 * <p>
 * Written in Java and calling only the app's kept API:
 * after shrinking, the Kotlin and coroutines classes may be gone or changed.
 * <p>
 * How {@code Dispatchers.Main} creates its {@code Handler}:
 * <ul>
 *     <li>up to API 16: there is no constructor for an async {@code Handler}, so a non-async one is used;</li>
 *     <li>17..27: the {@code @hide} {@code Handler(Looper, Handler.Callback, boolean)} constructor creates an async one;</li>
 *     <li>28+: the public {@code Handler.createAsync} does.</li>
 * </ul>
 * Only 27 (the last level using the hidden constructor) and 28 (the first using {@code createAsync}) are tested:
 * Robolectric 4.9's own environment setup fails on levels below 27 in this project
 * (its shadows reference classes from newer levels),
 * and levels above 28 require its binary resources mode, which needs the Android Gradle Plugin.
 * The build script excludes the levels below an R8 build's {@code minSdk} with {@code robolectric.enabledSdks}.
 */
@RunWith(AppClassLoaderTestRunner.class)
@LooperMode(LooperMode.Mode.PAUSED)
@Config(manifest = Config.NONE, sdk = {27, 28})
public class MainDispatcherTest {

    @Test
    public void hiddenConstructorPresenceMatchesExpectations() {
        Class<?>[] hiddenConstructorParameters = {Looper.class, Handler.Callback.class, boolean.class};
        boolean hasHiddenConstructor = false;
        for (Constructor<?> constructor : Handler.class.getDeclaredConstructors()) {
            hasHiddenConstructor |= Arrays.equals(constructor.getParameterTypes(), hiddenConstructorParameters);
        }
        assertEquals(Build.VERSION.SDK_INT >= 17, hasHiddenConstructor);
    }

    @Test
    public void mainDispatcherUsesAsyncMessagesWhenAvailable() throws Exception {
        // The test runs on the main thread, and the paused main looper only runs tasks when asked to.
        AtomicBoolean done = new AtomicBoolean();
        ConsumerApp.launchOnMain(done);
        Message message = headMessage(Looper.getMainLooper());
        assertNotNull("Dispatchers.Main did not post a message", message);
        assertEquals(Build.VERSION.SDK_INT >= 17, isAsynchronous(message));
        mainLooper().idle();
        assertTrue(done.get());
    }

    @Test
    public void mainDispatcherDelays() {
        AtomicBoolean done = new AtomicBoolean();
        ConsumerApp.launchDelayedOnMain(100, done);
        ShadowLooper mainLooper = mainLooper();
        mainLooper.idleFor(99, TimeUnit.MILLISECONDS);
        assertFalse(done.get());
        mainLooper.idleFor(1, TimeUnit.MILLISECONDS);
        assertTrue(done.get());
    }

    @Test
    public void awaitFrameResumes() {
        AtomicLong frameTimeNanos = new AtomicLong(-1);
        ConsumerApp.awaitFrameOnMain(frameTimeNanos);
        mainLooper().idleFor(1, TimeUnit.SECONDS);
        assertTrue("awaitFrame did not resume", frameTimeNanos.get() >= 0);
    }

    // Not `Shadows.shadowOf`: compiling a call to it needs the classes of all its overloads, absent from the API 16 stubs.
    private static ShadowLooper mainLooper() {
        return Shadow.extract(Looper.getMainLooper());
    }

    // `Looper.getQueue()` is public since API 23, and `MessageQueue.mMessages` is hidden but present on all levels.
    private static Message headMessage(Looper looper) throws Exception {
        MessageQueue queue = (MessageQueue) Looper.class.getDeclaredMethod("getQueue").invoke(looper);
        Field messages = MessageQueue.class.getDeclaredField("mMessages");
        messages.setAccessible(true);
        return (Message) messages.get(queue);
    }

    // Public since API 22; present but hidden before.
    private static boolean isAsynchronous(Message message) throws Exception {
        return (Boolean) Message.class.getDeclaredMethod("isAsynchronous").invoke(message);
    }
}
