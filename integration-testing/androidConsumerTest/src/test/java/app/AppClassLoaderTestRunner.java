package app;

import org.junit.runners.model.FrameworkMethod;
import org.junit.runners.model.InitializationError;
import org.robolectric.RobolectricTestRunner;
import org.robolectric.internal.bytecode.InstrumentationConfiguration;

/**
 * A {@link RobolectricTestRunner} that loads the app's {@code kotlin.*} classes in its sandbox, like the rest of the app.
 * <p>
 * By default, Robolectric leaves {@code kotlin.*} to the test's class loader.
 * After shrinking, the app's classes in {@code kotlin.*} may contain code from {@code kotlinx.*} (for example, inlined),
 * and would then see different {@code kotlinx.*} classes than the rest of the app.
 * On Android, the whole app is in one class loader.
 */
public class AppClassLoaderTestRunner extends RobolectricTestRunner {
    public AppClassLoaderTestRunner(Class<?> testClass) throws InitializationError {
        super(testClass);
    }

    @Override
    protected InstrumentationConfiguration createClassLoaderConfig(FrameworkMethod method) {
        InstrumentationConfiguration.Builder builder = new InstrumentationConfiguration.Builder(super.createClassLoaderConfig(method));
        if (!builder.packagesToNotAcquire.remove("kotlin.")) {
            throw new IllegalStateException("Robolectric no longer excludes kotlin.* from its sandbox; this runner may be unnecessary");
        }
        return builder.build();
    }
}
