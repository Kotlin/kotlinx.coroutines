# Contributing Guidelines

There are two main ways to contribute to the project &mdash; submitting issues and submitting 
fixes/changes/improvements via pull requests.

## LLM policy

Sending us LLM output is only allowed for automating the routine in trivial cases,
when there is only a single obvious way to do something.
This is not limited to code: any discussions, such as pull request descriptions or issue comments,
are subject to the same restriction.

Some examples of trivial cases:

- Implementing obvious refactorings, like replacing `import org.junit.Test` with `import kotlin.test.Test`.
- Generating test cases for function overloads after having written a test suite for one overload manually.
- Listing differences between large arrays of difficult-to-parse data.
- When filing an issue, minifying a reproducer, a memory dump or a stack trace.

Using an LLM to translate a comment from another language into English is permitted,
as long as the original message is attached.

## Submitting issues

Both bug reports and feature requests are welcome.
Submit issues [here](https://github.com/Kotlin/kotlinx.coroutines/issues).
Check the [security policy](SECURITY.md) if you found a security vulnerability.
Questions about usage and general inquiries are better suited for [StackOverflow](https://stackoverflow.com)
or the `#coroutines` channel in [KotlinLang Slack](https://surveys.jetbrains.com/s3/kotlin-slack-sign-up).
There, questions get answered much quicker than they do in this issue tracker,
while also reducing the load on the maintainers.

### Commenting on issues

Describing why you're interested in some specific issue helps us a lot with looking for the best solution.
The more experiences, concerns, or suggestions get shared, the better!
If you feel that something you know hasn't been said (or even if the issue discussion is too long to actually
make sure of it), please do not hesitate to drop a line.

If you feel like your case was already described and you have nothing to add, please still let us know about
your interest by leaving a smiley (👍)! We use these as indicators of demand.

Please note that there is no need to leave a comment in this case, though.
"+1"-style remarks or questions about the progress on an issue do not bring anything new
and only create noise, complicating the job of finding insight in the discussion.
Please avoid this. We reserve the right to delete such comments.

## Submitting PRs

We love PRs. Submit PRs [here](https://github.com/Kotlin/kotlinx.coroutines/pulls).
However, please keep in mind that maintainers will have to support the resulting code of the project,
so do familiarize yourself with the following guidelines. 

* All development (both new features and bug fixes) is performed in the `develop` branch.
  * The `master` branch contains the sources of the most recently released version.
  * Base your PRs against the `develop` branch.
  * The `develop` branch is pushed to the `master` branch during release.
  * Documentation can be updated directly in the `master` branch.
* If you fix documentation:
  * After fixing/changing code examples in the [`docs`](docs) folder or updating any references in the markdown files
    run the [Knit tool](#running-the-knit-tool) and commit the resulting changes as well. 
    The tests will not pass otherwise.
  * If you plan extensive rewrites/additions to the docs, then please [contact the maintainers](#contacting-maintainers)
    to coordinate the work in advance.
* If you make any code changes, follow the [code style](#code-style).
  * [Build the project](#building) to make sure everything works and passes the tests.
* If you intend to make a non-trivial change (that is, if there is more than one way to do it):
  * Do not use an LLM to author the code.
  * Make sure there is an open issue about it.
* If you fix a bug:
  * Note that what is a bug for some can be a feature for others.
    Are you truly fixing a problem? Is there an open issue about it?
  * Write the test that reproduces the bug.
  * Fixes without tests are accepted only in exceptional circumstances if it can be shown that writing the 
    corresponding test is too hard or otherwise impractical.
  * Follow the style of writing tests that is used in this project: 
    name test functions as `testXxx`. Don't use backticks in test names.
* If you implement a feature:
  * Before setting out to work on a problem, comment on the existing issue or create one,
    proposing a solution and gathering feedback first before implementing it.
    PRs that introduce non-trivial changes without the corresponding issue with positive feedback
    about the proposed implementation are very unlikely to be approved or reviewed.
  * All new APIs must come with documentation and tests.
  * All new APIs are initially released with the `@ExperimentalCoroutinesApi` annotation and graduate later.
  * [Update the public API dumps](#updating-the-public-api-dump) and commit the resulting changes as well. 
    It will not pass the tests otherwise.

## Code style

Follow the [Kotlin Coding Conventions](https://kotlinlang.org/docs/reference/coding-conventions.html).

Use 4 spaces for indentation.
Do not add extra newlines in function bodies: if you feel that blocks of code should be logically separated,
then separate them with a comment instead.

Use compiler warning and error suppressions sparingly.
Only suppress a problem if there is no obvious alternative or all alternatives are demonstrably inferior,
prefer scoping the suppression narrowly, and explain the necessity to trick the compiler in a comment.
The unconditionally allowed common patterns of benign error suppressions:

- `@Suppress("DEPRECATION")` or `@Suppress("DEPRECATION_ERROR")` for testing or preserving compatibility with
  a deprecated API, both internal to the library and coming from other libraries.
- `@Suppress("INVISIBLE_REFERENCE")` for either exposing internal Kotlin APIs that we need
  (`InlineOnly`, `LowPriorityInOverloadResolution`),
  or for accessing the internal `kotlinx-coroutines-core` APIs from other modules.
  Tracking issue for the latter: [KT-62688](https://youtrack.jetbrains.com/issue/KT-62688).
- `@Suppress("UNCHECKED_CAST")` in performance-sensitive code where the internal state of a data structure is
  represented as `Any?`.
- `@Suppress("UNUSED_PARAMETER")` in functions implementing a given callback type without using all their parameters.
- `@Suppress("NOTHING_TO_INLINE")` in performance-sensitive code where a small snippet is extracted into a function
  for reusability and readability but shouldn't go through a function call.
- `@Suppress("LEAKED_IN_PLACE_LAMBDA", "WRONG_INVOCATION_KIND")`
  when specifying an `InvocationKind.EXACTLY_ONCE` contract in coroutine builders.
- `@Suppress("unused")` on a reference that is intentionally preserved to avoid it being removed from a weak map.
- `@Suppress("PLATFORM_CLASS_MAPPED_TO_KOTLIN")` on the JVM for accessing `Object.wait` and `Object.notifyAll`.

## Building

This library is built with Gradle. 

* Run `./gradlew build` to build, also running all of the tests.
* Run `./gradlew <module>:check` to test the module you are working with to speed
  things up during development.
* Run `./gradlew <module>:jvmTest` to perform only the fast JVM tests of a multiplatform module.
* Run `./gradlew <module>:jvmTest -Pstress=true` to run both fast and slow JVM tests.

### Environment requirements

JDK >= 17 referred to by the `JAVA_HOME` environment variable.

### Running the Knit tool

* Use [Knit](https://github.com/Kotlin/kotlinx-knit/blob/main/README.md) for updates to documentation:
  * Run `./gradlew knit` to update the example files, links, tables of content.
  * Commit the updated documents and examples together with other changes.

### Updating the public API dump

* Use the Kotlin Gradle Plugin's ABI validation for updates to public API:
  * Run `./gradlew updateLegacyAbi` to update API index files.
  * Commit the updated API indexes together with other changes.

## Releases

* The full release procedure checklist is [here](RELEASE.md).

## Contacting maintainers

* If something cannot be done, not convenient, or does not work &mdash; submit an [issue](#submitting-issues).
* "How to do something" questions &mdash; [StackOverflow](https://stackoverflow.com).
* Discussions and general inquiries &mdash; use `#coroutines` channel in [KotlinLang Slack](https://kotl.in/slack).
