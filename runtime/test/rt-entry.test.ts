// `runMain` on Flick's own runtime: the live `Host` services the launcher
// passes with `withHost` become the root of `main`, and what `main` provides
// itself wins.
import assert from "node:assert/strict";
import { test } from "node:test";

import { fail, failed } from "../src/rt/cause.ts";
import { conclude, runMain } from "../src/rt/entry.ts";
import { operation, service } from "../src/rt/handle.ts";
import { withServices } from "../src/rt/layer.ts";
import { hostConsole, hostLiveServices, withHost } from "../src/rt/runner/host.ts";
import { tag } from "../src/tags.ts";

/** `S.op arg` as compiled code performs it. */
const perform = (key: string, op: string, arg: unknown): unknown => {
  const f: unknown = operation(service(key), op, 1);
  if (typeof f !== "function") throw new TypeError("an operation is a function");
  const result: unknown = Reflect.apply(f, undefined, [arg]);
  return result;
};

/** Whether `S.op arg` finds an implementation. */
const provided = (key: string, op: string, arg: unknown): boolean => {
  try {
    perform(key, op, arg);
    return true;
  } catch {
    return false;
  }
};

test("main gets the live host services the launcher passes as its root", async (t) => {
  const written: Array<[string, string]> = [];
  t.mock.method(process.stdout, "write", (s: string) => written.push(["out", s]) > 0);
  t.mock.method(process.stderr, "write", (s: string) => written.push(["err", s]) > 0);
  process.env["FLICK_HOST_ROOT"] = "set";
  const seen: Array<unknown> = [];
  let listed: unknown;
  try {
    await runMain(withHost(hostLiveServices, () => {
      perform("Host.Console", "stdout_line", "from the root");
      perform("Host.Console", "stderr_line", "to stderr");
      perform("Host.Console", "stdout_write", "partial");
      seen.push(perform("Host.Environment", "env", "FLICK_HOST_ROOT"));
      listed = perform("Host.Environment", "vars", undefined);
      seen.push(Array.isArray(perform("Host.Arguments", "args", undefined)));
      seen.push(typeof perform("Host.Clock", "current_time_millis", undefined));
      seen.push(typeof perform("Host.Clock", "monotonic_time_nanos", undefined));
      seen.push(typeof perform("Host.Random", "next", undefined));
    }));
    assert.equal(process.exitCode, 0);
  } finally {
    Reflect.deleteProperty(process.env, "FLICK_HOST_ROOT");
    process.exitCode = 0;
  }
  assert.deepEqual(written, [
    ["out", "from the root\n"],
    ["err", "to stderr\n"],
    ["out", "partial"],
  ]);
  assert.deepEqual(seen.slice(1), [true, "number", "bigint", "number"]);
  assert.equal(Reflect.get(Object(seen[0]), "_tag"), "Some");
  assert.ok(Array.isArray(listed) && listed.some(([name, value]) => name === "FLICK_HOST_ROOT" && value === "set"));
});

test("a main that names only Host.Console gets no clock or random source", async (t) => {
  const written: Array<string> = [];
  t.mock.method(process.stdout, "write", (s: string) => written.push(s) > 0);
  const seen: Array<boolean> = [];
  try {
    await runMain(withHost([hostConsole], () => {
      seen.push(provided("Host.Console", "stdout_line", "console"));
      seen.push(provided("Host.Clock", "current_time_millis", undefined));
      seen.push(provided("Host.Random", "next", undefined));
    }));
    await runMain(() => {
      seen.push(provided("Host.Console", "stdout_line", "never"));
    });
  } finally {
    process.exitCode = 0;
  }
  assert.deepEqual([seen, written], [[true, false, false, false], ["console\n"]]);
});

test("what main provides itself wins over the root services", async (t) => {
  const written: Array<string> = [];
  t.mock.method(process.stdout, "write", (s: string) => written.push(s) > 0);
  const told: Array<string> = [];
  const fake = { stdout_line: (text: string) => void told.push(text) };
  try {
    await runMain(
      withHost(hostLiveServices, () =>
        withServices([[service("Host.Console"), fake]], () => perform("Host.Console", "stdout_line", "mine")),
      ),
    );
  } finally {
    process.exitCode = 0;
  }
  assert.deepEqual([told, written], [["mine"], []]);
});

test("conclude recognizes Prelude.AppError by its computed constructor tag", (t) => {
  const err: Array<string> = [];
  t.mock.method(process.stderr, "write", (s: string) => err.push(s) > 0);
  const code = conclude(
    failed(fail({ _tag: tag("Prelude.AppError.AppError"), _0: { message: "boom" } })),
    undefined,
    [],
  );
  assert.equal(code, 1);
  assert.deepEqual(err, ["error: boom\n"]);
});

test("runMain installs SIGINT and SIGTERM handlers before main starts and removes them on exit", async () => {
  const intBefore = process.listenerCount("SIGINT");
  const termBefore = process.listenerCount("SIGTERM");
  let intDuring = -1;
  let termDuring = -1;
  try {
    await runMain(() => {
      intDuring = process.listenerCount("SIGINT");
      termDuring = process.listenerCount("SIGTERM");
    });
  } finally {
    process.exitCode = 0;
  }
  assert.equal(intDuring, intBefore + 1, "SIGINT handler must be installed before main runs");
  assert.equal(termDuring, termBefore + 1, "SIGTERM handler must be installed before main runs");
  assert.equal(process.listenerCount("SIGINT"), intBefore, "SIGINT handler must be removed after exit");
  assert.equal(process.listenerCount("SIGTERM"), termBefore, "SIGTERM handler must be removed after exit");
});
