// stdout on Flick's own runtime is buffered on Node, as on the Go runtime: one
// `write` per 64 KiB, and the buffer is written out when the fibers wait,
// before stderr and other writes to the streams, before a child process
// starts, at the end of `runMain`, per line once a fiber runs beside `main`,
// and synchronously when the process exits or crashes.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { mainHooks, runMain } from "../src/rt/entry.ts";
import { Suspend, currentCtx, fork } from "../src/rt/fiber.ts";
import { flushStdout, writeStderr, writeStdout } from "../src/rt/host.ts";
import { processHooks, processSpawn } from "../src/rt/runner/host.ts";
import { root, sleep } from "./rt-support.ts";

const host = fileURLToPath(new URL("../src/rt/host.ts", import.meta.url));

/** Runs `body` as an ES module that imports `writeStdout`, `writeStderr`, with stderr on stdout's pipe. */
const run = (body: string): { out: string; status: number | null } => {
  const script = `import { writeStderr, writeStdout } from ${JSON.stringify(host)};\n${body}`;
  const child = spawnSync("sh", ["-c", `"$0" --input-type=module -e "$1" 2>&1`, process.execPath, script], {
    encoding: "utf8",
  });
  return { out: child.stdout, status: child.status };
};

/** A hook of `runMain` that prints after the scheduler went idle. */
const printFromHook = async (): Promise<void> => {
  writeStdout("from a hook");
};

test("stdout keeps what is printed until it is written out, in one write", (t) => {
  const written: Array<string> = [];
  t.mock.method(process.stdout, "write", (s: string) => written.push(s) > 0);
  writeStdout("a\n");
  writeStdout("b");
  writeStdout("c\n");
  assert.deepEqual(written, []);
  flushStdout();
  assert.deepEqual(written, ["a\nbc\n"]);
  flushStdout();
  assert.deepEqual(written, ["a\nbc\n"]);
});

test("stdout is written out once it holds 64 KiB", (t) => {
  const written: Array<string> = [];
  t.mock.method(process.stdout, "write", (s: string) => written.push(s) > 0);
  const line = `${"x".repeat(1023)}\n`;
  for (let i = 0; i < 63; i++) writeStdout(line);
  assert.deepEqual(written, []);
  writeStdout(line);
  assert.deepEqual(written, [line.repeat(64)]);
});

test("a stderr write comes after what stdout holds", (t) => {
  const written: Array<[string, string]> = [];
  t.mock.method(process.stdout, "write", (s: string) => written.push(["out", s]) > 0);
  t.mock.method(process.stderr, "write", (s: string) => written.push(["err", s]) > 0);
  writeStdout("before\n");
  writeStderr("error\n");
  writeStdout("after\n");
  flushStdout();
  assert.deepEqual(written, [
    ["out", "before\n"],
    ["err", "error\n"],
    ["out", "after\n"],
  ]);
});

test("runMain writes out what is printed after the scheduler went idle, before it sets the exit code", async (t) => {
  const written: Array<string> = [];
  t.mock.method(process.stdout, "write", (s: string) => written.push(s) > 0);
  mainHooks.push(printFromHook);
  try {
    await runMain(() => {
      writeStdout("one\n");
    });
    assert.equal(process.exitCode, 0);
  } finally {
    mainHooks.splice(mainHooks.indexOf(printFromHook), 1);
    process.exitCode = 0;
  }
  assert.deepEqual(written, ["one\n", "from a hook"]);
});

test("a fiber woken by a timer writes out what it printed before it waits again", async (t) => {
  const written: Array<string> = [];
  const write = process.stdout.write.bind(process.stdout);
  // the test runner reports on stdout, as bytes, while the timers run
  t.mock.method(process.stdout, "write", (s: string | Uint8Array) => (typeof s === "string" ? written.push(s) > 0 : write(s)));
  const seen: Array<Array<string>> = [];
  await root(function* () {
    yield sleep(1);
    writeStdout("woke\n");
    yield new Suspend((resolve) => {
      setTimeout(() => {
        seen.push([...written]);
        resolve(undefined);
      }, 1);
    });
  });
  assert.deepEqual(seen, [["woke\n"]]);
});

test("a child process starts after what stdout holds is written out", (t) => {
  const written: Array<string> = [];
  t.mock.method(process.stdout, "write", (s: string) => written.push(s) > 0);
  const seen: Array<Array<string>> = [];
  const spawn = processHooks.spawn;
  processHooks.spawn = () => seen.push([...written]);
  try {
    writeStdout("before the child\n");
    processSpawn(undefined);
  } finally {
    processHooks.spawn = spawn;
  }
  assert.deepEqual(seen, [["before the child\n"]]);
});

test("console.log, console.error and process.stdout.write come after what stdout holds", () => {
  const { out, status } = run(
    `writeStdout("one\\n"); console.log("log"); writeStdout("two\\n"); process.stdout.write("raw\\n"); writeStdout("three\\n"); console.error("error"); writeStdout("four\\n");`,
  );
  assert.equal(out, "one\nlog\ntwo\nraw\nthree\nerror\nfour\n");
  assert.equal(status, 0);
});

test("what is left at exit is written out, after stderr in order", () => {
  const { out, status } = run(`writeStdout("one\\n"); writeStderr("err\\n"); writeStdout("two");`);
  assert.equal(out, "one\nerr\ntwo");
  assert.equal(status, 0);
});

test("process.exit keeps what was printed", () => {
  const { out, status } = run(`writeStdout("partial"); process.exit(3);`);
  assert.equal(out, "partial");
  assert.equal(status, 3);
});

test("a crash writes out what was printed before Node reports the exception", () => {
  const { out, status } = run(`writeStdout("before\\n"); throw new Error("boom");`);
  assert.match(out, /^before\n[\s\S]*Error: boom/);
  assert.equal(status, 1);
});

// last: a fiber forked beside `main` switches stdout to a line at a time for the rest of the process
test("once a fiber runs beside main, each line is written out as it is printed", async (t) => {
  const written: Array<string> = [];
  t.mock.method(process.stdout, "write", (s: string) => written.push(s) > 0);
  const seen: Array<Array<string>> = [];
  try {
    await runMain(() => {
      writeStdout("alone\n");
      fork(() => undefined, currentCtx());
      writeStdout("beside ");
      seen.push([...written]);
      writeStdout("a fiber\n");
      seen.push([...written]);
    });
  } finally {
    process.exitCode = 0;
  }
  assert.deepEqual(seen, [[], ["alone\nbeside a fiber\n"]]);
});
