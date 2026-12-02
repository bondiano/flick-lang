// stdout on Flick's own runtime is buffered on Node, as on the Go runtime: one
// `write` per 64 KiB, and the buffer is written out when the scheduler goes
// idle, before stderr, at the end of `runMain`, per line once a fiber runs
// beside `main`, and synchronously when the process exits or crashes.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { mainHooks, runMain } from "../src/rt/entry.ts";
import { currentCtx, fork } from "../src/rt/fiber.ts";
import { flushStdout, writeStderr, writeStdout } from "../src/rt/host.ts";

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
