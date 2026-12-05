import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { pathToFileURL } from "node:url";

import { Cell } from "../src/rt/builtins.ts";
import { FrameReader, PROTOCOL_VERSION, decodeCbor, encodeCbor, encodeFrame } from "../src/rt/repl_cbor.ts";
import { encodeValue } from "../src/rt/repl_value.ts";

const runtimeDistUrl = new URL("../dist/rt/", import.meta.url);

test("CBOR codec round-trips protocol values and split frames", () => {
  const sample = {
    op: "eval",
    phrase_id: 42,
    neg: -123456,
    flt: 3.5,
    flag: true,
    empty: null,
    bytes: new Uint8Array([1, 2, 255]),
    nested: [0, 23, 24, 256, 70_000, "héllo"],
  };
  const encoded = encodeCbor(sample);
  const decoded = decodeCbor(encoded);
  assert.deepEqual(decoded, sample);

  const f1 = encodeFrame({ op: "ping", seq: 1 });
  const f2 = encodeFrame({ op: "pong", seq: 2 });
  const combined = new Uint8Array(f1.length + f2.length);
  combined.set(f1, 0);
  combined.set(f2, f1.length);
  const reader = new FrameReader();
  const out: Array<unknown> = [];
  for (let i = 0; i < combined.length; i += 3) {
    out.push(...reader.push(combined.subarray(i, Math.min(i + 3, combined.length))));
  }
  assert.deepEqual(out, [{ op: "ping", seq: 1 }, { op: "pong", seq: 2 }]);
});

test("encodeValue follows numeric policy, shapes, cycles, and truncation", () => {
  assert.deepEqual(encodeValue(42n, { display: "Int64", shape: { kind: "int64" } }), {
    kind: "number",
    text: "42",
  });
  assert.deepEqual(encodeValue(42n, { display: "BigInt", shape: { kind: "bigint" } }), {
    kind: "number",
    text: "42n",
  });
  assert.deepEqual(encodeValue(-0), { kind: "number", text: "-0" });
  assert.deepEqual(
    encodeValue([1, "a"], {
      display: "(Int, String)",
      shape: { kind: "tuple", items: [{ kind: "dynamic" }, { kind: "dynamic" }] },
    }),
    {
      kind: "tuple",
      items: [{ kind: "number", text: "1" }, { kind: "string", value: "a" }],
    },
  );
  assert.deepEqual(encodeValue({ _tag: "Some", value: 7 }), {
    kind: "constructor",
    name: "Some",
    fields: [{ kind: "number", text: "7" }],
  });
  assert.deepEqual(encodeValue({ _tag: "Point#123456789abc", _0: 1, _1: 2 }), {
    kind: "constructor",
    name: "Point",
    fields: [{ kind: "number", text: "1" }, { kind: "number", text: "2" }],
  });
  const cell = new Cell(undefined);
  cell.value = cell;
  assert.deepEqual(encodeValue(cell), { kind: "ref", inner: { kind: "cycle" } });
  assert.deepEqual(encodeValue(() => 1, { display: "Int -> Int", is_function: true }), {
    kind: "function",
  });
  assert.deepEqual(encodeValue([1, 2, 3, 4], undefined, { max_depth: 8, max_list_items: 2, max_record_fields: 8 }), {
    kind: "list",
    items: [{ kind: "number", text: "1" }, { kind: "number", text: "2" }],
    truncated: 2,
  });
});

interface RunnerClient {
  send: (msg: unknown) => void;
  next: () => Promise<object>;
  close: () => Promise<void>;
}

const spawnRunner = (dir: string): RunnerClient => {
  const runnerScript = join(dir, "runner.mjs");
  const sessionEntry = new URL("repl_session.js", runtimeDistUrl).href;
  writeFileSync(
    runnerScript,
    `import { startReplSession } from ${JSON.stringify(sessionEntry)};\nstartReplSession();\n`,
  );
  const child = spawn(process.execPath, ["--enable-source-maps", runnerScript], {
    cwd: dir,
    stdio: ["pipe", "pipe", "pipe"],
  });
  const reader = new FrameReader();
  const inbox: Array<object> = [];
  const waiters: Array<(msg: object) => void> = [];
  child.stdout.on("data", (chunk: Buffer) => {
    for (const frame of reader.push(chunk)) {
      if (typeof frame === "object" && frame !== null) {
        const w = waiters.shift();
        if (w !== undefined) w(frame);
        else inbox.push(frame);
      }
    }
  });
  return {
    send: (msg: unknown) => {
      child.stdin.write(encodeFrame(msg));
    },
    next: () =>
      new Promise<object>((resolveMsg, rejectMsg) => {
        const ready = inbox.shift();
        if (ready !== undefined) {
          resolveMsg(ready);
          return;
        }
        const timer = setTimeout(() => rejectMsg(new Error("timed out waiting for runner frame")), 5000);
        waiters.push((msg) => {
          clearTimeout(timer);
          resolveMsg(msg);
        });
      }),
    close: async () => {
      child.stdin.write(encodeFrame({ op: "shutdown" }));
      await new Promise<void>((res) => child.once("exit", () => res()));
    },
  };
};

test("encodeValue prints a whole Float with its fraction, as the VM does", () => {
  const float = { kind: "float" } as const;
  assert.deepEqual(encodeValue(4, { display: "Float", shape: float }), { kind: "number", text: "4.0" });
  assert.deepEqual(encodeValue(-0, { display: "Float", shape: float }), { kind: "number", text: "-0.0" });
  assert.deepEqual(encodeValue(1.5, { display: "Float", shape: float }), { kind: "number", text: "1.5" });
  assert.deepEqual(encodeValue(Number.NaN, { display: "Float", shape: float }), { kind: "number", text: "NaN" });
  assert.deepEqual(encodeValue([1, 9], { display: "List Float", shape: { kind: "list", elem: float } }), {
    kind: "list",
    items: [
      { kind: "number", text: "1.0" },
      { kind: "number", text: "9.0" },
    ],
    truncated: 0,
  });
  assert.deepEqual(encodeValue(4, { display: "Int", shape: { kind: "dynamic" } }), { kind: "number", text: "4" });
});

test("repl_session handles hello, let! commit, interrupt with finalization, and <repl:N> stack traces", async () => {
  const dir = mkdtempSync(join(tmpdir(), "flick-rt-repl-"));
  try {
    writeFileSync(join(dir, "package.json"), JSON.stringify({ type: "module" }));
    const rtIndex = new URL("index.js", runtimeDistUrl).href;
    const rtDuration = new URL("duration.js", runtimeDistUrl).href;
    const rtOwner = new URL("owner.js", runtimeDistUrl).href;

    writeFileSync(
      join(dir, "P1.js"),
      `import { stdoutLine } from ${JSON.stringify(rtIndex)};
export let x;
export const __repl_let_bang_rhs = () => { stdoutLine("once"); return 41; };
export const __repl_let_bang_commit = (v) => { x = v; };
`,
    );
    writeFileSync(
      join(dir, "P2.js"),
      `import { x } from "./P1.js";
export const it = x + 1;
`,
    );
    writeFileSync(
      join(dir, "P3.js"),
      `import { stdoutLine } from ${JSON.stringify(rtIndex)};
import { fromMillis, sleep } from ${JSON.stringify(rtDuration)};
import { addFinalizer } from ${JSON.stringify(rtOwner)};
export const it = () => (function* () {
  addFinalizer(() => { stdoutLine("finalizer ran"); });
  yield sleep(fromMillis(30000));
  return 0;
})();
`,
    );
    const p4Map = JSON.stringify({
      version: 3,
      file: "P4.js",
      sources: ["<repl:7>"],
      names: [],
      mappings: "AAAA;AAAA",
    });
    writeFileSync(
      join(dir, "P4.js.map"),
      p4Map,
    );
    writeFileSync(
      join(dir, "P4.js"),
      `export const it = () => { throw new Error("boom"); };
//# sourceMappingURL=${pathToFileURL(join(dir, "P4.js.map")).pathname.split("/").pop()}
`,
    );

    const client = spawnRunner(dir);
    try {
      client.send({ op: "hello", protocol_version: PROTOCOL_VERSION, mode: "live" });
      assert.deepEqual(await client.next(), { op: "ready", protocol_version: PROTOCOL_VERSION });

      client.send({ op: "load", phrase_id: 1, module: "Repl.P1", path: "P1.js" });
      assert.deepEqual(await client.next(), { op: "loaded", phrase_id: 1 });
      client.send({
        op: "eval",
        phrase_id: 1,
        module: "Repl.P1",
        entry: "__repl_let_bang_rhs",
        is_task: true,
        action: "let_bang",
      });
      const r1 = await client.next();
      assert.deepEqual(Reflect.get(r1, "outcome"), { status: "declaration" });
      assert.equal(Reflect.get(r1, "stdout"), "once\n");

      client.send({ op: "load", phrase_id: 2, module: "Repl.P2", path: "P2.js" });
      assert.deepEqual(await client.next(), { op: "loaded", phrase_id: 2 });
      client.send({ op: "eval", phrase_id: 2, module: "Repl.P2", entry: "it", is_task: false });
      const r2 = await client.next();
      assert.deepEqual(Reflect.get(r2, "outcome"), {
        status: "value",
        value: { kind: "number", text: "42" },
      });
      assert.equal(Reflect.get(r2, "stdout"), "");

      client.send({ op: "load", phrase_id: 3, module: "Repl.P3", path: "P3.js" });
      assert.deepEqual(await client.next(), { op: "loaded", phrase_id: 3 });
      client.send({ op: "eval", phrase_id: 3, module: "Repl.P3", entry: "it", is_task: true });
      await new Promise((r) => setTimeout(r, 80));
      client.send({ op: "interrupt", phrase_id: 3 });
      const r3 = await client.next();
      assert.equal(Reflect.get(r3, "op"), "interrupted");
      assert.equal(Reflect.get(r3, "finalized"), true);
      assert.match(String(Reflect.get(r3, "stdout")), /finalizer ran/);

      client.send({ op: "load", phrase_id: 4, module: "Repl.P4", path: "P4.js" });
      assert.deepEqual(await client.next(), { op: "loaded", phrase_id: 4 });
      client.send({ op: "eval", phrase_id: 4, module: "Repl.P4", entry: "it", is_task: true });
      const r4 = await client.next();
      const outcome4: unknown = Reflect.get(r4, "outcome");
      assert.ok(typeof outcome4 === "object" && outcome4 !== null);
      assert.equal(Reflect.get(outcome4, "status"), "fault");
      assert.match(String(Reflect.get(outcome4, "message")), /<repl:7>/);
    } finally {
      await client.close();
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
