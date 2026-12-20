import assert from "node:assert/strict";
import { test } from "node:test";

import {
  WEB_REPL_COMMANDS,
  filterWebReplCompletions,
  isWebReplCommand,
  scanReplCommandPrefix,
} from "../src/repl/commands.ts";
import type {
  JsWorkerEvent,
  SubmitResult,
  VmWorkerEvent,
  VmWorkerRequest,
} from "../src/repl/protocol.ts";
import { ReplSessionHost, type WorkerPort } from "../src/repl/session-host.ts";

test("isWebReplCommand recognizes every browser REPL command and rejects typos and CLI-only commands", () => {
  const expected = [
    ":t",
    ":type",
    ":k",
    ":kind",
    ":i",
    ":info",
    ":browse",
    ":b",
    ":ls",
    ":doc",
    ":search",
    ":ir",
    ":bc",
    ":bytecode",
    ":alloc",
    ":time",
    ":fix",
    ":fix!",
    ":handle",
    ":provide",
    ":image",
    ":rerun",
    ":watch",
    ":watches",
    ":unwatch",
    ":break",
    ":breaks",
    ":delete",
    ":continue",
    ":step",
    ":next",
    ":finish",
    ":stack",
    ":frame",
    ":locals",
    ":abort",
    ":backend",
    ":reset",
    ":clear",
    ":help",
    ":h",
    ":?",
  ];

  assert.deepEqual(
    WEB_REPL_COMMANDS.map((c) => c.name),
    expected,
  );
  for (const cmd of expected) {
    assert.equal(isWebReplCommand(cmd), true, `expected ${cmd} to be recognized`);
  }
  for (const invalid of [":dc", ":foo", ":load", ":save", ":quit", ":q", ":js", ":go", ":tui", ":profile"]) {
    assert.equal(isWebReplCommand(invalid), false, `expected ${invalid} not to be recognized`);
  }
});

test("scanReplCommandPrefix highlights recognized commands and flags, never typos like :dc", () => {
  const typo = scanReplCommandPrefix(':dc describe { name="test"; seen=2 }');
  assert.equal(typo.command, ":dc");
  assert.equal(typo.recognized, false);
  assert.deepEqual(
    typo.spans.filter((s) => s.className !== ""),
    [],
  );

  const bc = scanReplCommandPrefix(':bc --all --debug describe { name="test"; seen=2 }');
  assert.equal(bc.command, ":bc");
  assert.equal(bc.recognized, true);
  assert.deepEqual(
    bc.spans.filter((s) => s.className !== "").map((s) => [s.text, s.className]),
    [
      [":bc", "fr-token-cmd"],
      ["--all", "fr-token-flag"],
      ["--debug", "fr-token-flag"],
    ],
  );
  assert.equal(bc.rest, ' describe { name="test"; seen=2 }');

  const bytecode = scanReplCommandPrefix(":bytecode --release 1 + 2");
  assert.equal(bytecode.recognized, true);
  assert.deepEqual(
    bytecode.spans.filter((s) => s.className !== "").map((s) => [s.text, s.className]),
    [
      [":bytecode", "fr-token-cmd"],
      ["--release", "fr-token-flag"],
    ],
  );

  const alloc = scanReplCommandPrefix(":alloc --check-leaks [1, 2, 3]");
  assert.deepEqual(
    alloc.spans.filter((s) => s.className !== "").map((s) => [s.text, s.className]),
    [
      [":alloc", "fr-token-cmd"],
      ["--check-leaks", "fr-token-flag"],
    ],
  );

  const time = scanReplCommandPrefix(":time --runs 5 1 + 2");
  assert.deepEqual(
    time.spans.filter((s) => s.className !== "").map((s) => [s.text, s.className]),
    [
      [":time", "fr-token-cmd"],
      ["--runs", "fr-token-flag"],
      ["5", "fp-token-num"],
    ],
  );

  const ir = scanReplCommandPrefix(":ir --opt --all 1 + 2");
  assert.deepEqual(
    ir.spans.filter((s) => s.className !== "").map((s) => [s.text, s.className]),
    [
      [":ir", "fr-token-cmd"],
      ["--opt", "fr-token-flag"],
      ["--all", "fr-token-flag"],
    ],
  );

  const search = scanReplCommandPrefix(":search --all Int -> Int");
  assert.deepEqual(
    search.spans.filter((s) => s.className !== "").map((s) => [s.text, s.className]),
    [
      [":search", "fr-token-cmd"],
      ["--all", "fr-token-flag"],
    ],
  );

  const fixBang = scanReplCommandPrefix(":fix!");
  assert.equal(fixBang.recognized, true);
  assert.deepEqual(
    fixBang.spans.map((s) => [s.text, s.className]),
    [[":fix!", "fr-token-cmd"]],
  );

  const qHelp = scanReplCommandPrefix(":?");
  assert.equal(qHelp.recognized, true);
  assert.deepEqual(
    qHelp.spans.map((s) => [s.text, s.className]),
    [[":?", "fr-token-cmd"]],
  );

  const img = scanReplCommandPrefix(":image save snap");
  assert.deepEqual(
    img.spans.filter((s) => s.className !== "").map((s) => [s.text, s.className]),
    [
      [":image", "fr-token-cmd"],
      ["save", "fr-token-flag"],
    ],
  );

  const backend = scanReplCommandPrefix(":backend js");
  assert.deepEqual(
    backend.spans.filter((s) => s.className !== "").map((s) => [s.text, s.className]),
    [
      [":backend", "fr-token-cmd"],
      ["js", "fr-token-flag"],
    ],
  );
});

test("filterWebReplCompletions exposes only browser-supported commands, backends, and image subcommands", () => {
  const cmdItems = filterWebReplCompletions(":", 1, [
    { label: ":bc", kind: "command", detail: "old" },
    { label: ":load", kind: "command", detail: "cli only" },
    { label: ":quit", kind: "command", detail: "cli only" },
  ]);
  const labels = cmdItems.map((it) => it.label);
  for (const expected of [":bc", ":bytecode", ":b", ":ls", ":search", ":ir", ":alloc", ":time", ":fix!", ":clear", ":?"]) {
    assert.ok(labels.includes(expected), `expected completion ${expected}`);
  }
  assert.ok(!labels.includes(":load"));
  assert.ok(!labels.includes(":quit"));
  assert.ok(!labels.includes(":go"));

  const backendItems = filterWebReplCompletions(":backend ", 9, [
    { label: "vm", kind: "keyword", detail: "vm" },
    { label: "js", kind: "keyword", detail: "js" },
    { label: "go", kind: "keyword", detail: "go" },
  ]);
  assert.deepEqual(
    backendItems.map((it) => it.label),
    ["vm", "js"],
  );

  const imageItems = filterWebReplCompletions(":image s", 8, []);
  assert.deepEqual(
    imageItems.map((it) => it.label),
    ["save"],
  );
});

test("ReplSessionHost.submit dispatches :handle, :provide, and :backend with tabs and newlines", async () => {
  const seen: Array<{ readonly action: string; readonly expr?: string; readonly backend?: string }> = [];

  const makeVmWorker = (): WorkerPort<VmWorkerRequest, VmWorkerEvent> => {
    const port: WorkerPort<VmWorkerRequest, VmWorkerEvent> = {
      onmessage: null,
      onerror: null,
      terminate() {},
      postMessage(req: VmWorkerRequest) {
        const reply = (result: unknown) => {
          queueMicrotask(() =>
            port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<VmWorkerEvent>),
          );
        };
        if (req.action === "init") {
          reply({ ready: true, compilerVersion: "test", compilerHash: "h1", memoryIrHash: "m1" });
          return;
        }
        if (req.action === "submit_handle") {
          seen.push({ action: req.action, expr: req.expr });
          reply({
            outcome: { kind: "declaration", label: "handling Ask", stdout: "", stderr: "" },
            warnings: [],
          } satisfies SubmitResult);
          return;
        }
        if (req.action === "submit_provide") {
          seen.push({ action: req.action, expr: req.expr });
          reply({
            outcome: { kind: "declaration", label: "provided Cfg", stdout: "", stderr: "" },
            warnings: [],
          } satisfies SubmitResult);
          return;
        }
        if (req.action === "switch_backend") {
          seen.push({ action: req.action, backend: req.backend });
          reply(undefined);
          return;
        }
        reply(undefined);
      },
    };
    return port;
  };

  const host = new ReplSessionHost({
    createVmWorker: makeVmWorker,
    createJsWorker: () => ({
      onmessage: null,
      onerror: null,
      terminate() {},
      postMessage(req) {
        queueMicrotask(() =>
          this.onmessage?.({
            data: { id: req.id, ok: true, result: undefined },
          } as MessageEvent<JsWorkerEvent>),
        );
      },
    }),
  });

  await host.ready();
  const h = await host.submit(":handle\n| Ask.ask () -> 42");
  assert.equal(h.kind, "declaration");
  const p = await host.submit(":provide\tLayer.succeed Cfg { port = fun () -> 8080 }");
  assert.equal(p.kind, "declaration");
  const b = await host.submit(":backend\tjs");
  assert.equal(b.kind, "declaration");

  assert.deepEqual(seen, [
    { action: "submit_handle", expr: "| Ask.ask () -> 42" },
    { action: "submit_provide", expr: "Layer.succeed Cfg { port = fun () -> 8080 }" },
    { action: "switch_backend", backend: "js" },
  ]);
  host.dispose();
});
