// A running program under the control of the statechart panel.
//
//   FLICK_BIN=$PWD/target/e2e/flick node --test editors/vscode/scripts/attach-control.test.mjs
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import fs from "node:fs";
import { createRequire } from "node:module";
import net from "node:net";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import { setTimeout as sleep } from "node:timers/promises";

const { createAttachControl, endpointOf } = createRequire(import.meta.url)("../attach-control.js");

const temporary = (t) => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "flick-control-"));
  t.after(() => fs.rmSync(dir, { recursive: true, force: true }));
  return dir;
};

test("an address is read as the program prints it, and no other file is sent as a token", (t) => {
  const dir = temporary(t);
  const token = path.join(dir, "a.token");
  const other = path.join(dir, "id_ed25519");
  fs.writeFileSync(token, `${"0a".repeat(32)}\n`);
  fs.writeFileSync(other, "a private key");
  const tcp = { target: { host: "127.0.0.1", port: 9000 }, token: "0a".repeat(32) };
  assert.deepEqual(endpointOf(`[flick-attach] listening on tcp://127.0.0.1:9000 (token file: ${token})\n`, ""), tcp);
  assert.deepEqual(endpointOf("127.0.0.1:9000", token), tcp);
  assert.deepEqual(endpointOf("unix:///run/a.sock", ""), { target: { path: "/run/a.sock" } });
  assert.deepEqual(endpointOf("/run/a.sock", ""), { target: { path: "/run/a.sock" } });
  assert.throws(() => endpointOf(" ", ""), /flick run --attach/);
  assert.throws(() => endpointOf("127.0.0.1:9000", ""), /token file/);
  assert.throws(() => endpointOf("127.0.0.1:9000", other), /holds no token/);
});

/** A server of the protocol that answers a request with what `answers` has for its method. */
const scripted = async (t, answers) => {
  const connections = new Set();
  const server = net.createServer((socket) => {
    connections.add(socket);
    socket.on("close", () => connections.delete(socket)).on("error", () => undefined);
    let held = Buffer.alloc(0);
    socket.on("data", (chunk) => {
      held = Buffer.concat([held, chunk]);
      for (;;) {
        const head = held.indexOf("\r\n\r\n");
        if (head < 0) return;
        const end = head + 4 + Number(/Content-Length: (\d+)/i.exec(held.subarray(0, head).toString())[1]);
        if (held.length < end) return;
        const { id, method, params } = JSON.parse(held.subarray(head + 4, end).toString());
        held = held.subarray(end);
        const body = JSON.stringify({ jsonrpc: "2.0", id, ...answers[method]?.(params) ?? { result: {} } });
        socket.write(`Content-Length: ${Buffer.byteLength(body)}\r\n\r\n${body}`);
      }
    });
  });
  await new Promise((done) => server.listen(0, "127.0.0.1", done));
  t.after(() => { for (const one of connections) one.destroy(); server.close(); });
  return { connections, address: `127.0.0.1:${server.address().port}` };
};

test("a program that ends is told from one that took the control back", async (t) => {
  const token = path.join(temporary(t), "a.token");
  fs.writeFileSync(token, "0a".repeat(32));
  for (const [code, wanted] of [[-32012, { at: "ended" }], [-32011, /the control of the program ended/]]) {
    const { address } = await scripted(t, {
      "debug/claim": () => ({ result: { machines: [{ module: "Shop.Upload" }] } }),
      "debug/state": () => ({ error: { code, message: "the control of the program ended" } }),
    });
    const drive = createAttachControl().drive({ what: "start", module: "Shop.Upload", source: "module Main", address, key: token });
    await (wanted instanceof RegExp ? assert.rejects(drive, wanted) : drive.then((reply) => assert.deepEqual(reply, wanted)));
  }
});

/** A program of `states`, one for each question, that hears `commands`. */
const controlledBy = async (t, states, onLost) => {
  const token = path.join(temporary(t), "a.token");
  fs.writeFileSync(token, "0a".repeat(32));
  const commands = [];
  const { connections, address } = await scripted(t, {
    "debug/claim": () => ({ result: { machines: [{ module: "Main" }] } }),
    "debug/command": ({ command }) => { commands.push(command); return states.refuse?.(command) ?? { result: {} }; },
    "debug/state": () => states.shift() ?? { result: { state: "Running" } },
  });
  const control = createAttachControl(onLost);
  t.after(() => control.leave());
  const start = () => control.drive({ what: "start", module: "Main", source: "", address, key: token });
  return { commands, connections, control, start };
};

const paused = { result: { state: { Paused: { report: "stopped", step: null } } } };
const revoked = { error: { code: -32011, message: "the control of the program ended: its time is over" } };

test("the page learns that a program it holds runs on without it", async (t) => {
  const { promise, resolve } = Promise.withResolvers();
  const { control, start } = await controlledBy(t, [paused, paused, revoked], resolve);
  assert.equal((await start()).at, "stopped");
  assert.match(await promise, /its time is over/);
  await assert.rejects(control.drive({ what: "go" }), /not controlled any more/);
});

test("a pause is kept until the program is claimed, and one refused ends the wait", async (t) => {
  const early = await controlledBy(t, []);
  const first = early.start();
  await early.control.drive({ what: "pause" });
  for (let turn = 0; early.commands.length < 2 && turn < 100; turn++) await sleep(20);
  assert.deepEqual(early.commands.map((one) => Object.keys(one)[0] === "Break" ? "Break" : one), ["Break", "Pause"]);
  early.control.leave();
  await assert.rejects(first);

  const states = [];
  const late = await controlledBy(t, states);
  const second = late.start();
  for (let turn = 0; late.commands.length < 1 && turn < 100; turn++) await sleep(20);
  await sleep(50);
  states.refuse = () => revoked;
  await late.control.drive({ what: "pause" });
  await assert.rejects(second, /its time is over/);
});

test("a connection that is cut does not say that the program has ended", async (t) => {
  const { commands, connections, start } = await controlledBy(t, []);
  const drive = start();
  for (let turn = 0; commands.length < 1 && turn < 100; turn++) await sleep(20);
  await sleep(50);
  for (const one of connections) one.destroy();
  await assert.rejects(drive, /connection to the program is lost/);
});

test("a panel that is closed while it connects leaves no connection", async (t) => {
  const token = path.join(temporary(t), "a.token");
  fs.writeFileSync(token, "0a".repeat(32));
  const { connections, address } = await scripted(t, {});
  const control = createAttachControl();
  const drive = control.drive({ what: "start", module: "Main", source: "", address, key: token });
  control.leave();
  await assert.rejects(drive, /closed before it opened/);
  for (let turn = 0; connections.size > 0 && turn < 100; turn++) await sleep(20);
  assert.equal(connections.size, 0);
});

/** The program of the browser tests, which takes the same steps again and again. */
const service = () => {
  const once = fs.readFileSync(new URL("../../../docs/e2e/fixtures/uploader.fl", import.meta.url), "utf8");
  const source = once
    .replace("import Host\n", "import Duration\nimport Effect\nimport Host\n")
    .replace(/^main : [^]*/m, (main) => `${main.replace("main : Unit ->{Host.Console}", "round : Unit ->{Host.Console}").replace("let main ()", "let round ()")}
rest : Unit ->{Async} Unit
let rest () = match Duration.millis 5 with
  | Ok short -> Effect.sleep short
  | Err _ -> ()

main : Unit ->{Host.Console, Async} Unit
let rec main () =
  round ()
  rest ()
  main ()
`);
  assert.match(source, /round \(\)\n  rest \(\)/);
  return source;
};

/** What the program prints in one round when nothing stops it. */
const ROUND = ["sent Logged 2", "sent Close", "sent Open", "sent Close", "sent Commit 3", "refused: pending", "3 bytes"];

const started = async (t, source) => {
  const dir = temporary(t);
  fs.mkdirSync(path.join(dir, "src"));
  fs.writeFileSync(path.join(dir, "src/Main.fl"), source);
  const version = JSON.parse(fs.readFileSync(new URL("../../../runtime/package.json", import.meta.url), "utf8")).version;
  fs.writeFileSync(
    path.join(dir, "flick.toml"),
    `schema-version = 1\n\n[project]\nkind = "app"\nentry = "Main"\n\n[dependencies]\nstd = "${version}"\nmachine = "${version}"\n`,
  );
  const child = spawn(process.env.FLICK_BIN, ["--offline", "run", "--target", "vm", "--attach", "127.0.0.1:0"], {
    cwd: dir,
    env: { ...process.env, XDG_RUNTIME_DIR: dir, NO_COLOR: "1" },
    stdio: ["ignore", "pipe", "pipe"],
  });
  const out = { lines: "", told: "" };
  child.stdout.setEncoding("utf8").on("data", (text) => { out.lines += text; });
  child.stderr.setEncoding("utf8").on("data", (text) => { out.told += text; });
  const over = new Promise((done) => child.once("exit", done));
  t.after(() => { child.kill("SIGKILL"); });
  const seen = async (what, wanted) => {
    for (let turn = 0; !wanted(); turn++) {
      assert.ok(turn < 6000 && child.exitCode === null, `the program did not get to ${what}: ${out.told}`);
      await sleep(20);
    }
  };
  await seen("its first round", () => out.lines.includes("3 bytes\n") && out.told.includes("[flick-attach]"));
  return { child, out, over, seen, address: /\[flick-attach\] listening on .*/.exec(out.told)[0] };
};

const whole = (lines) => lines.split("\n").slice(0, -1);

test("the panel stops a service at each kind of step, and the service does each of them once", { skip: !process.env.FLICK_BIN }, async (t) => {
  const source = service();
  const { child, out, over, seen, address } = await started(t, source);
  const control = createAttachControl();
  t.after(() => control.leave());
  const asked = { module: "Main", source, address, key: "" };

  let at = await control.drive({ what: "start", ...asked });
  assert.deepEqual([at.at, at.same], ["stopped", true]);
  // a second controller is turned away, and the first goes on
  await assert.rejects(createAttachControl().drive({ what: "start", ...asked }), /already active/);

  /** The decided steps up to the last one of a round. */
  const text = Buffer.from(source, "utf8");
  const rest = async () => {
    const steps = [];
    for (let stops = 0; steps.at(-1)?.[1] !== "CommitConfirmed"; stops++) {
      assert.ok(stops < 20, "a round has eight steps");
      at = await control.drive({ what: "go" });
      const { kind, input, state, decision, rule } = at.step;
      if (!decision) continue;
      const written = text.subarray(rule.start, rule.end).toString("utf8").trim().split("\n")[0];
      steps.push([kind, input, state.path, decision.state?.path ?? decision.reason, String(decision.commands ?? ""), written]);
    }
    return steps;
  };
  await rest();
  const [writing, publishing] = ["Active.Writing", "Active.Publishing"];
  const append = "on Writing + Append { count } when count > 0 -> stay { bytes = data.bytes + count }";
  assert.deepEqual(await rest(), [
    ["event", "Append { count = 2 }", writing, writing, "", append],
    ["event", "Report", writing, writing, "", "on Report -> stay raise Log"],
    ["internal", "Log", writing, writing, "Logged 2", "on Log -> stay emit Logged data.bytes"],
    ["event", "Restart", writing, writing, "Close,Open", "on Writing + Restart -> reenter Writing { bytes = 0 }"],
    ["event", "Append { count = 3 }", writing, writing, "", append],
    ["event", "Publish", writing, publishing, "Close,Commit 3", "on Writing + Publish -> Publishing emit Commit data.bytes"],
    ["event", "Cancel", publishing, "Denied Pending", "", "on Publishing + Cancel -> reject Pending"],
    ["completion", "CommitConfirmed", publishing, "Published", "", "on Publishing + CommitConfirmed -> Published"],
  ]);

  // nothing is printed while it is stopped
  await sleep(100);
  const held = out.lines;
  await sleep(200);
  assert.equal(out.lines, held);

  // it runs on without the panel, and another one may take it
  control.leave();
  await seen("more rounds", () => out.lines.length > held.length + 500);
  const next = createAttachControl();
  t.after(() => next.leave());
  const edited = await next.drive({ what: "start", ...asked, source: `${source}\n// edited` });
  assert.deepEqual([edited.same, edited.in_file], [false, true]);
  await assert.rejects(createAttachControl().drive({ what: "start", ...asked, module: "Other" }), /already active/);
  next.leave();

  const before = out.lines.length;
  await seen("more rounds", () => out.lines.length > before + 500);
  const lines = whole(out.lines);
  for (const [i, line] of lines.entries()) assert.equal(line, ROUND[i % ROUND.length], `line ${i}`);
  child.kill("SIGINT");
  await over;
});
