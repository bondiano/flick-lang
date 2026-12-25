#!/usr/bin/env node
/**
 * Save-to-ready latency of `flick build --watch`.
 *
 *   node tools/perf/watch-latency.mjs before=old/flick after=new/flick [--edits 30] [--modules 400]
 *
 * One watch per binary runs on its own copy of a project, with caches of its
 * own, and the saves alternate between them, so both meet the same machine.
 * A sample goes from the start of a save to the line that reports the build
 * and is split at the lines before it: `detect` until the watch says a file
 * changed, `settle` until the build starts, `build` until it ends. Then a
 * burst of saves, and the CPU time of a watch with nothing to do (Linux).
 * Every session ends by looking for the last save in the published image.
 * No threshold is applied: the numbers depend on the machine and its load.
 */
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { setTimeout as sleep } from "node:timers/promises";
import { fileURLToPath } from "node:url";

const REPO = resolve(dirname(fileURLToPath(import.meta.url)), "../..");
const IDLE_MS = 5_000;
const BURST = 20;

const args = process.argv.slice(2);
const option = (name, otherwise) => {
  const at = args.indexOf(`--${name}`);
  return at === -1 ? otherwise : Number(args.splice(at, 2)[1]);
};
const edits = option("edits", 30);
const modules = option("modules", 400);
const binaries = args.map((arg) => arg.split("="));
assert.ok(binaries.length > 0 && binaries.every((b) => b.length === 2), "usage: watch-latency.mjs name=path/to/flick …");

const manifest = `schema-version = 1

[project]
kind = "app"
entry = "Main"

[build]
target = "vm"

[dependencies]
std = { path = "${join(REPO, "packages/std")}" }
`;
const main = (mark) => `module Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line "${mark}"
`;

const percentile = (sorted, p) => sorted[Math.min(sorted.length - 1, Math.ceil(sorted.length * p) - 1)];
const spread = (values) => {
  const sorted = values.toSorted((a, b) => a - b);
  return `${percentile(sorted, 0.5).toFixed(0)}/${percentile(sorted, 0.95).toFixed(0)}`;
};

/** A `flick build --watch` on a project of `extra` modules besides `Main`. */
class Session {
  /** The lines of stderr with the time each came. */
  lines = [];
  #rest = "";

  constructor(name, flick, extra) {
    this.name = name;
    this.root = mkdtempSync(join(tmpdir(), "flick-watch-latency-"));
    this.source = join(this.root, "src/Main.fl");
    for (let n = 0; n < extra; n += 1) {
      const dir = join(this.root, "src", `Part${n % 20}`);
      mkdirSync(dir, { recursive: true });
      writeFileSync(join(dir, `M${n}.fl`), `module Part${n % 20}.M${n} exposing (value)\n\nvalue : Int\nlet value = ${n}\n`);
    }
    mkdirSync(dirname(this.source), { recursive: true });
    writeFileSync(join(this.root, "flick.toml"), manifest);
    writeFileSync(this.source, main("start"));
    this.child = spawn(resolve(flick), ["build", "--watch"], {
      cwd: this.root,
      stdio: ["ignore", "ignore", "pipe"],
      env: {
        ...process.env,
        FLICK_STD_PATH: join(REPO, "packages/std"),
        XDG_CACHE_HOME: join(this.root, ".cache"),
        FLICK_WASMTIME_CACHE_DIR: join(this.root, ".cache/wasmtime"),
      },
    });
    this.child.stderr.setEncoding("utf8").on("data", (text) => {
      const at = performance.now();
      const parts = (this.#rest + text).split("\n");
      this.#rest = parts.pop();
      this.lines.push(...parts.map((line) => ({ at, line })));
    });
  }

  count(text) {
    return this.lines.filter((l) => l.line.includes(text)).length;
  }

  /** The time of the first line with `text` from line `from` on. */
  async seen(text, from) {
    const end = performance.now() + 60_000;
    while (performance.now() < end) {
      const at = this.lines.findIndex((l, i) => i >= from && l.line.includes(text));
      if (at !== -1) return { at: this.lines[at].at, next: at + 1 };
      assert.equal(this.child.exitCode, null, `${this.name} ended`);
      await sleep(1);
    }
    throw new Error(`${this.name}: no "${text}" in ${JSON.stringify(this.lines.slice(from))}`);
  }

  save(mark, rename) {
    if (!rename) return writeFileSync(this.source, main(mark));
    writeFileSync(`${this.source}~`, main(mark));
    renameSync(`${this.source}~`, this.source);
  }

  async edit(mark, rename) {
    const from = this.lines.length;
    const start = performance.now();
    this.save(mark, rename);
    const changed = await this.seen("a file changed", from);
    const started = await this.seen("Resolving project", changed.next);
    const ready = await this.seen("Success!", started.next);
    return {
      detect: changed.at - start,
      settle: started.at - changed.at,
      build: ready.at - started.at,
      total: ready.at - start,
    };
  }

  /** CPU time in milliseconds the watch has used. */
  cpu() {
    const stat = readFileSync(`/proc/${this.child.pid}/stat`, "utf8");
    const fields = stat.slice(stat.lastIndexOf(")") + 2).split(" ");
    return ((Number(fields[11]) + Number(fields[12])) * 1000) / ticks;
  }

  published(mark) {
    return readFileSync(join(this.root, "dist/main.fvm")).includes(mark);
  }

  async close() {
    const ended = new Promise((done) => this.child.once("exit", done));
    this.child.kill("SIGINT");
    await ended;
    rmSync(this.root, { recursive: true, force: true });
  }
}

const linux = process.platform === "linux";
const ticks = linux ? Number(execFileSync("getconf", ["CLK_TCK"], { encoding: "utf8" })) : 1;
const table = [];
for (const [size, extra] of [["small", 1], ["large", modules]]) {
  const sessions = binaries.map(([name, flick]) => new Session(name, flick, extra));
  try {
    await Promise.all(sessions.map((s) => s.seen("Success!", 0)));
    const samples = new Map(sessions.map((s) => [s, []]));
    // the first save warms up what only a rebuild uses
    for (let n = 0; n <= edits; n += 1) {
      for (const session of n % 2 === 0 ? sessions : sessions.toReversed()) {
        // a pause of its own for each save, against the period of a poll
        await sleep(50 + Math.random() * 250);
        const sample = await session.edit(`edit-${n}`, n % 3 === 0);
        if (n > 0) samples.get(session).push(sample);
      }
    }
    const rows = [];
    for (const session of sessions) {
      const saved = session.count("a file changed");
      const before = session.count("Success!");
      for (let n = 0; n < BURST; n += 1) {
        session.save(`burst-${n}.`, false);
        await sleep(5);
      }
      await sleep(1_500);
      const last = `burst-${BURST - 1}.`;
      assert.ok(session.published(last), `${session.name}: the last save is not in the published image`);
      rows.push({ session, redundant: saved - edits - 1, burst: session.count("Success!") - before });
    }
    const used = linux ? sessions.map((s) => s.cpu()) : [];
    await sleep(linux ? IDLE_MS : 0);
    rows.forEach(({ session, redundant, burst }, i) => {
      const of = (stage) => spread(samples.get(session).map((s) => s[stage]));
      table.push({
        project: size,
        flick: session.name,
        "detect p50/p95 ms": of("detect"),
        settle: of("settle"),
        build: of("build"),
        "save to ready": of("total"),
        "redundant builds": redundant,
        [`builds of ${BURST} saves`]: burst,
        ...(linux && { "idle CPU %": (((session.cpu() - used[i]) / IDLE_MS) * 100).toFixed(2) }),
      });
    });
  } finally {
    await Promise.all(sessions.map((s) => s.close()));
  }
}
console.table(table);
