// Microbenchmarks of single operations of the JS `rt` kernel (`runtime/dist`).
// Each row runs `N` operations per round for `R` alternated rounds after a
// warm-up, checks its result on every round, prints ns per operation with the
// host line, and writes `target/bench-kernel.json`. No budgets or CI gates.
//
//   node tools/bench/kernel.mjs [rounds]
import { spawnSync } from "node:child_process";
import { closeSync, mkdirSync, openSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { cpus, tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import * as $rt from "../../runtime/dist/rt/index.js";
import { evidenced, extend, inCtx, currentCtx } from "../../runtime/dist/rt/fiber.js";
import { fail, raise } from "../../runtime/dist/rt/cause.js";
import * as $Queue from "../../runtime/dist/rt/effect/Queue.js";
import * as $Deferred from "../../runtime/dist/rt/effect/Deferred.js";
import * as $HashMap from "../../runtime/dist/rt/effect/HashMap.js";

const here = import.meta.dirname;
const outJson = join(here, "../../target/bench-kernel.json");

const loadavg = () => {
  try {
    return readFileSync("/proc/loadavg", "utf8").split(" ").slice(0, 3).join(" ");
  } catch {
    return "unknown";
  }
};

// Child worker mode for stdout_file and stdout_pipe rows.
if (process.argv[2] === "--child-stdout") {
  const count = Number(process.argv[3]);
  await $rt.runMain(
    $rt.withHost([$rt.hostConsole], () => {
      for (let i = 0; i < count; i++) {
        $rt.stdoutLine("line");
      }
      return undefined;
    }),
  );
}

function* moduleGenStep(x) {
  return (x + 1) | 0;
}

const askTag = $rt.service("Bench.Ask");
const askImpl = { ask: (x) => (x + 1) | 0 };
const askOp = $rt.operation(askTag, "ask", 1);

const buildEvidence = (extraNodes) => {
  let ctx = extend(currentCtx(), askTag, askImpl);
  for (let i = 0; i < extraNodes; i++) {
    ctx = evidenced(ctx, undefined);
  }
  return ctx;
};
const ctxDepth1 = buildEvidence(0);
const ctxDepth9 = buildEvidence(8);

const intDict = {
  eq: (a) => (b) => a === b,
  compare: (a) => (b) => (a < b ? $rt.LT : a > b ? $rt.GT : $rt.EQ),
  hash: (a) => $rt.hash(a),
  show: (a) => String(a),
  get $Eq() {
    return intDict;
  },
};
const strDict = {
  eq: (a) => (b) => a === b,
  compare: (a) => (b) => (a < b ? $rt.LT : a > b ? $rt.GT : $rt.EQ),
  hash: (a) => $rt.hash(a),
  show: (a) => JSON.stringify(a),
  get $Eq() {
    return strDict;
  },
};

const recEqDict = $rt.structural("Eq", [strDict, intDict, intDict]);
const recHashDict = $rt.structural("Hash", [strDict, intDict, intDict]);

const adtConstructors = [
  ["Bench.Shape.Dot", "Dot", 0],
  ["Bench.Shape.Box", "Box", 1],
  ["Bench.Shape.Tri", "Tri", 3],
];
const adtEqDict = $rt.derive("Eq", () => [intDict, intDict, intDict, strDict], adtConstructors, null);

const recordsA = Array.from({ length: 1024 }, (_, i) => ({
  label: i % 2 === 0 ? "even" : "odd",
  x: i | 0,
  y: (i * 3) | 0,
}));
const recordsB = Array.from({ length: 1024 }, (_, i) => ({
  label: i % 2 === 0 ? "even" : "odd",
  x: i | 0,
  y: (i * 3) | 0,
}));

const adtsA = Array.from({ length: 1024 }, (_, i) => ({
  _tag: "Bench.Shape.Tri",
  _0: i | 0,
  _1: (i + 1) | 0,
  _2: i % 2 === 0 ? "a" : "b",
}));
const adtsB = Array.from({ length: 1024 }, (_, i) => ({
  _tag: "Bench.Shape.Tri",
  _0: i | 0,
  _1: (i + 1) | 0,
  _2: i % 2 === 0 ? "a" : "b",
}));

let mapInt = $rt.hashMapWith($rt.eqHashCanonical(intDict));
let mapRec = $rt.hashMapWith($rt.eqHashCanonical(recHashDict));
for (let i = 0; i < 1000; i++) {
  mapInt = $rt.hashMapInsert(i, i * 2, mapInt);
  mapRec = $rt.hashMapInsert({ label: i % 2 === 0 ? "even" : "odd", x: i, y: i * 3 }, i * 2, mapRec);
}

const check = (row, got, expected) => {
  if (got !== expected) {
    throw new Error(`row "${row}": expected ${JSON.stringify(expected)}, got ${JSON.stringify(got)}`);
  }
};

const noopSupervisor = () => undefined;

const runQueueHandOff = (capacity, n) =>
  $rt.runPromise(() =>
    $rt.scopeRun(function* (owner) {
      const q = $Queue.bounded(capacity);
      const producer = $rt.fiberSpawn(owner, noopSupervisor, function* () {
        for (let i = 1; i <= n; i++) {
          yield $Queue.offer(i)(q);
        }
        return undefined;
      });
      let sum = 0;
      for (let i = 1; i <= n; i++) {
        const item = yield $Queue.flickTake(q);
        sum += item.value;
      }
      yield $rt.fiberJoin(producer);
      return sum;
    }),
  );

const runStdoutChild = (mode, lines) => {
  const selfPath = fileURLToPath(import.meta.url);
  if (mode === "pipe") {
    const started = performance.now();
    const res = spawnSync(process.execPath, [selfPath, "--child-stdout", String(lines)], {
      encoding: "utf8",
      maxBuffer: 1 << 26,
    });
    const elapsedNs = (performance.now() - started) * 1e6;
    if (res.status !== 0) {
      throw new Error(`stdout_pipe child failed: ${res.stderr}`);
    }
    check("stdout_pipe", res.stdout.length, lines * 5);
    return elapsedNs;
  }
  const tmpFile = join(tmpdir(), `flick-bench-stdout-${process.pid}.txt`);
  try {
    const fd = openSync(tmpFile, "w");
    const started = performance.now();
    let res;
    try {
      res = spawnSync(process.execPath, [selfPath, "--child-stdout", String(lines)], {
        stdio: ["ignore", fd, "pipe"],
      });
    } finally {
      closeSync(fd);
    }
    const elapsedNs = (performance.now() - started) * 1e6;
    if (res.status !== 0) {
      throw new Error(`stdout_file child failed: ${res.stderr?.toString()}`);
    }
    check("stdout_file", statSync(tmpFile).size, lines * 5);
    return elapsedNs;
  } finally {
    rmSync(tmpFile, { force: true });
  }
};

export const buildRows = () => [
  {
    name: "return_step",
    n: 200_000,
    run() {
      let sum = 0;
      for (let i = 0; i < 200_000; i++) {
        sum = (sum + $rt.runIn(moduleGenStep(1))) | 0;
      }
      check("return_step", sum, 400_000);
    },
  },
  {
    name: "gen_fresh_step",
    n: 200_000,
    run() {
      let sum = 0;
      for (let i = 0; i < 200_000; i++) {
        const g = (function* (x) {
          return (x + 1) | 0;
        })(1);
        sum = (sum + g.next().value) | 0;
      }
      check("gen_fresh_step", sum, 400_000);
    },
  },
  {
    name: "gen_module_step",
    n: 200_000,
    run() {
      let sum = 0;
      for (let i = 0; i < 200_000; i++) {
        sum = (sum + moduleGenStep(1).next().value) | 0;
      }
      check("gen_module_step", sum, 400_000);
    },
  },
  {
    name: "bind_eff",
    n: 200_000,
    run() {
      const task = $rt.succeed(2);
      const step = $rt.bindEff(task, (x) => $rt.succeed((x + 1) | 0));
      let sum = 0;
      for (let i = 0; i < 200_000; i++) {
        sum = (sum + $rt.runIn(step())) | 0;
      }
      check("bind_eff", sum, 600_000);
    },
  },
  {
    name: "flat_map_eff",
    n: 200_000,
    run() {
      const task = $rt.succeed(2);
      const step = $rt.flatMapEff((x) => $rt.succeed((x + 1) | 0), task);
      let sum = 0;
      for (let i = 0; i < 200_000; i++) {
        sum = (sum + $rt.runIn(step())) | 0;
      }
      check("flat_map_eff", sum, 600_000);
    },
  },
  {
    name: "map2_eff",
    n: 200_000,
    run() {
      const a = $rt.succeed(2);
      const b = $rt.succeed(3);
      const step = $rt.map2Eff((x, y) => (x + y) | 0, a, b);
      let sum = 0;
      for (let i = 0; i < 200_000; i++) {
        sum = (sum + $rt.runIn(step())) | 0;
      }
      check("map2_eff", sum, 1_000_000);
    },
  },
  {
    name: "try_ok",
    n: 200_000,
    run() {
      const handler = () => () => 0;
      let sum = 0;
      for (let i = 0; i < 200_000; i++) {
        sum = (sum + $rt.runIn($rt.tryWith(() => 3, handler))) | 0;
      }
      check("try_ok", sum, 600_000);
    },
  },
  {
    name: "try_catch",
    n: 100_000,
    run() {
      const handler = (err) => () => err;
      let sum = 0;
      for (let i = 0; i < 100_000; i++) {
        sum = (sum + $rt.runIn($rt.tryWith(() => raise(fail(5)), handler))) | 0;
      }
      check("try_catch", sum, 500_000);
    },
  },
  {
    name: "op_call_site_depth_1",
    n: 200_000,
    run() {
      const sum = inCtx(ctxDepth1, () => {
        let s = 0;
        for (let i = 0; i < 200_000; i++) {
          s = (s + $rt.operation(askTag, "ask", 1)(1)) | 0;
        }
        return s;
      });
      check("op_call_site_depth_1", sum, 400_000);
    },
  },
  {
    name: "op_call_site_depth_9",
    n: 200_000,
    run() {
      const sum = inCtx(ctxDepth9, () => {
        let s = 0;
        for (let i = 0; i < 200_000; i++) {
          s = (s + $rt.operation(askTag, "ask", 1)(1)) | 0;
        }
        return s;
      });
      check("op_call_site_depth_9", sum, 400_000);
    },
  },
  {
    name: "op_depth_1",
    n: 200_000,
    run() {
      const sum = inCtx(ctxDepth1, () => {
        let s = 0;
        for (let i = 0; i < 200_000; i++) {
          s = (s + askOp(1)) | 0;
        }
        return s;
      });
      check("op_depth_1", sum, 400_000);
    },
  },
  {
    name: "op_depth_9",
    n: 200_000,
    run() {
      const sum = inCtx(ctxDepth9, () => {
        let s = 0;
        for (let i = 0; i < 200_000; i++) {
          s = (s + askOp(1)) | 0;
        }
        return s;
      });
      check("op_depth_9", sum, 400_000);
    },
  },
  {
    name: "op_direct",
    n: 200_000,
    run() {
      let s = 0;
      for (let i = 0; i < 200_000; i++) {
        s = (s + askImpl.ask(1)) | 0;
      }
      check("op_direct", s, 400_000);
    },
  },
  {
    name: "empty_scope",
    n: 100_000,
    run() {
      let s = 0;
      for (let i = 0; i < 100_000; i++) {
        s = (s + $rt.runIn($rt.scopeRun(() => 1))) | 0;
      }
      check("empty_scope", s, 100_000);
    },
  },
  {
    name: "fork_join",
    n: 20_000,
    async runAsync() {
      const sum = await $rt.runPromise(() =>
        $rt.scopeRun(function* (owner) {
          let s = 0;
          for (let i = 0; i < 20_000; i++) {
            const f = $rt.fiberSpawn(owner, noopSupervisor, () => 2);
            s = (s + (yield $rt.fiberJoin(f))) | 0;
          }
          return s;
        }),
      );
      check("fork_join", sum, 40_000);
    },
  },
  {
    name: "queue_cap_1",
    n: 20_000,
    async runAsync() {
      const sum = await runQueueHandOff(1, 20_000);
      check("queue_cap_1", sum, (20_000 * 20_001) / 2);
    },
  },
  {
    name: "queue_cap_16",
    n: 20_000,
    async runAsync() {
      const sum = await runQueueHandOff(16, 20_000);
      check("queue_cap_16", sum, (20_000 * 20_001) / 2);
    },
  },
  {
    name: "deferred_wake",
    n: 20_000,
    async runAsync() {
      const sum = await $rt.runPromise(() =>
        $rt.scopeRun(function* (owner) {
          let s = 0;
          for (let i = 0; i < 20_000; i++) {
            const d = $Deferred.make();
            const waiter = $rt.fiberSpawn(owner, noopSupervisor, () => $Deferred.await(d));
            $rt.fiberSpawn(owner, noopSupervisor, () => $Deferred.succeed(3)(d));
            s = (s + (yield $rt.fiberJoin(waiter))) | 0;
          }
          return s;
        }),
      );
      check("deferred_wake", sum, 60_000);
    },
  },
  {
    name: "eq_record_structural",
    n: 200_000,
    run() {
      let c = 0;
      for (let i = 0; i < 200_000; i++) {
        const idx = i & 1023;
        if (recEqDict.eq(recordsA[idx])(recordsB[idx])) c++;
      }
      check("eq_record_structural", c, 200_000);
    },
  },
  {
    name: "eq_record_equals",
    n: 200_000,
    run() {
      let c = 0;
      for (let i = 0; i < 200_000; i++) {
        const idx = i & 1023;
        if ($rt.equals(recordsA[idx], recordsB[idx])) c++;
      }
      check("eq_record_equals", c, 200_000);
    },
  },
  {
    name: "eq_record_hand",
    n: 200_000,
    run() {
      let c = 0;
      for (let i = 0; i < 200_000; i++) {
        const idx = i & 1023;
        const a = recordsA[idx];
        const b = recordsB[idx];
        if (a.label === b.label && a.x === b.x && a.y === b.y) c++;
      }
      check("eq_record_hand", c, 200_000);
    },
  },
  {
    name: "eq_adt_derived",
    n: 200_000,
    run() {
      let c = 0;
      for (let i = 0; i < 200_000; i++) {
        const idx = i & 1023;
        if (adtEqDict.eq(adtsA[idx])(adtsB[idx])) c++;
      }
      check("eq_adt_derived", c, 200_000);
    },
  },
  {
    name: "eq_adt_hand",
    n: 200_000,
    run() {
      let c = 0;
      for (let i = 0; i < 200_000; i++) {
        const idx = i & 1023;
        const a = adtsA[idx];
        const b = adtsB[idx];
        if (a._tag === b._tag && a._0 === b._0 && a._1 === b._1 && a._2 === b._2) c++;
      }
      check("eq_adt_hand", c, 200_000);
    },
  },
  {
    name: "hashmap_get_record",
    n: 100_000,
    run() {
      let sum = 0;
      for (let i = 0; i < 100_000; i++) {
        const k = recordsB[i % 1000];
        const got = $HashMap.flickGetHash === undefined ? $rt.hashMapGet(k, mapRec) : $rt.hashMapGet(k, mapRec);
        sum = (sum + got.value) | 0;
      }
      check("hashmap_get_record", sum, 99_900_000);
    },
  },
  {
    name: "hashmap_get_int",
    n: 100_000,
    run() {
      let sum = 0;
      for (let i = 0; i < 100_000; i++) {
        const got = $rt.hashMapGet(i % 1000, mapInt);
        sum = (sum + got.value) | 0;
      }
      check("hashmap_get_int", sum, 99_900_000);
    },
  },
  {
    name: "stdout_file",
    n: 100_000,
    customNs: () => runStdoutChild("file", 100_000),
  },
  {
    name: "stdout_pipe",
    n: 100_000,
    customNs: () => runStdoutChild("pipe", 100_000),
  },
];

export const runKernelSuite = async (rounds = 7) => {
  const rows = buildRows();
  const loadBefore = loadavg();

  // Warm up every row once (also verifies every row's result before timing).
  for (const row of rows) {
    try {
      if (row.customNs) row.customNs();
      else if (row.runAsync) await row.runAsync();
      else row.run();
    } catch (err) {
      throw new Error(`row "${row.name}" failed: ${err.message}`);
    }
  }

  const samples = rows.map(() => []);
  for (let r = 0; r < rounds; r++) {
    for (let offset = 0; offset < rows.length; offset++) {
      const idx = (r + offset) % rows.length;
      const row = rows[idx];
      try {
        if (row.customNs) {
          samples[idx].push(row.customNs() / row.n);
        } else if (row.runAsync) {
          const started = performance.now();
          await row.runAsync();
          samples[idx].push(((performance.now() - started) * 1e6) / row.n);
        } else {
          const started = performance.now();
          row.run();
          samples[idx].push(((performance.now() - started) * 1e6) / row.n);
        }
      } catch (err) {
        throw new Error(`row "${row.name}" failed: ${err.message}`);
      }
    }
  }

  const loadAfter = loadavg();
  const results = rows.map((row, idx) => {
    const sorted = [...samples[idx]].sort((a, b) => a - b);
    return {
      name: row.name,
      nsPerOp: Math.round(sorted[0] * 100) / 100,
      medianNsPerOp: Math.round(sorted[sorted.length >> 1] * 100) / 100,
      n: row.n,
      rounds,
    };
  });

  return {
    host: {
      cpu: cpus()[0]?.model ?? "unknown CPU",
      node: process.version,
      loadBefore,
      loadAfter,
    },
    method: `best of ${rounds} alternated rounds after 1 warm-up`,
    rows: results,
  };
};

const main = async () => {
  const rounds = Number(process.argv[2] ?? "7");
  if (!Number.isInteger(rounds) || rounds < 1) {
    console.error(`invalid rounds: ${process.argv[2]}`);
    process.exit(2);
  }
  const report = await runKernelSuite(rounds);
  mkdirSync(join(here, "../../target"), { recursive: true });
  writeFileSync(outJson, `${JSON.stringify(report, null, 2)}\n`);

  console.log(`${report.host.cpu}, Node ${report.host.node}`);
  console.log(`load average ${report.host.loadBefore} before, ${report.host.loadAfter} after`);
  console.log(`${report.method}`);
  console.log("");
  console.log("| operation | ns / op | N | R |");
  console.log("| - | -: | -: | -: |");
  for (const r of report.rows) {
    console.log(`| ${r.name} | ${r.nsPerOp.toFixed(2)} | ${r.n} | ${r.rounds} |`);
  }
};

if (process.argv[1] === fileURLToPath(import.meta.url) && process.argv[2] !== "--child-stdout") {
  main().catch((err) => {
    console.error(`error: ${err.message}`);
    process.exit(1);
  });
}
