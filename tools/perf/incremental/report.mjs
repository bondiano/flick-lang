// Summarize the raw matched samples. A failed, missing or unsupported observation cannot pass a target.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { gunzipSync } from "node:zlib";

export function readReport(file) {
  const bytes = readFileSync(file);
  const input = file.endsWith(".gz") ? gunzipSync(bytes) : bytes;
  return input.toString("utf8").trim().split("\n").map((line) => JSON.parse(line));
}

function median(values) {
  const sorted = [...values].sort((a, b) => a - b);
  const i = Math.floor(sorted.length / 2);
  return sorted.length % 2 ? sorted[i] : (sorted[i - 1] + sorted[i]) / 2;
}

function observedBehavior(observation) {
  assert.ok(observation && Array.isArray(observation.diagnostics), "missing correctness observation");
  const errors = observation.diagnostics.filter((d) => d.severity === "error" || d.severity === 1).map((d) => d.code).sort();
  if (Object.hasOwn(observation, "stdout")) return { stdout: observation.stdout, errors };
  assert.ok(Object.hasOwn(observation, "hover"), "missing editor hover");
  const type = /\banswer\s*:\s*(\w+)/.exec(observation.hover?.contents?.value ?? "")?.[1] ?? null;
  return { type, errors };
}

function signature(step) {
  const behavior = step.processes
    ? step.processes.map((p) => [p.project, observedBehavior(p.observation)])
    : observedBehavior(step.observation);
  return [step.label, step.target ?? null, behavior];
}

export function pairedResults(records) {
  const [env, ...body] = records;
  assert.ok(env?.type === "environment" && env.schema === 1 && Number.isSafeInteger(env.rounds) && env.rounds > 0, "missing run environment");
  const end = body.pop();
  assert.ok(end?.type === "end", "incomplete sample file");
  assert.equal(end.failures, body.filter((s) => s.failure).length, "failure count does not match samples");
  assert.equal(end.unavailable ?? 0, body.filter((s) => s.unavailable).length, "unavailable count does not match samples");
  const samples = new Map();
  for (const sample of body) {
    assert.ok(sample.type === "sample" && ["baseline", "candidate"].includes(sample.variant));
    assert.ok(env.scenarios.includes(sample.name) && sample.round >= 1 && sample.round <= env.rounds && Number.isInteger(sample.round));
    const key = [sample.name, sample.round, sample.variant].join("/");
    assert.ok(!samples.has(key), "duplicate sample " + key);
    samples.set(key, sample);
  }
  const rows = [], errors = [];
  for (const name of env.scenarios) {
    const groups = new Map();
    let expectedSignature;
    for (let round = 1; round <= env.rounds; round++) {
      const pair = ["baseline", "candidate"].map((variant) => {
        const sample = samples.get([name, round, variant].join("/"));
        assert.ok(sample, `missing ${variant} ${name} round ${round}`);
        return sample;
      });
      if (pair.some((s) => s.failure || s.unavailable)) {
        for (const s of pair.filter((s) => s.failure || s.unavailable)) errors.push({ name, round, variant: s.variant, reason: s.failure || s.unavailable });
        continue;
      }
      const labels = pair[0].steps.map((s) => s.label);
      assert.ok(labels.length && new Set(labels).size === labels.length, "missing or repeated steps: " + name);
      assert.deepEqual(pair[1].steps.map((s) => s.label), labels, "compiler steps differ: " + name);
      const witness = pair[0].steps.map(signature);
      assert.deepEqual(pair[1].steps.map(signature), witness, "targets or observable behavior differ between compilers: " + name);
      expectedSignature ??= witness;
      assert.deepEqual(witness, expectedSignature, "workload differs between rounds: " + name);
      for (const [i, label] of labels.entries()) {
        const steps = pair.map((s) => s.steps[i]);
        assert.ok(steps.every((s) => s.cleanMatch === true && Number.isFinite(s.wallMs) && s.wallMs > 0), "invalid observation: " + name);
        const group = groups.get(label) ?? { name, label, base: [], next: [], ratios: [] };
        group.base.push(steps[0].wallMs);
        group.next.push(steps[1].wallMs);
        group.ratios.push(steps[0].wallMs / steps[1].wallMs);
        groups.set(label, group);
      }
    }
    for (const g of groups.values()) {
      const row = {
        name, label: g.label, pairs: g.base.length,
        baselineMs: median(g.base), candidateMs: median(g.next),
        coldRatio: median(g.ratios.map((r) => 1 / r)),
        speedup: median(g.ratios), minSpeedup: Math.min(...g.ratios), maxSpeedup: Math.max(...g.ratios),
      };
      rows.push(row);
    }
  }
  return { env, rows, errors };
}

const heavy = ["wide", "deep", "generic"];
export function markdown({ env, rows, errors }) {
  const lines = [
    "| Workload | Step | Pairs | Baseline ms | Candidate ms | Paired speedup (min…max) | Target |",
    "| --- | --- | ---: | ---: | ---: | ---: | --- |",
  ];
  for (const row of rows) {
    const { name, label, speedup } = row;
    let target = "";
    if (row.pairs === env.rounds && heavy.includes(name)) {
      if (label === "cold") target = row.coldRatio <= 1.05 ? "≤5% met" : "≤5% missed";
      if (label === "warm" || label === "edit") target = speedup >= 2 ? "≥2× met" : "≥2× missed";
    }
    const ratio = `${speedup.toFixed(2)}× (${row.minSpeedup.toFixed(2)}…${row.maxSpeedup.toFixed(2)})`;
    lines.push(`| ${name} | ${label} | ${row.pairs} | ${row.baselineMs.toFixed(1)} | ${row.candidateMs.toFixed(1)} | ${ratio} | ${target} |`);
  }
  for (const e of errors) lines.push(`\n${e.variant} ${e.name} round ${e.round}: ${e.reason}`);
  return lines.join("\n");
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const result = pairedResults(readReport(process.argv[2]));
  console.log(markdown(result));
  if (result.errors.length) process.exitCode = 1;
}
