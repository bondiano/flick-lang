// Metric registry, budget evaluation, and report formatting for tools/perf/index.mjs.

/** Each metric, its unit and which way is better. */
export const METRICS = {
  "check.corpus": { unit: "ms", better: "lower" },
  "fmt.corpus": { unit: "ms", better: "lower" },
  "build.mtl.miss": { unit: "ms", better: "lower" },
  "build.mtl.emit": { unit: "ms", better: "lower" },
  "build.mtl.hit": { unit: "ms", better: "lower" },
  "build.scaling.ratio": { unit: "x", better: "lower" },
  "lsp.hover.p95": { unit: "ms", better: "lower" },
  "lsp.hover_after_edit.p95": { unit: "ms", better: "lower" },
  "lsp.completion_after_dot.p95": { unit: "ms", better: "lower" },
  "lsp.hover_after_interface_edit.p95": { unit: "ms", better: "lower" },
  "load.json.go.rps": { unit: "req/s", better: "higher" },
  "load.json.go.binary": { unit: "bytes", better: "lower" },
  "load.json.vm.rps": { unit: "req/s", better: "higher" },
  "load.json.vm.rss.peak": { unit: "MiB", better: "lower" },
  "load.json.vm.cold_start": { unit: "ms", better: "lower" },
  "load.json.js.rps": { unit: "req/s", better: "higher" },
  "vm.runtime.binary": { unit: "bytes", better: "lower" },
  "vm.dispatch": { unit: "ms", better: "lower" },
  "vm.plugin.call": { unit: "µs", better: "lower" },
  "vm.bench.numeric": { unit: "ms", better: "lower" },
  "vm.bench.numeric.dispatches": { unit: "count", better: "lower" },
  "vm.bench.numeric.allocations": { unit: "count", better: "lower" },
  "vm.bench.numeric.peak_objects": { unit: "count", better: "lower" },
  "vm.bench.numeric.frames": { unit: "count", better: "lower" },
  "vm.bench.numeric.native_calls": { unit: "count", better: "higher" },
  "vm.bench.validation": { unit: "ms", better: "lower" },
  "vm.bench.validation.dispatches": { unit: "count", better: "lower" },
  "vm.bench.validation.allocations": { unit: "count", better: "lower" },
  "vm.bench.validation.peak_objects": { unit: "count", better: "lower" },
  "vm.bench.validation.frames": { unit: "count", better: "lower" },
  "vm.bench.validation.native_calls": { unit: "count", better: "higher" },
  "vm.bench.mtl": { unit: "ms", better: "lower" },
  "vm.bench.mtl.dispatches": { unit: "count", better: "lower" },
  "vm.bench.mtl.allocations": { unit: "count", better: "lower" },
  "vm.bench.mtl.peak_objects": { unit: "count", better: "lower" },
  "vm.bench.mtl.frames": { unit: "count", better: "lower" },
  "vm.bench.mtl.native_calls": { unit: "count", better: "higher" },
  "vm.bench.rows": { unit: "ms", better: "lower" },
  "vm.bench.rows.dispatches": { unit: "count", better: "lower" },
  "vm.bench.rows.allocations": { unit: "count", better: "lower" },
  "vm.bench.rows.peak_objects": { unit: "count", better: "lower" },
  "vm.bench.rows.frames": { unit: "count", better: "lower" },
  "vm.bench.rows.native_calls": { unit: "count", better: "higher" },
  "vm.bench.stream": { unit: "ms", better: "lower" },
  "vm.bench.stream.dispatches": { unit: "count", better: "lower" },
  "vm.bench.stream.allocations": { unit: "count", better: "lower" },
  "vm.bench.stream.peak_objects": { unit: "count", better: "lower" },
  "vm.bench.stream.frames": { unit: "count", better: "lower" },
  "vm.bench.stream.native_calls": { unit: "count", better: "higher" },
  "vm.bench.queue": { unit: "ms", better: "lower" },
  "vm.bench.queue.dispatches": { unit: "count", better: "lower" },
  "vm.bench.queue.allocations": { unit: "count", better: "lower" },
  "vm.bench.queue.peak_objects": { unit: "count", better: "lower" },
  "vm.bench.queue.frames": { unit: "count", better: "lower" },
  "vm.bench.queue.native_calls": { unit: "count", better: "higher" },
  "vm.bench.queue_ready": { unit: "ms", better: "lower" },
  "vm.bench.queue_ready.dispatches": { unit: "count", better: "lower" },
  "vm.bench.queue_ready.allocations": { unit: "count", better: "lower" },
  "vm.bench.queue_ready.peak_objects": { unit: "count", better: "lower" },
  "vm.bench.queue_ready.frames": { unit: "count", better: "lower" },
  "vm.bench.queue_ready.native_calls": { unit: "count", better: "higher" },
  "vm.bench.ensuring": { unit: "ms", better: "lower" },
  "vm.bench.ensuring.dispatches": { unit: "count", better: "lower" },
  "vm.bench.ensuring.allocations": { unit: "count", better: "lower" },
  "vm.bench.ensuring.peak_objects": { unit: "count", better: "lower" },
  "vm.bench.ensuring.frames": { unit: "count", better: "lower" },
  "vm.bench.ensuring.native_calls": { unit: "count", better: "higher" },
  "load.ssr.rps": { unit: "req/s", better: "higher" },
  "lsp.rss.peak": { unit: "MiB", better: "lower" },
  "lsp.soak.rss.growth": { unit: "MiB", better: "lower" },
  "load.json.go.rss.peak": { unit: "MiB", better: "lower" },
  "load.json.js.rss.peak": { unit: "MiB", better: "lower" },
  "load.ssr.rss.peak": { unit: "MiB", better: "lower" },
  "load.json.go.cold_start": { unit: "ms", better: "lower" },
  "load.json.js.cold_start": { unit: "ms", better: "lower" },
  "load.ssr.cold_start": { unit: "ms", better: "lower" },
  "console.go": { unit: "ms", better: "lower" },
  "console.rt": { unit: "ms", better: "lower" },
  "repl.first_eval": { unit: "ms", better: "lower" },
  "repl.first_eval.seeded": { unit: "ms", better: "lower" },
  "repl.first_eval.cold": { unit: "ms", better: "lower" },
  "bench.vm.ns_per_instr": { unit: "ns", better: "lower" },
  "bench.vm.interp.ratio": { unit: "x", better: "lower" },
  "bench.vm.native.ratio": { unit: "x", better: "lower" },
  "bench.go.ratio": { unit: "x", better: "lower" },
  "bench.js.ratio": { unit: "x", better: "lower" },
  "bench.vm.dispatches": { unit: "count", better: "lower" },
};

/**
 * Why a measurement fails its budget, or null: a lower-is-better value over
 * `budget * (1 + tolerance)`, a higher-is-better one under `budget * (1 - tolerance)`.
 */
export const failure = (metric, value, { budget, tolerance }) => {
  if (budget === null) return null;
  const { unit, better } = METRICS[metric];
  const limit = better === "lower" ? budget * (1 + tolerance) : budget * (1 - tolerance);
  const past = better === "lower" ? value > limit : value < limit;
  return past ? `${metric} is ${value} ${unit}, past its budget of ${budget} ${unit} with a tolerance of ${tolerance * 100}%` : null;
};

/** A note that a measurement beats its budget by a factor of more than `1 + 2 * tolerance`, or null. */
export const slack = (metric, value, { budget, tolerance }) => {
  if (budget === null) return null;
  const { unit, better } = METRICS[metric];
  const far = better === "lower" ? value * (1 + 2 * tolerance) < budget : value > budget * (1 + 2 * tolerance);
  return far ? `${metric} is ${value} ${unit}, well within its budget of ${budget} ${unit}: it can be ${better === "lower" ? "lowered" : "raised"}` : null;
};

/** The budget of `entry` on a runner whose CPU model is `cpu`, and that runner's model when it has its own. */
export const budgetOn = (entry, cpu = "") => {
  const [model, own] = Object.entries(entry.runners ?? {}).find(([model]) => cpu.startsWith(model)) ?? [];
  return own === undefined ? entry : { ...entry, budget: own.budget, runner: model };
};

/** Performance suites for parallel execution and fast (nightly) vs heavy (weekly) cadence. */
export const SUITES = {
  compiler: [
    "check.corpus",
    "fmt.corpus",
    "build.mtl.miss",
    "build.mtl.emit",
    "build.mtl.hit",
    "build.scaling.ratio",
    "lsp.hover.p95",
    "lsp.hover_after_edit.p95",
    "lsp.completion_after_dot.p95",
    "lsp.hover_after_interface_edit.p95",
    "lsp.rss.peak",
    "lsp.soak.rss.growth",
    "repl.first_eval",
    "repl.first_eval.seeded",
    "repl.first_eval.cold",
  ],
  vm: [
    "vm.runtime.binary",
    "vm.dispatch",
    "vm.plugin.call",
    "vm.bench.numeric",
    "vm.bench.numeric.dispatches",
    "vm.bench.numeric.allocations",
    "vm.bench.numeric.peak_objects",
    "vm.bench.numeric.frames",
    "vm.bench.numeric.native_calls",
    "vm.bench.validation",
    "vm.bench.validation.dispatches",
    "vm.bench.validation.allocations",
    "vm.bench.validation.peak_objects",
    "vm.bench.validation.frames",
    "vm.bench.validation.native_calls",
    "vm.bench.mtl",
    "vm.bench.mtl.dispatches",
    "vm.bench.mtl.allocations",
    "vm.bench.mtl.peak_objects",
    "vm.bench.mtl.frames",
    "vm.bench.mtl.native_calls",
    "vm.bench.rows",
    "vm.bench.rows.dispatches",
    "vm.bench.rows.allocations",
    "vm.bench.rows.peak_objects",
    "vm.bench.rows.frames",
    "vm.bench.rows.native_calls",
    "vm.bench.stream",
    "vm.bench.stream.dispatches",
    "vm.bench.stream.allocations",
    "vm.bench.stream.peak_objects",
    "vm.bench.stream.frames",
    "vm.bench.stream.native_calls",
    "vm.bench.queue",
    "vm.bench.queue.dispatches",
    "vm.bench.queue.allocations",
    "vm.bench.queue.peak_objects",
    "vm.bench.queue.frames",
    "vm.bench.queue.native_calls",
    "vm.bench.queue_ready",
    "vm.bench.queue_ready.dispatches",
    "vm.bench.queue_ready.allocations",
    "vm.bench.queue_ready.peak_objects",
    "vm.bench.queue_ready.frames",
    "vm.bench.queue_ready.native_calls",
    "vm.bench.ensuring",
    "vm.bench.ensuring.dispatches",
    "vm.bench.ensuring.allocations",
    "vm.bench.ensuring.peak_objects",
    "vm.bench.ensuring.frames",
    "vm.bench.ensuring.native_calls",
  ],
  load: [
    "load.json.go.rps",
    "load.json.go.binary",
    "load.json.go.rss.peak",
    "load.json.go.cold_start",
    "load.json.vm.rps",
    "load.json.vm.rss.peak",
    "load.json.vm.cold_start",
    "load.json.js.rps",
    "load.json.js.rss.peak",
    "load.json.js.cold_start",
    "load.ssr.rps",
    "load.ssr.rss.peak",
    "load.ssr.cold_start",
    "console.go",
    "console.rt",
  ],
  "flick-bench": [
    "bench.vm.ns_per_instr",
    "bench.vm.interp.ratio",
    "bench.vm.native.ratio",
    "bench.go.ratio",
    "bench.js.ratio",
    "bench.vm.dispatches",
  ],
};

/** Reports completed metrics even when a later stage failed. Missing metrics fail the run. */
export const report = (values, budgets, failures = [], cpu = "", metricsList = null) => {
  const selected = metricsList ?? Object.keys(METRICS);
  const rows = [];
  const errors = [...failures];
  const notes = [];
  const table = ["| metric | value | unit | budget |", "|---|---:|---|---:|"];
  for (const metric of selected) {
    const def = METRICS[metric];
    if (!def) {
      errors.push(`unknown metric ${metric}`);
      continue;
    }
    const { unit } = def;
    const value = values[metric];
    const budget = budgets[metric] && budgetOn(budgets[metric], cpu);
    if (budget === undefined) errors.push(`${metric} has no entry in tools/perf/budgets.json`);
    // a runner's entry without a budget would silently measure nothing against
    if (budget?.runner && budget.budget === undefined) errors.push(`${metric} on ${budget.runner} has no budget in tools/perf/budgets.json`);
    if (!Number.isFinite(value)) {
      errors.push(`${metric} was not measured`);
      table.push(`| ${metric} | — | ${unit} | ${budget?.budget ?? "—"} (not measured) |`);
      continue;
    }
    rows.push({ metric, value, unit });
    const failed = budget && failure(metric, value, budget);
    if (failed) errors.push(budget.runner ? `${failed} on ${budget.runner}` : failed);
    const note = budget && slack(metric, value, budget);
    if (note) notes.push(note);
    const on = budget?.runner ? ` on ${budget.runner}` : "";
    table.push(`| ${metric} | ${value} | ${unit} | ${budget?.budget ?? "—"}${on}${failed ? " (failed)" : ""} |`);
  }
  return { rows, errors, notes, table: table.join("\n") };
};
