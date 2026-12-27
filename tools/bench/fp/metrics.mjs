// Statistics, compiler-work attribution, IR abstraction counters, and Markdown
// reporting for the FP & explicit-effects performance suite (#2548).

/** Computes median, p95, min, max, spread, and spread ratio over numeric samples. */
export function summarizeSamples(samples) {
  const valid = samples.filter((v) => typeof v === "number" && Number.isFinite(v)).sort((a, b) => a - b);
  if (valid.length === 0) {
    return { n: 0, minMs: null, medianMs: null, p95Ms: null, maxMs: null, spreadMs: null, spreadRatio: null };
  }
  const mid = Math.floor(valid.length / 2);
  const medianMs = valid.length % 2 === 1 ? valid[mid] : (valid[mid - 1] + valid[mid]) / 2;
  const p95Idx = Math.min(valid.length - 1, Math.max(0, Math.ceil(valid.length * 0.95) - 1));
  const minMs = valid[0];
  const maxMs = valid[valid.length - 1];
  const spreadMs = maxMs - minMs;
  const spreadRatio = medianMs > 0 ? spreadMs / medianMs : 0;
  return { n: valid.length, minMs, medianMs, p95Ms: valid[p95Idx], maxMs, spreadMs, spreadRatio };
}

/** Parses `flick build --timings --diagnostics json` JSONL stderr for compiler work metrics. */
export function parseTimingsJson(text) {
  let timings = null;
  for (const line of String(text || "").split("\n")) {
    const trimmed = line.trim();
    if (!trimmed.startsWith("{")) continue;
    try {
      const parsed = JSON.parse(trimmed);
      if (parsed.type === "timings") timings = parsed;
    } catch {
      // Ignore non-JSON log lines.
    }
  }
  if (!timings) return null;
  const stageMs = {};
  for (const s of timings.stages ?? []) {
    stageMs[s.label] = Number((s.micros / 1000).toFixed(2));
  }
  const counters = {};
  for (const c of timings.counters ?? []) {
    counters[c.label] = c.count;
  }
  const bytes = {};
  for (const m of timings.metrics ?? []) {
    bytes[m.label] = m.bytes;
  }
  return {
    stagesMs: stageMs,
    solverSteps: counters["solver.steps"] ?? 0,
    entailCalls: counters["solver.entail_calls"] ?? 0,
    instanceResolutions: counters["solver.instance_resolutions"] ?? 0,
    programBytes: bytes.program_bytes ?? 0,
    inputsBytes: bytes.inputs_bytes ?? 0,
    requestBytes: bytes.request_bytes ?? 0,
  };
}

/** Scans emitted LLVM IR (`.ll`) for static abstraction-cost indicators. */
export function analyzeLlvmIr(irText) {
  const count = (re) => (irText.match(re) ?? []).length;
  return {
    irBytes: Buffer.byteLength(irText, "utf8"),
    heapAllocCalls: count(/@flick_(?:rc_alloc|alloc|box_new)\b/g),
    arrayAllocCalls: count(/@flick_array_new\b/g),
    closureAllocCalls: count(/@flick_closure_new\b/g),
    indirectClosureCalls: count(/@flick_closure_call\w*\b/g),
    cpsFrameCalls: count(/@flick_cps_\w+\b/g),
  };
}

/** Identifies which source abstraction remained expensive for a measured workload row. */
export function diagnoseExpensiveAbstraction(workload, row) {
  const notes = [];
  const goLane = row.lanes.manualGo;
  const fgo = row.lanes.flickGo;
  const nat = row.lanes.llvmNative;
  const dw = row.lanes.directWasm;
  const ctrl = row.control;

  if (nat?.status === "unsupported") {
    notes.push(`native target gap (${nat.reason})`);
  }
  if (dw?.status === "passed" && dw.perceus && workload.inputSize > 0) {
    const allocsPerItem = dw.perceus.allocations / workload.inputSize;
    if (allocsPerItem >= 2) {
      notes.push(
        `high Wasm Perceus churn (${allocsPerItem.toFixed(1)} allocs/item, ${dw.perceus.inPlaceReuses} in-place reuses; focus: ${workload.abstractionFocus.join(", ")})`,
      );
    }
  }
  if (fgo?.status === "passed" && goLane?.status === "passed" && goLane.run.wallMedianMs > 0) {
    const wallRatio = fgo.run.wallMedianMs / goLane.run.wallMedianMs;
    const rssRatio = goLane.run.maxRssKb > 0 ? fgo.run.maxRssKb / goLane.run.maxRssKb : 1;
    if (wallRatio > 1.25 || rssRatio > 1.25) {
      notes.push(
        `Flick->Go overhead vs manual Go (${wallRatio.toFixed(2)}x wall, ${rssRatio.toFixed(2)}x RSS; focus: ${workload.abstractionFocus[0]})`,
      );
    }
  }
  if (ctrl?.flickGo?.status === "passed" && fgo?.status === "passed" && ctrl.flickGo.run.wallMedianMs > 0) {
    const absRatio = fgo.run.wallMedianMs / ctrl.flickGo.run.wallMedianMs;
    if (absRatio > 1.15) {
      notes.push(`abstraction cost vs low-level Flick control: ${absRatio.toFixed(2)}x wall`);
    }
  }
  if (nat?.status === "passed" && nat.irStats?.cpsFrameCalls > 0) {
    notes.push(`native selective-CPS handler frame transitions (${nat.irStats.cpsFrameCalls} CPS call sites)`);
  }
  if (notes.length === 0) {
    notes.push(`within parity envelope for ${workload.abstractionFocus.join(", ")}`);
  }
  return notes.join("; ");
}

function fmtRunLane(lane, inputSize) {
  if (!lane) return "—";
  if (lane.status === "unsupported") return `unsupported`;
  if (lane.status !== "passed") return lane.status;
  const med = lane.run.wallMedianMs;
  const p95 = lane.tails?.p95Ms ?? lane.run.wallMaxMs;
  const rss = lane.run.maxRssKb;
  const tput = med > 0 ? `${Math.round((inputSize / med) * 1000)}/s` : "—";
  return `${med.toFixed(2)} ms (p95 ${p95.toFixed(2)}) / ${rss} KiB / ${tput}`;
}

function fmtWasmLane(lane, inputSize) {
  if (!lane) return "—";
  if (lane.status === "unsupported") return "unsupported";
  if (lane.status !== "passed") return lane.status;
  const api = lane.perceus && inputSize > 0 ? `${(lane.perceus.allocations / inputSize).toFixed(1)} alloc/item` : "n/a";
  return `${lane.wallMedianMs.toFixed(2)} ms (${api})`;
}

/** Renders a concise Markdown report keeping high-level sources and #2527 links visible. */
export function formatMarkdownReport(report) {
  const lines = [
    "## FP & Explicit Effects Performance Suite (#2548)",
    "",
    `- Linked native/LLVM lane (#2527): \`${report.linkedSuites.llvmLane}\` (\`${report.linkedSuites.llvmWorkloads}\`)`,
    `- Anti-cheat & deliberate-omission mutations: ${report.antiCheat.mutations.length}/${report.antiCheat.mutations.length} caught; primary source audits: ${report.antiCheat.primaryAuditsPassed}/${report.rows.length} clean`,
    `- Negative semantic guards: ${report.negativeChecks.filter((n) => n.ok).length}/${report.negativeChecks.length} rejected with pinned diagnostic codes`,
    "",
    "| Workload | Primary FP Source | Manual Go | Flick->Go | VM Ref | VM Engine (on) | Flick->Native | Wasm (`wasm/node`) | Native Wasm32 |",
    "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
  ];
  for (const row of report.rows) {
    lines.push(
      `| \`${row.name}\` | \`${row.sourcePath}\` | ${fmtRunLane(row.lanes.manualGo, row.inputSize)} | ${fmtRunLane(row.lanes.flickGo, row.inputSize)} | ${fmtRunLane(row.lanes.vmReference, row.inputSize)} | ${fmtRunLane(row.lanes.vmEngineOn, row.inputSize)} | ${fmtRunLane(row.lanes.llvmNative, row.inputSize)} | ${fmtWasmLane(row.lanes.directWasm, row.inputSize)} | ${fmtWasmLane(row.lanes.llvmWasm32, row.inputSize)} |`,
    );
  }
  lines.push("", "### Abstraction Cost & Target Gap Diagnosis", "");
  for (const row of report.rows) {
    const noOptTag = row.noOpt ? ` | --no-opt (debug): ${row.noOpt.status}` : "";
    lines.push(`- **\`${row.name}\`** (${row.effectRow}${noOptTag}): ${row.expensiveAbstraction}`);
  }
  return lines.join("\n");
}
