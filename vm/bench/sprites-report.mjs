// Pure timing summarization, init-delta derivation, batching invariants, and
// Markdown reporting helpers for `vm/bench/sprites.mjs`.

export const round = (value, decimals = 3) => {
  if (!Number.isFinite(value)) return null;
  const factor = 10 ** decimals;
  return Math.round(value * factor) / factor;
};

/** Computes percentile `p` in `[0, 100]` over an already-sorted non-empty numeric array. */
export const percentile = (sorted, p) => {
  if (sorted.length === 0) return null;
  if (sorted.length === 1) return sorted[0];
  const rank = (p / 100) * (sorted.length - 1);
  const lo = Math.floor(rank);
  const hi = Math.ceil(rank);
  if (lo === hi) return sorted[lo];
  const weight = rank - lo;
  return sorted[lo] + (sorted[hi] - sorted[lo]) * weight;
};

/** Summarizes nanosecond timing samples into millisecond min/p50/p95/p99/max/mean/stddev. */
export const summarizeSamplesNs = (samplesNs) => {
  if (!Array.isArray(samplesNs) || samplesNs.length === 0) {
    return {
      count: 0,
      minMs: null,
      p50Ms: null,
      p95Ms: null,
      p99Ms: null,
      maxMs: null,
      meanMs: null,
      stddevMs: null,
    };
  }
  const ms = samplesNs.map((ns) => Number(ns) / 1e6);
  const sorted = [...ms].sort((a, b) => a - b);
  const sum = ms.reduce((acc, v) => acc + v, 0);
  const mean = sum / ms.length;
  const variance =
    ms.length > 1
      ? ms.reduce((acc, v) => acc + (v - mean) ** 2, 0) / (ms.length - 1)
      : 0;
  return {
    count: ms.length,
    minMs: round(sorted[0]),
    p50Ms: round(percentile(sorted, 50)),
    p95Ms: round(percentile(sorted, 95)),
    p99Ms: round(percentile(sorted, 99)),
    maxMs: round(sorted[sorted.length - 1]),
    meanMs: round(mean),
    stddevMs: round(Math.sqrt(variance)),
  };
};

/** Derives exact steady-state per-frame GPU and VM counters by subtracting init-only stats. */
export const deriveSteadyStateDeltas = (initStats, fullStats, steadyFrames) => {
  if (!initStats?.gpu || !fullStats?.gpu) {
    throw new Error("missing `gpu` counters in --stats-json output");
  }
  if (!Number.isInteger(steadyFrames) || steadyFrames <= 0) {
    throw new Error(`steadyFrames must be a positive integer, got ${steadyFrames}`);
  }
  const ig = initStats.gpu;
  const fg = fullStats.gpu;
  const delta = (a, b) => a - b;
  const perFrame = (a, b) => round((a - b) / steadyFrames, 3);

  const gpuSupported = Boolean(fg.timestamp_queries_supported);
  const gpuTimedPasses = fg.gpu_timed_passes ?? 0;
  const gpuTiming =
    gpuSupported && gpuTimedPasses > 0 && typeof fg.gpu_pass_time_ns_total === "number"
      ? {
          supported: true,
          status: "measured",
          timedPasses: gpuTimedPasses,
          meanPassMs: round(fg.gpu_pass_time_ns_total / gpuTimedPasses / 1e6, 3),
          minPassMs: fg.gpu_pass_time_ns_min == null ? null : round(fg.gpu_pass_time_ns_min / 1e6, 3),
          maxPassMs: fg.gpu_pass_time_ns_max == null ? null : round(fg.gpu_pass_time_ns_max / 1e6, 3),
        }
      : {
          supported: gpuSupported,
          status: gpuSupported ? "unavailable" : "unsupported",
          timedPasses: gpuTimedPasses,
          meanPassMs: null,
          minPassMs: null,
          maxPassMs: null,
        };

  return {
    steadyFrames,
    hostTransitionsTotal: delta(fg.host_transitions, ig.host_transitions),
    hostTransitionsPerFrame: perFrame(fg.host_transitions, ig.host_transitions),
    nonPollHostTransitionsPerFrame: perFrame(
      fg.host_transitions - fg.submission_polls - (fg.ready_polls ?? 0),
      ig.host_transitions - ig.submission_polls - (ig.ready_polls ?? 0),
    ),
    bufferWritesTotal: delta(fg.buffer_writes, ig.buffer_writes),
    bufferWritesPerFrame: perFrame(fg.buffer_writes, ig.buffer_writes),
    bufferWriteBytesTotal: delta(fg.buffer_write_bytes, ig.buffer_write_bytes),
    bufferWriteBytesPerFrame: perFrame(fg.buffer_write_bytes, ig.buffer_write_bytes),
    textureWritesTotal: delta(fg.texture_writes, ig.texture_writes),
    textureWritesPerFrame: perFrame(fg.texture_writes, ig.texture_writes),
    renderSubmissionsTotal: delta(fg.render_submissions, ig.render_submissions),
    renderSubmissionsPerFrame: perFrame(fg.render_submissions, ig.render_submissions),
    renderPassesTotal: delta(fg.render_passes, ig.render_passes),
    renderPassesPerFrame: perFrame(fg.render_passes, ig.render_passes),
    drawCallsTotal: delta(fg.draw_calls, ig.draw_calls),
    drawCallsPerFrame: perFrame(fg.draw_calls, ig.draw_calls),
    drawIndexedCallsTotal: delta(fg.draw_indexed_calls, ig.draw_indexed_calls),
    drawIndexedCallsPerFrame: perFrame(fg.draw_indexed_calls, ig.draw_indexed_calls),
    instancesDrawnTotal: delta(fg.instances_drawn, ig.instances_drawn),
    instancesDrawnPerFrame: perFrame(fg.instances_drawn, ig.instances_drawn),
    submissionPollsTotal: delta(fg.submission_polls, ig.submission_polls),
    submissionPollsPerFrame: perFrame(fg.submission_polls, ig.submission_polls),
    vmAllocationsTotal: delta(fullStats.allocations, initStats.allocations),
    vmAllocationsPerFrame: perFrame(fullStats.allocations, initStats.allocations),
    vmDispatchesTotal: delta(fullStats.instructions_dispatched, initStats.instructions_dispatched),
    vmDispatchesPerFrame: perFrame(fullStats.instructions_dispatched, initStats.instructions_dispatched),
    peakLiveResources: fg.peak_live_resources,
    liveResourcesAtExit: fg.live_resources_at_exit,
    peakGpuBytes: fg.peak_gpu_bytes,
    peakOutstandingSubmissions: fg.peak_outstanding_submissions,
    outstandingSubmissionsAtExit: fg.outstanding_submissions_at_exit,
    gpuTiming,
  };
};

/** Verifies batching, leak-freedom, and pixel verification invariants across benchmark cases. */
export const assertBatchInvariants = (cases) => {
  if (!Array.isArray(cases) || cases.length === 0) {
    throw new Error("expected at least one sprite benchmark case");
  }
  const ref = cases[0];
  for (const c of cases) {
    if (!c.verify || c.verify.verified !== true) {
      throw new Error(`sprites=${c.sprites}: pixel verification did not pass`);
    }
    if (c.stats.allocations !== c.stats.frees) {
      throw new Error(
        `sprites=${c.sprites}: VM heap leak (allocations=${c.stats.allocations}, frees=${c.stats.frees})`,
      );
    }
    const ss = c.steadyState;
    if (ss.liveResourcesAtExit !== 0) {
      throw new Error(`sprites=${c.sprites}: leaked GPU handles at exit (${ss.liveResourcesAtExit})`);
    }
    if (ss.outstandingSubmissionsAtExit !== 0) {
      throw new Error(
        `sprites=${c.sprites}: outstanding GPU submissions at exit (${ss.outstandingSubmissionsAtExit})`,
      );
    }
    if (ss.drawCallsPerFrame !== 0 || ss.drawIndexedCallsPerFrame !== 1) {
      throw new Error(
        `sprites=${c.sprites}: expected 1 draw_indexed and 0 draw per frame, got draw_indexed=${ss.drawIndexedCallsPerFrame}, draw=${ss.drawCallsPerFrame}`,
      );
    }
    if (ss.renderSubmissionsPerFrame !== 1) {
      throw new Error(
        `sprites=${c.sprites}: expected 1 submit per frame, got ${ss.renderSubmissionsPerFrame}`,
      );
    }
    if (ss.bufferWritesPerFrame !== 1) {
      throw new Error(
        `sprites=${c.sprites}: expected 1 write_buffer upload per frame, got ${ss.bufferWritesPerFrame}`,
      );
    }
    if (ss.instancesDrawnPerFrame !== c.sprites) {
      throw new Error(
        `sprites=${c.sprites}: expected ${c.sprites} instances drawn per frame, got ${ss.instancesDrawnPerFrame}`,
      );
    }
    if (ss.bufferWriteBytesPerFrame !== c.sprites * c.instanceStrideBytes) {
      throw new Error(
        `sprites=${c.sprites}: expected ${c.sprites * c.instanceStrideBytes} upload bytes/frame, got ${ss.bufferWriteBytesPerFrame}`,
      );
    }
    if (ss.peakLiveResources !== ref.steadyState.peakLiveResources) {
      throw new Error(
        `sprites=${c.sprites}: peak live GPU resources drifted (${ss.peakLiveResources} vs ${ref.steadyState.peakLiveResources})`,
      );
    }
    if (
      ss.nonPollHostTransitionsPerFrame !== ref.steadyState.nonPollHostTransitionsPerFrame ||
      ss.bufferWritesPerFrame !== ref.steadyState.bufferWritesPerFrame ||
      ss.renderSubmissionsPerFrame !== ref.steadyState.renderSubmissionsPerFrame ||
      ss.drawIndexedCallsPerFrame !== ref.steadyState.drawIndexedCallsPerFrame
    ) {
      throw new Error(
        `sprites=${c.sprites}: steady-state upload/submit/draw count scaled with sprite count`,
      );
    }
  }
};

/** Formats the structured sprite benchmark report as readable Markdown. */
export const formatReportMarkdown = (report) => {
  const env = report.environment;
  const adapter = report.adapter;
  const lines = [
    "## VM 10,000-Sprite Offscreen Batch Benchmark",
    "",
    "### Environment & Configuration",
    "",
    "| Field | Value |",
    "| - | - |",
    `| OS / Arch | \`${env.os}\` (\`${env.arch}\`, ${env.cpuModel}) |`,
    `| Runtime build profile | \`${env.buildProfile}\` |`,
    `| Execution tier | \`${env.tier}\` (native: \`${env.native}\`) |`,
    `| Adapter | ${adapter.name} (${adapter.isSoftware ? "software" : "hardware"}, \`${adapter.deviceType}\`) |`,
    `| Backend / Driver | \`${adapter.backend}\` / ${adapter.driver || "unknown"} (${adapter.driverInfo || "n/a"}) |`,
    `| Resolution | \`${report.config.width}x${report.config.height}\` (\`Rgba8Unorm\`) |`,
    `| Warm-up / Measured frames | \`${report.config.warmupFrames}\` / \`${report.config.measuredFrames}\` |`,
    `| Synchronization policy | \`${report.config.syncPolicy}\` |`,
    `| Presentation wait | \`offscreen\` (no swapchain present; \`presentationWaitMs = null\`) |`,
    `| GPU timestamp queries | \`${adapter.timestampQueriesSupported ? "supported" : "unsupported"}\` |`,
    "",
    "### Steady-State Frame Timings (ms, separated by phase)",
    "",
    "| Sprites | Phase | min | p50 | p95 | p99 | max | mean | stddev |",
    "| ---: | - | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
  ];

  for (const c of report.cases) {
    const phases = [
      ["CPU pack (Flick)", c.timings.cpuPack],
      ["CPU upload+encode+submit", c.timings.cpuEncodeSubmit],
      ["CPU total (pack+submit)", c.timings.cpuTotal],
      ["GPU sync / await", c.timings.gpuSync],
    ];
    for (const [label, s] of phases) {
      lines.push(
        `| ${c.sprites} | ${label} | ${s.minMs} | ${s.p50Ms} | ${s.p95Ms} | ${s.p99Ms} | ${s.maxMs} | ${s.meanMs} | ${s.stddevMs} |`,
      );
    }
  }

  lines.push(
    "",
    "### One-Time Init, Readback, Presentation, GPU Timings & Memory High-Water Marks",
    "",
    "| Sprites | Device open (ms) | Scene init (ms) | Readback+verify (ms) | Presentation wait | GPU pass mean (ms) | Peak VM heap (objs / KiB) | Peak GPU res / KiB | Peak RSS (MiB) |",
    "| ---: | ---: | ---: | ---: | - | ---: | ---: | ---: | ---: |",
  );

  for (const c of report.cases) {
    const gpuPass =
      c.steadyState.gpuTiming.status === "measured"
        ? `${c.steadyState.gpuTiming.meanPassMs} (min ${c.steadyState.gpuTiming.minPassMs}, max ${c.steadyState.gpuTiming.maxPassMs})`
        : c.steadyState.gpuTiming.status;
    const peakVmKiB = round(c.memory.vmPeakLiveBytes / 1024, 1);
    const peakGpuKiB = round(c.memory.gpuPeakBytes / 1024, 1);
    const rss = c.memory.processPeakRssMiB == null ? "n/a" : String(c.memory.processPeakRssMiB);
    lines.push(
      `| ${c.sprites} | ${c.init.deviceOpenMs} | ${c.init.sceneInitMs} | ${c.readbackVerifyMs} | offscreen (none) | ${gpuPass} | ${c.memory.vmPeakLiveObjects} / ${peakVmKiB} | ${c.memory.gpuPeakLiveResources} / ${peakGpuKiB} | ${rss} |`,
    );
  }

  lines.push(
    "",
    "### Steady-State Per-Frame Counters (init subtracted)",
    "",
    "| Sprites | Non-poll GPU calls/f | Poll calls/f | Uploads/f | Upload bytes/f | Draws (`draw_indexed`)/f | Submits/f | Peak outstanding | VM allocs/f | VM dispatches/f | Pixel verify |",
    "| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | - |",
  );

  for (const c of report.cases) {
    const ss = c.steadyState;
    const v = c.verify;
    lines.push(
      `| ${c.sprites} | ${ss.nonPollHostTransitionsPerFrame} | ${ss.submissionPollsPerFrame} | ${ss.bufferWritesPerFrame} | ${ss.bufferWriteBytesPerFrame} | ${ss.drawIndexedCallsPerFrame} | ${ss.renderSubmissionsPerFrame} | ${ss.peakOutstandingSubmissions} | ${ss.vmAllocationsPerFrame} | ${ss.vmDispatchesPerFrame} | ok (${v.non_bg_samples}/${v.total_samples}, csum=${v.checksum}) |`,
    );
  }

  return lines.join("\n");
};
