import assert from "node:assert/strict";
import test from "node:test";

import {
  assertBatchInvariants,
  deriveSteadyStateDeltas,
  formatReportMarkdown,
  percentile,
  summarizeSamplesNs,
} from "./sprites.mjs";

const makeStats = ({
  allocations,
  dispatches,
  hostTransitions,
  bufferWrites,
  bufferWriteBytes,
  submits,
  draws,
  instances,
  polls,
  peakResources = 14,
  liveAtExit = 0,
  outstandingAtExit = 0,
  timestampSupported = false,
  timedPasses = 0,
  passTotalNs = null,
}) => ({
  tier: "engine",
  native: true,
  instructions_dispatched: dispatches,
  allocations,
  frees: allocations,
  dups: 0,
  drops: 0,
  reuses: 0,
  peak_live_objects: 256,
  peak_live_bytes: 512 * 1024,
  frames: 40,
  native_calls: 0,
  region_calls: 0,
  loop_bailouts: 0,
  region_bailouts: 0,
  guard_fallbacks: 0,
  gpu: {
    adapter_name: "llvmpipe (LLVM 19.1.7, 256 bits)",
    adapter_device_type: "Cpu",
    adapter_is_software: true,
    adapter_backend: "Vulkan",
    adapter_driver: "llvmpipe",
    adapter_driver_info: "Mesa 26.1.8",
    timestamp_queries_supported: timestampSupported,
    gpu_timed_passes: timedPasses,
    gpu_pass_time_ns_total: passTotalNs,
    gpu_pass_time_ns_min: passTotalNs == null ? null : Math.floor(passTotalNs / Math.max(1, timedPasses)),
    gpu_pass_time_ns_max: passTotalNs == null ? null : Math.ceil(passTotalNs / Math.max(1, timedPasses)),
    host_transitions: hostTransitions,
    buffer_writes: bufferWrites,
    buffer_write_bytes: bufferWriteBytes,
    texture_writes: 1,
    texture_write_bytes: 16384,
    buffer_copies: 0,
    buffer_copy_bytes: 0,
    texture_copies: 0,
    texture_copy_bytes: 0,
    readbacks: 0,
    readback_bytes: 0,
    render_submissions: submits,
    render_passes: submits,
    draw_calls: 0,
    draw_indexed_calls: draws,
    instances_drawn: instances,
    submission_polls: polls,
    peak_live_resources: peakResources,
    live_resources_at_exit: liveAtExit,
    peak_gpu_bytes: 1_500_000,
    peak_outstanding_submissions: 1,
    outstanding_submissions_at_exit: outstandingAtExit,
  },
});

test("percentile and summarizeSamplesNs compute exact min/p50/p95/p99/max/mean/stddev", () => {
  assert.equal(percentile([], 50), null);
  assert.equal(percentile([7], 95), 7);
  assert.equal(percentile([1, 2, 3, 4, 5], 50), 3);

  const summary = summarizeSamplesNs([
    1_000_000,
    2_000_000,
    3_000_000,
    4_000_000,
    5_000_000,
  ]);
  assert.equal(summary.count, 5);
  assert.equal(summary.minMs, 1);
  assert.equal(summary.p50Ms, 3);
  assert.equal(summary.p95Ms, 4.8);
  assert.equal(summary.p99Ms, 4.96);
  assert.equal(summary.maxMs, 5);
  assert.equal(summary.meanMs, 3);
  assert.equal(summary.stddevMs, 1.581);

  const empty = summarizeSamplesNs([]);
  assert.equal(empty.count, 0);
  assert.equal(empty.p50Ms, null);
});

test("deriveSteadyStateDeltas subtracts init counters and handles unsupported GPU timestamps", () => {
  const init = makeStats({
    allocations: 500,
    dispatches: 10_000,
    hostTransitions: 34,
    bufferWrites: 2,
    bufferWriteBytes: 76,
    submits: 0,
    draws: 0,
    instances: 0,
    polls: 0,
  });
  const full = makeStats({
    allocations: 1_500,
    dispatches: 110_000,
    hostTransitions: 64,
    bufferWrites: 12,
    bufferWriteBytes: 76 + 10 * 160_000,
    submits: 10,
    draws: 10,
    instances: 100_000,
    polls: 10,
    timestampSupported: false,
  });

  const ss = deriveSteadyStateDeltas(init, full, 10);
  assert.equal(ss.hostTransitionsPerFrame, 3);
  assert.equal(ss.nonPollHostTransitionsPerFrame, 2);
  assert.equal(ss.bufferWritesPerFrame, 1);
  assert.equal(ss.bufferWriteBytesPerFrame, 160_000);
  assert.equal(ss.renderSubmissionsPerFrame, 1);
  assert.equal(ss.drawIndexedCallsPerFrame, 1);
  assert.equal(ss.instancesDrawnPerFrame, 10_000);
  assert.equal(ss.vmAllocationsPerFrame, 100);
  assert.equal(ss.vmDispatchesPerFrame, 10_000);
  assert.equal(ss.gpuTiming.supported, false);
  assert.equal(ss.gpuTiming.status, "unsupported");
  assert.equal(ss.gpuTiming.meanPassMs, null);
});

test("deriveSteadyStateDeltas reports measured GPU timestamps when adapter supports them", () => {
  const init = makeStats({
    allocations: 100,
    dispatches: 1000,
    hostTransitions: 34,
    bufferWrites: 2,
    bufferWriteBytes: 76,
    submits: 0,
    draws: 0,
    instances: 0,
    polls: 0,
    timestampSupported: true,
  });
  const full = makeStats({
    allocations: 200,
    dispatches: 5000,
    hostTransitions: 49,
    bufferWrites: 7,
    bufferWriteBytes: 76 + 5 * 1024,
    submits: 5,
    draws: 5,
    instances: 320,
    polls: 5,
    timestampSupported: true,
    timedPasses: 5,
    passTotalNs: 12_500_000,
  });
  const ss = deriveSteadyStateDeltas(init, full, 5);
  assert.equal(ss.gpuTiming.supported, true);
  assert.equal(ss.gpuTiming.status, "measured");
  assert.equal(ss.gpuTiming.meanPassMs, 2.5);
});

test("assertBatchInvariants accepts matching 64 vs 10,000 cases and rejects per-sprite host calls or leaks", () => {
  const buildCase = (sprites, overrides = {}) => {
    const init = makeStats({
      allocations: 500,
      dispatches: 10_000,
      hostTransitions: 34,
      bufferWrites: 2,
      bufferWriteBytes: 76,
      submits: 0,
      draws: 0,
      instances: 0,
      polls: 0,
    });
    const full = makeStats({
      allocations: 1_000,
      dispatches: 50_000,
      hostTransitions: 34 + 30,
      bufferWrites: 2 + (overrides.extraWrites ?? 10),
      bufferWriteBytes: 76 + 10 * sprites * 16,
      submits: 10,
      draws: 10,
      instances: 10 * sprites,
      polls: 10,
      liveAtExit: overrides.liveAtExit ?? 0,
    });
    const ss = deriveSteadyStateDeltas(init, full, 10);
    return {
      sprites,
      instanceStrideBytes: 16,
      init: { deviceOpenMs: 5, sceneInitMs: 2 },
      readbackVerifyMs: 3,
      presentationMode: "offscreen",
      presentationWaitMs: null,
      timings: {
        cpuPack: summarizeSamplesNs([2_000_000, 2_500_000]),
        cpuEncodeSubmit: summarizeSamplesNs([300_000, 350_000]),
        cpuTotal: summarizeSamplesNs([2_300_000, 2_850_000]),
        gpuSync: summarizeSamplesNs([1_500_000, 1_800_000]),
        finalDrainMs: 0,
      },
      memory: {
        vmPeakLiveObjects: 256,
        vmPeakLiveBytes: 512 * 1024,
        gpuPeakLiveResources: 14,
        gpuPeakBytes: 1_500_000,
        processPeakRssMiB: 42.5,
      },
      verify: { verified: true, non_bg_samples: 784, total_samples: 1024, checksum: 12345 },
      steadyState: ss,
      stats: full,
    };
  };

  const small = buildCase(64);
  const large = buildCase(10_000);
  assert.doesNotThrow(() => assertBatchInvariants([small, large]));

  const leaky = buildCase(10_000, { liveAtExit: 1 });
  assert.throws(() => assertBatchInvariants([small, leaky]), /leaked GPU handles/);

  const perSprite = buildCase(10_000, { extraWrites: 20 });
  assert.throws(() => assertBatchInvariants([small, perSprite]), /expected 1 write_buffer/);

  const md = formatReportMarkdown({
    environment: {
      os: "Linux 6.12 (linux)",
      arch: "x64",
      cpuModel: "Test CPU",
      buildProfile: "release",
      tier: "engine",
      native: true,
    },
    adapter: {
      name: "llvmpipe",
      deviceType: "Cpu",
      isSoftware: true,
      backend: "Vulkan",
      driver: "llvmpipe",
      driverInfo: "Mesa 26.1.8",
      timestampQueriesSupported: false,
    },
    config: {
      width: 512,
      height: 512,
      warmupFrames: 5,
      measuredFrames: 30,
      syncPolicy: "per-frame-await-submission",
      presentationMode: "offscreen",
    },
    cases: [small, large],
  });
  assert.match(md, /software/);
  assert.match(md, /`offscreen` \(no swapchain present/);
  assert.match(md, /unsupported/);
  assert.match(md, /10000/);
});
