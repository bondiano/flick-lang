import assert from "node:assert/strict";
import { test } from "node:test";
import { parseLinuxCpu, parseLinuxRss, readCpuSeconds, readRss, sampleRss } from "./rss.mjs";

test("Linux distinguishes current RSS from the lifetime peak", () => {
  assert.deepEqual(parseLinuxRss("VmRSS: 2048 kB\nVmHWM: 4096 kB\n"), { current: 2, peak: 4 });
  assert.ok(Number.isNaN(parseLinuxRss("").current));
});

test("Linux stat parses utime and stime even when comm contains spaces and parentheses", () => {
  const stat = "123 (node (worker) 1) S 1 2 3 4 5 6 7 8 9 10 150 50 0 0 20 0 1 0 100";
  assert.equal(parseLinuxCpu(stat, 100), 2);
  assert.ok(Number.isNaN(parseLinuxCpu("", 100)));
});

test("the current process has a measured resident set and CPU time", () => {
  assert.ok(readRss(process.pid).current > 0);
  const sampler = sampleRss(process.pid);
  assert.ok(sampler.stop() > 0);
  assert.ok(readCpuSeconds(process.pid) >= 0);
  assert.throws(() => readRss("1;echo bad"), /process id/);
  assert.throws(() => readCpuSeconds("1;echo bad"), /process id/);
});
