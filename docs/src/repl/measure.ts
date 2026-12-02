// Formatting helpers for browser REPL `:alloc` and `:time` commands,
// matching `flick/src/repl/measure.rs`.

import type { AllocStats, DocLink, ReplBackend } from "./protocol.ts";

export const formatSeconds = (secs: number): string => {
  if (secs < 1e-6) return `${Math.round(secs * 1e9)} ns`;
  if (secs < 1e-3) return `${(secs * 1e6).toFixed(1)} µs`;
  if (secs < 1.0) return `${(secs * 1e3).toFixed(2)} ms`;
  return `${secs.toFixed(3)} s`;
};

const quantile = (sorted: ReadonlyArray<number>, p: number): number => {
  if (sorted.length === 1) return sorted[0] ?? 0;
  const pos = p * (sorted.length - 1);
  const lo = Math.floor(pos);
  const hi = Math.ceil(pos);
  const frac = pos - lo;
  const loVal = sorted[lo] ?? 0;
  const hiVal = sorted[hi] ?? loVal;
  return loVal + frac * (hiVal - loVal);
};

export const medianAndIqr = (samples: ReadonlyArray<number>): readonly [number, number] => {
  if (samples.length === 0) return [0, 0];
  const sorted = [...samples].sort((a, b) => a - b);
  const med = quantile(sorted, 0.5);
  const q1 = quantile(sorted, 0.25);
  const q3 = quantile(sorted, 0.75);
  return [med, Math.max(0, q3 - q1)];
};

export const formatTimeSummary = (
  backend: ReplBackend,
  wallSecs: ReadonlyArray<number>,
): string => {
  if (wallSecs.length <= 1) {
    const wall = wallSecs[0] ?? 0;
    return `wall: ${formatSeconds(wall)} (backend: ${backend})`;
  }
  const [med, iqr] = medianAndIqr(wallSecs);
  return `runs: ${wallSecs.length} | median: ${formatSeconds(med)} | IQR: ${formatSeconds(iqr)} (backend: ${backend})`;
};

export const formatAllocSummary = (stats: AllocStats, checkLeaks: boolean): string => {
  const base =
    `allocations: ${stats.allocations} | frees: ${stats.frees} | reuse (FBIP): ${stats.reuses}` +
    ` | RC inc: ${stats.dups} | RC dec: ${stats.drops} | peak live: ${stats.peak_live_objects}`;
  if (!checkLeaks) return base;
  const verdict = stats.leaked_objects === 0 ? "ok" : "LEAK";
  return `${base} | leaks: ${stats.leaked_objects} (${verdict})`;
};

export const formatMeasuredOutput = (
  valueFormatted: string,
  summary: string,
): string => (valueFormatted.length > 0 ? `${valueFormatted}\n${summary}` : summary);

export const shiftTypeLinksForValue = (
  valueFormatted: string,
  displayType: string | null,
  typeLinks: ReadonlyArray<DocLink>,
): ReadonlyArray<DocLink> => {
  if (displayType === null || typeLinks.length === 0) return [];
  const suffix = ` : ${displayType}`;
  if (!valueFormatted.endsWith(suffix)) return [];
  const offset = valueFormatted.length - displayType.length;
  return typeLinks.map((link) => ({
    ...link,
    from: link.from + offset,
    to: link.to + offset,
  }));
};
