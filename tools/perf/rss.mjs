// Child-process RSS in MiB. Linux supplies a lifetime high-water mark;
// macOS supplies current RSS, so callers sample it over the measured work.
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";

export const parseLinuxRss = (text) => ({
  current: Number(/^VmRSS:\s+(\d+)/m.exec(text)?.[1]) / 1024,
  peak: Number(/^VmHWM:\s+(\d+)/m.exec(text)?.[1]) / 1024,
});

/** Parses Linux `/proc/<pid>/stat` into total user + system CPU seconds. */
export const parseLinuxCpu = (text, ticksPerSecond = 100) => {
  const close = text.lastIndexOf(")");
  if (close === -1) return NaN;
  const fields = text.slice(close + 2).trim().split(/\s+/);
  // fields[0] is state (field 3); fields[11] is utime (field 14), fields[12] is stime (field 15)
  const utime = Number(fields[11]);
  const stime = Number(fields[12]);
  if (!Number.isFinite(utime) || !Number.isFinite(stime) || ticksPerSecond <= 0) return NaN;
  return (utime + stime) / ticksPerSecond;
};

let linuxTicks;
const clkTck = () => {
  if (linuxTicks !== undefined) return linuxTicks;
  try {
    const raw = Number(execFileSync("getconf", ["CLK_TCK"], { encoding: "utf8" }).trim());
    linuxTicks = Number.isFinite(raw) && raw > 0 ? raw : 100;
  } catch {
    linuxTicks = 100;
  }
  return linuxTicks;
};

const parsePsTime = (text) => {
  const match = /^(?:(\d+)-)?(?:(\d+):)?(\d+):([\d.]+)$/.exec(text.trim());
  if (!match) return NaN;
  const days = Number(match[1] ?? 0);
  const hours = Number(match[2] ?? 0);
  const mins = Number(match[3] ?? 0);
  const secs = Number(match[4] ?? 0);
  return ((days * 24 + hours) * 60 + mins) * 60 + secs;
};

/** Total user + system CPU seconds used so far by `pid`. */
export const readCpuSeconds = (pid) => {
  if (!Number.isSafeInteger(Number(pid)) || Number(pid) <= 0) throw new Error("CPU time needs a positive process id");
  if (process.platform === "linux") return parseLinuxCpu(readFileSync(`/proc/${pid}/stat`, "utf8"), clkTck());
  if (process.platform === "darwin") {
    return parsePsTime(execFileSync("ps", ["-o", "time=", "-p", String(pid)], { encoding: "utf8" }));
  }
  return NaN;
};

export const readRss = (pid) => {
  if (!Number.isSafeInteger(Number(pid)) || Number(pid) <= 0) throw new Error("RSS needs a positive process id");
  if (process.platform === "linux") return parseLinuxRss(readFileSync(`/proc/${pid}/status`, "utf8"));
  if (process.platform === "darwin") {
    const current = Number(execFileSync("ps", ["-o", "rss=", "-p", String(pid)], { encoding: "utf8" }).trim()) / 1024;
    return { current, peak: current };
  }
  throw new Error(`RSS measurement is unsupported on ${process.platform}`);
};

export const sampleRss = (pid) => {
  let peak = 0;
  const sample = () => {
    const value = readRss(pid);
    peak = Math.max(peak, value.current, value.peak);
    return value.current;
  };
  sample();
  const timer = setInterval(sample, 250);
  timer.unref();
  return {
    stop: () => {
      clearInterval(timer);
      sample();
      return peak;
    },
  };
};
