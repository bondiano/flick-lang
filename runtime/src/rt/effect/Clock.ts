// The bindings of `Clock` on the kernel: the clock of the fiber, read anew by each call.
import { installedClock, toNanos } from "../clock.ts";

export const flickCurrentTimeMillis = (): number => installedClock()?.millis() ?? Date.now();
export const flickCurrentTimeNanos = (): bigint => installedClock()?.nanos() ?? toNanos(performance.timeOrigin + performance.now());
export const flickMonotonicTimeNanos = (): bigint => installedClock()?.monotonic() ?? toNanos(performance.now());
