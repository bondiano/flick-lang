import { excerpt, FIELD_LIMIT, isSharedSource } from "./peer-cells.ts";

/** A watch as the Flick model holds it. */
export interface LocalWatch {
  id: number;
  expr: string;
  status: string;
  value: string;
  ty: string;
  value_revision: number;
  attempted: number;
  message: string;
}

/** A watch on the channel, with the names the terminal REPL's watch protocol gives it. */
export interface WireWatch {
  id: number;
  expr: string;
  status: "current" | "failed" | "interrupted" | "kept";
  value: string;
  type: string;
  valueRevision: number;
  attempted: number;
  message: string;
}

/** Every watch of the host's session at its accepted revision; `seq` grows with each change. */
export interface WatchSnapshot {
  seq: number;
  revision: number;
  watches: WireWatch[];
}

export const NO_WATCHES: WatchSnapshot = { seq: 0, revision: 0, watches: [] };

const WATCH_LIMIT = 100;
const STATUSES: ReadonlySet<unknown> = new Set(["current", "failed", "interrupted", "kept"]);

const isCount = (value: unknown, least: number): value is number =>
  typeof value === "number" && Number.isSafeInteger(value) && value >= least;

const isField = (value: unknown): value is string => typeof value === "string" && value.length <= FIELD_LIMIT;

export function encodeWatches(watches: readonly LocalWatch[]): WireWatch[] {
  return watches.filter(w => isSharedSource(w.expr)).slice(0, WATCH_LIMIT).map(w => ({
    id: w.id, expr: w.expr, status: STATUSES.has(w.status) ? (w.status as WireWatch["status"]) : "failed",
    value: excerpt(w.value), type: excerpt(w.ty), valueRevision: w.value_revision,
    attempted: w.attempted, message: excerpt(w.message),
  }));
}

export function decodeWatches(watches: readonly WireWatch[]): LocalWatch[] {
  return watches.map(w => ({
    id: w.id, expr: w.expr, status: w.status, value: w.value, ty: w.type,
    value_revision: w.valueRevision, attempted: w.attempted, message: w.message,
  }));
}

function isWireWatch(value: unknown): value is WireWatch {
  if (!value || typeof value !== "object") return false;
  const w = value as Partial<WireWatch>;
  return isCount(w.id, 1) && isSharedSource(w.expr) && STATUSES.has(w.status)
    && isField(w.value) && isField(w.type) && isField(w.message)
    && isCount(w.valueRevision, 0) && isCount(w.attempted, -1);
}

export function isWatchSnapshot(value: unknown): value is WatchSnapshot {
  if (!value || typeof value !== "object") return false;
  const s = value as Partial<WatchSnapshot>;
  if (!isCount(s.seq, 0) || !isCount(s.revision, 0) || !Array.isArray(s.watches) || s.watches.length > WATCH_LIMIT) {
    return false;
  }
  let last = 0;
  for (const watch of s.watches) {
    if (!isWireWatch(watch) || watch.id <= last) return false;
    last = watch.id;
  }
  return true;
}
