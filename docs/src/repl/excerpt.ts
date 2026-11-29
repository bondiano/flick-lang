// Pure formatting helpers bridging REPL diagnostic JSON events and WireValues
// into Flick's `Render.fl` view records:
// - `render_human`-style diagnostic source excerpts with line numbers, source
//   text, `^^^` span underlines, and safe-fix rewritten phrases.
// - Folding detection and compact summary vs expanded text for large records
//   and lists (#1030).

import type { WireValue } from "./protocol.ts";
import { formatWireValue } from "./value.ts";

export interface RawDiagnosticEdit {
  readonly from?: number | undefined;
  readonly to?: number | undefined;
  readonly replacement?: string | undefined;
}

export interface RawDiagnosticFix {
  readonly message?: string | undefined;
  readonly safe?: boolean | undefined;
  readonly edits?: ReadonlyArray<RawDiagnosticEdit> | undefined;
}

export interface RawDiagnosticEvent {
  readonly code?: string | undefined;
  readonly severity?: string | undefined;
  readonly message?: string | undefined;
  readonly at?: string | undefined;
  readonly from?: number | undefined;
  readonly to?: number | undefined;
  readonly fixes?: ReadonlyArray<RawDiagnosticFix> | undefined;
}

export interface ExcerptLineView {
  readonly line_no: string;
  readonly text: string;
  readonly caret: string;
}

export interface DiagFixView {
  readonly message: string;
  readonly rewritten: string;
  readonly safe: boolean;
}

export interface DiagnosticView {
  readonly code: string;
  readonly severity: string;
  readonly message: string;
  readonly at: string;
  readonly lines: ReadonlyArray<ExcerptLineView>;
  readonly fixes: ReadonlyArray<DiagFixView>;
}

const applyEdits = (source: string, edits: ReadonlyArray<RawDiagnosticEdit>): string => {
  const valid = edits
    .filter((e): e is { from: number; to: number; replacement: string } =>
      typeof e.from === "number" && typeof e.to === "number" && typeof e.replacement === "string" && e.from >= 0 && e.to >= e.from && e.to <= source.length,
    )
    .sort((a, b) => b.from - a.from);
  if (valid.length === 0) return "";
  let out = source;
  for (const edit of valid) {
    out = out.slice(0, edit.from) + edit.replacement + out.slice(edit.to);
  }
  return out;
};

const lineOffsets = (source: string): ReadonlyArray<{ readonly start: number; readonly end: number; readonly text: string }> => {
  const parts = source.split("\n");
  const out: Array<{ start: number; end: number; text: string }> = [];
  let pos = 0;
  for (const text of parts) {
    const start = pos;
    const end = pos + text.length;
    out.push({ start, end, text });
    pos = end + 1;
  }
  return out;
};

/** Builds `render_human`-aligned source excerpt lines with `^^^` carets. */
export const buildExcerptLines = (source: string, from?: number, to?: number): ReadonlyArray<ExcerptLineView> => {
  if (typeof from !== "number" || from < 0 || source.length === 0) return [];
  const clampedFrom = Math.min(from, source.length);
  const clampedTo = Math.max(clampedFrom + 1, Math.min(typeof to === "number" ? to : clampedFrom + 1, source.length));
  const lines = lineOffsets(source);
  const gutterWidth = String(lines.length).length;
  const result: Array<ExcerptLineView> = [];

  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    if (line === undefined) continue;
    const overlaps = clampedFrom <= line.end && clampedTo > line.start;
    if (!overlaps) continue;
    const colStart = Math.max(0, clampedFrom - line.start);
    const colEnd = Math.min(line.text.length, Math.max(colStart + 1, clampedTo - line.start));
    const width = Math.max(1, colEnd - colStart);
    result.push({
      line_no: String(i + 1).padStart(gutterWidth, " "),
      text: line.text,
      caret: `${" ".repeat(colStart)}${"^".repeat(width)}`,
    });
  }
  return result;
};

/** Maps raw `flick check --diagnostics json` events into Flick `DiagnosticView`s. */
export const toDiagnosticViews = (
  source: string,
  events: ReadonlyArray<unknown>,
): ReadonlyArray<DiagnosticView> =>
  events
    .filter((ev): ev is RawDiagnosticEvent => typeof ev === "object" && ev !== null)
    .map((ev) => ({
      code: ev.code ?? "E000",
      severity: ev.severity ?? "error",
      message: ev.message ?? "",
      at: ev.at ?? "",
      lines: buildExcerptLines(source, ev.from, ev.to),
      fixes: (ev.fixes ?? []).map((fix) => ({
        message: fix.message ?? "",
        rewritten: fix.safe && fix.edits !== undefined ? applyEdits(source, fix.edits) : "",
        safe: Boolean(fix.safe),
      })),
    }));

const FOLD_ITEM_THRESHOLD = 4;
const FOLD_LENGTH_THRESHOLD = 72;

const summarizeWire = (value: WireValue): string => {
  if (value.kind === "list") {
    const count = value.items.length + value.truncated;
    const preview = value.items.slice(0, 2).map((item) => formatWireValue(item, null)).join(", ");
    return `[${preview}, … (${count} items)]`;
  }
  if (value.kind === "record") {
    const count = value.fields.length + value.truncated;
    const preview = value.fields
      .slice(0, 2)
      .map(([k, v]) => `${k} = ${formatWireValue(v, null)}`)
      .join(", ");
    return `{ ${preview}, … (${count} fields) }`;
  }
  const compact = formatWireValue(value, null);
  return compact.length > FOLD_LENGTH_THRESHOLD ? `${compact.slice(0, FOLD_LENGTH_THRESHOLD)}…` : compact;
};

/** Splits a formatted `value : Type` string into value text plus optional fold summary/full view. */
export const buildValueDisplay = (
  wireValue: WireValue,
  formatted: string,
  displayType: string | null,
): {
  readonly value_text: string;
  readonly foldable: boolean;
  readonly fold_summary: string;
  readonly fold_full: string;
} => {
  let valueText = formatted;
  if (displayType !== null && displayType.length > 0) {
    const suffix = ` : ${displayType}`;
    if (valueText.endsWith(suffix)) {
      valueText = valueText.slice(0, -suffix.length);
    }
  }
  const isLargeCollection =
    (wireValue.kind === "list" && (wireValue.items.length + wireValue.truncated > FOLD_ITEM_THRESHOLD || valueText.length > FOLD_LENGTH_THRESHOLD)) ||
    (wireValue.kind === "record" && (wireValue.fields.length + wireValue.truncated > FOLD_ITEM_THRESHOLD || valueText.length > FOLD_LENGTH_THRESHOLD));
  if (!isLargeCollection) {
    return { value_text: valueText, foldable: false, fold_summary: "", fold_full: "" };
  }
  return {
    value_text: valueText,
    foldable: true,
    fold_summary: summarizeWire(wireValue),
    fold_full: valueText,
  };
};
