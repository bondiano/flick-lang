import type { CellOutputRecord } from "./bridge.ts";

export interface LocalCell {
  id: number;
  input: string;
  backend: string;
  output: CellOutputRecord;
}

/** Only text crosses the channel. The guest builds its own UI from these fields. */
export interface WireCell {
  id: number;
  input: string;
  backend: string;
  tag: "inspect" | "declaration" | "info" | "fault";
  text: string;
  stdout: string;
  stderr: string;
}

export const FIELD_LIMIT = 16_384;
const SOURCE_BYTES = 64 * 1024;
const HISTORY_LIMIT = 100;
const HISTORY_BYTES = 512 * 1024;
const encoder = new TextEncoder();

export function isSharedSource(value: unknown): value is string {
  return typeof value === "string" && value.length <= SOURCE_BYTES
    && value.trim().length > 0 && encoder.encode(value).length <= SOURCE_BYTES;
}

export function excerpt(text: string): string {
  return text.length <= FIELD_LIMIT ? text : text.slice(0, FIELD_LIMIT - 2) + "\n…";
}

function display(out: CellOutputRecord): Pick<WireCell, "tag" | "text"> {
  switch (out.tag) {
    case "diagnostics": {
      const report = out.diagnostics.map(d => {
        const head = d.severity + "[" + d.code + "] " + d.message + (d.at ? " (" + d.at + ")" : "");
        return [head, ...d.lines.map(line => line.text + (line.caret ? "\n" + line.caret : ""))].join("\n");
      }).join("\n");
      return { tag: "fault", text: report || out.safe_fix_diff || out.message };
    }
    case "doc":
      return { tag: "inspect", text: out.doc_sections.map(s => [s.header, s.markdown].filter(Boolean).join("\n")).join("\n\n") || out.formatted };
    case "value":
    case "bytecode":
    case "inspect":
      return { tag: "inspect", text: out.formatted };
    case "declaration":
      return { tag: "declaration", text: out.message };
    case "help":
    case "let_bang":
    case "info":
      return { tag: "info", text: out.message };
    default:
      return { tag: "fault", text: out.message || out.tag };
  }
}

export function encodeCell(cell: LocalCell): WireCell | undefined {
  if (!isSharedSource(cell.input)) return undefined;
  const { tag, text } = display(cell.output);
  return {
    id: cell.id, input: cell.input, backend: cell.backend, tag,
    text: excerpt(text), stdout: excerpt(cell.output.stdout), stderr: excerpt(cell.output.stderr),
  };
}

export function isWireCell(value: unknown): value is WireCell {
  if (!value || typeof value !== "object") return false;
  const c = value as Partial<WireCell>;
  return typeof c.id === "number" && Number.isSafeInteger(c.id) && c.id > 0
    && isSharedSource(c.input)
    && (c.backend === "vm" || c.backend === "js")
    && (c.tag === "inspect" || c.tag === "declaration" || c.tag === "info" || c.tag === "fault")
    && [c.text, c.stdout, c.stderr].every(s => typeof s === "string" && s.length <= FIELD_LIMIT);
}

/** A new guest gets the most recent transcript that fits in one welcome message. */
export function recentCells(cells: readonly LocalCell[]): WireCell[] {
  const recent: WireCell[] = [];
  let bytes = 0;
  for (let i = cells.length - 1; i >= 0 && recent.length < HISTORY_LIMIT; i--) {
    const cell = encodeCell(cells[i]!);
    if (!cell) continue;
    bytes += encoder.encode(JSON.stringify(cell)).length + 1;
    if (bytes > HISTORY_BYTES) break;
    recent.push(cell);
  }
  return recent.reverse();
}
