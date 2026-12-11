// Directive parsing for Flick code image snippets:
//   - `// ---cut---` hides setup lines above it from the rendered image
//   - `// ---cut-after---` hides closing lines below it from the rendered image
//   - `//  ^?` pins a type callout beneath the character at `^` on the previous visible line
// All hidden lines stay in the compiled source so the browser compiler still type-checks
// the complete module and reports accurate hover types, inlay hints, and diagnostics.

export interface TypePinTarget {
  /** 0-based visible line index that the callout attaches to. */
  readonly visibleLine: number;
  /** 0-based UTF-16 column on that visible line where `^` points. */
  readonly column: number;
  /** UTF-16 offset in `compiledSource` to query with `hover(...)`. */
  readonly compiledOffset: number;
}

export interface VisibleLine {
  /** 1-based line number in the original source. */
  readonly originalLineNumber: number;
  /** 0-based line index in `compiledSource`. */
  readonly compiledLineIndex: number;
  /** Starting UTF-16 offset of this line inside `compiledSource`. */
  readonly compiledStart: number;
  /** Ending UTF-16 offset (before newline) inside `compiledSource`. */
  readonly compiledEnd: number;
  /** Displayed source text of this line. */
  readonly text: string;
}

export interface ParsedSnippet {
  /** Complete Flick source fed to the WASM compiler (directive comments blanked/stripped). */
  readonly compiledSource: string;
  /** Visible lines joined by `\n`, fed to Shiki for syntax highlighting. */
  readonly visibleSource: string;
  /** Metadata for each visible line, in display order. */
  readonly visibleLines: ReadonlyArray<VisibleLine>;
  /** Map from 0-based compiled line index -> 0-based visible line index. */
  readonly compiledToVisibleLine: ReadonlyMap<number, number>;
  /** `// ^?` type-pin targets positioned in both visible and compiled coordinates. */
  readonly pins: ReadonlyArray<TypePinTarget>;
}

const CUT_BEFORE = /^\s*\/\/\s*---cut---\s*$/;
const CUT_AFTER = /^\s*\/\/\s*---cut-after---\s*$/;
const TYPE_PIN = /^(\s*\/\/\s*)\^\?\s*$/;

const normalizeNewlines = (source: string): string => source.replaceAll("\r\n", "\n");

/** Parses `source` into compiled text, visible lines, and `// ^?` hover targets. */
export const parseSnippetDirectives = (rawSource: string): ParsedSnippet => {
  const source = normalizeNewlines(rawSource);
  const rawLines = source.split("\n");

  let cutBeforeIdx = -1;
  let cutAfterIdx = rawLines.length;
  for (let i = 0; i < rawLines.length; i++) {
    const line = rawLines[i] ?? "";
    if (CUT_BEFORE.test(line)) cutBeforeIdx = i;
    else if (CUT_AFTER.test(line) && cutAfterIdx === rawLines.length) cutAfterIdx = i;
  }

  // Keep 1:1 line count in `compiledSource` so compiler offsets never drift from line indices.
  const compiledLines: Array<string> = [];
  const lineStarts: Array<number> = [];
  let cursor = 0;
  for (let i = 0; i < rawLines.length; i++) {
    const line = rawLines[i] ?? "";
    lineStarts.push(cursor);
    const isDirective = CUT_BEFORE.test(line) || CUT_AFTER.test(line) || TYPE_PIN.test(line);
    // Support rustdoc-style `# ` hidden lines if pasted from Flick docs.
    const compiledLine = isDirective
      ? ""
      : line === "#"
        ? ""
        : line.startsWith("# ")
          ? line.slice(2)
          : line;
    compiledLines.push(compiledLine);
    cursor += compiledLine.length + 1;
  }

  const visibleLines: Array<VisibleLine> = [];
  const compiledToVisibleLine = new Map<number, number>();
  const pins: Array<TypePinTarget> = [];

  for (let i = 0; i < rawLines.length; i++) {
    const line = rawLines[i] ?? "";
    if (i <= cutBeforeIdx || i >= cutAfterIdx) continue;
    if (CUT_BEFORE.test(line) || CUT_AFTER.test(line)) continue;
    if (line === "#" || line.startsWith("# ")) continue;

    const pinMatch = TYPE_PIN.exec(line);
    if (pinMatch !== null) {
      const target = visibleLines[visibleLines.length - 1];
      if (target !== undefined) {
        const caretCol = pinMatch[1]!.length;
        const clampedCol = Math.max(0, Math.min(caretCol, Math.max(0, target.text.length - 1)));
        pins.push({
          visibleLine: visibleLines.length - 1,
          column: clampedCol,
          compiledOffset: target.compiledStart + clampedCol,
        });
      }
      continue;
    }

    const compiledLine = compiledLines[i] ?? "";
    const start = lineStarts[i] ?? 0;
    const visibleIdx = visibleLines.length;
    compiledToVisibleLine.set(i, visibleIdx);
    visibleLines.push({
      originalLineNumber: i + 1,
      compiledLineIndex: i,
      compiledStart: start,
      compiledEnd: start + compiledLine.length,
      text: compiledLine,
    });
  }

  return {
    compiledSource: compiledLines.join("\n"),
    visibleSource: visibleLines.map((l) => l.text).join("\n"),
    visibleLines,
    compiledToVisibleLine,
    pins,
  };
};

/** Maps a UTF-16 offset in `compiledSource` to `{ visibleLine, column }`, or null if hidden. */
export const compiledOffsetToVisible = (
  parsed: ParsedSnippet,
  offset: number,
): { readonly visibleLine: number; readonly column: number } | null => {
  if (offset < 0) return null;
  for (let i = 0; i < parsed.visibleLines.length; i++) {
    const line = parsed.visibleLines[i]!;
    if (offset >= line.compiledStart && offset <= line.compiledEnd) {
      return { visibleLine: i, column: offset - line.compiledStart };
    }
  }
  return null;
};
