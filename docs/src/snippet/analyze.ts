// Browser compiler analysis for `/snippet/`: runs check, inlay hints, and `// ^?`
// hover queries through the shared playground WASM worker without blocking preview.
import { check, formatSource, hover, inlayHints, loadChannel, plain } from "../playground/compiler.ts";
import { compiledOffsetToVisible, type ParsedSnippet } from "./directives.ts";

export interface VisibleDiagnostic {
  readonly visibleLine: number;
  readonly startCol: number;
  readonly endCol: number;
  readonly code: string;
  readonly severity: string;
  readonly message: string;
}

export interface VisibleInlayHint {
  readonly visibleLine: number;
  readonly column: number;
  readonly label: string;
}

export interface VisibleTypePin {
  readonly visibleLine: number;
  readonly column: number;
  readonly label: string;
}

export interface SnippetAnalysis {
  readonly diagnostics: ReadonlyArray<VisibleDiagnostic>;
  readonly inlayHints: ReadonlyArray<VisibleInlayHint>;
  readonly typePins: ReadonlyArray<VisibleTypePin>;
}

export const EMPTY_ANALYSIS: SnippetAnalysis = {
  diagnostics: [],
  inlayHints: [],
  typePins: [],
};

/** Extracts the concise type signature from compiler hover Markdown. */
export const extractHoverSummary = (markdown: string): string => {
  const fence = /```[^\n]*\n([\s\S]*?)```/.exec(markdown);
  if (fence?.[1]) {
    return fence[1].trim().split("\n").map((line) => line.trimEnd()).join("\n");
  }
  const firstLine = plain(markdown).split("\n").find((line) => line.trim().length > 0);
  return firstLine?.trim() ?? "";
};

export const warmSnippetCompiler = (): Promise<string> => loadChannel("main");

export const analyzeSnippet = async (
  parsed: ParsedSnippet,
  options: { readonly includeDiagnostics: boolean; readonly includeInlayHints: boolean },
  signal: AbortSignal,
): Promise<SnippetAnalysis> => {
  const source = parsed.compiledSource;
  if (source.trim().length === 0) return EMPTY_ANALYSIS;

  const rawDiagnostics = options.includeDiagnostics
    ? await check(source, signal)
    : [];
  if (signal.aborted) return EMPTY_ANALYSIS;

  const visibleDiagnostics: Array<VisibleDiagnostic> = [];
  for (const diag of rawDiagnostics) {
    if (diag.start < 0) continue;
    const startPos = compiledOffsetToVisible(parsed, diag.start);
    if (startPos === null) continue;
    const lineText = parsed.visibleLines[startPos.visibleLine]?.text ?? "";
    const endPos = diag.end >= diag.start ? compiledOffsetToVisible(parsed, diag.end) : null;
    const endCol =
      endPos !== null && endPos.visibleLine === startPos.visibleLine
        ? Math.max(startPos.column + 1, endPos.column)
        : Math.max(startPos.column + 1, lineText.length);
    visibleDiagnostics.push({
      visibleLine: startPos.visibleLine,
      startCol: startPos.column,
      endCol: Math.min(endCol, Math.max(1, lineText.length)),
      code: diag.code,
      severity: diag.severity,
      message: plain(diag.message),
    });
  }

  const visibleHints: Array<VisibleInlayHint> = [];
  if (options.includeInlayHints) {
    const rawHints = await inlayHints(source, signal);
    if (signal.aborted) return EMPTY_ANALYSIS;
    for (const hint of rawHints) {
      const pos = compiledOffsetToVisible(parsed, hint.at);
      if (pos === null) continue;
      visibleHints.push({
        visibleLine: pos.visibleLine,
        column: pos.column,
        label: hint.label,
      });
    }
  }

  const typePins: Array<VisibleTypePin> = [];
  for (const pin of parsed.pins) {
    if (signal.aborted) return EMPTY_ANALYSIS;
    const result = await hover(source, pin.compiledOffset, signal).catch(() => null);
    if (result !== null) {
      const summary = extractHoverSummary(result.text);
      if (summary.length > 0) {
        typePins.push({
          visibleLine: pin.visibleLine,
          column: pin.column,
          label: summary,
        });
      }
    }
  }

  return {
    diagnostics: visibleDiagnostics,
    inlayHints: visibleHints,
    typePins,
  };
};

export const formatSnippetSource = async (source: string): Promise<string> => {
  await loadChannel("main");
  return formatSource(source);
};
