// Browser interop for the Flick-powered code image generator (`/snippet/`).
// Widget state and presentation live in `State.fl`, `Actions.fl`, and `View.fl`.
import { element, type Ui } from "@flick-lang/runtime/ui/react/nodes";
import { encodeCodeParam } from "../playground/drafts.ts";
import { analyzeSnippet, EMPTY_ANALYSIS, formatSnippetSource, type SnippetAnalysis, warmSnippetCompiler } from "./analyze.ts";
import { copyCanvasPng, downloadCanvasPng, renderSnippetCanvas, type SnippetRenderSpec } from "./canvas.ts";
import { parseSnippetDirectives } from "./directives.ts";

export { attributes, inlineCode } from "../widgets/dom.ts";

export interface RenderInput {
  readonly code: string;
  readonly filename: string;
  readonly font_id: string;
  readonly font_size: number;
  readonly ligatures: boolean;
  readonly theme_id: string;
  readonly background_id: string;
  readonly custom_bg: string;
  readonly width: number;
  readonly padding: number;
  readonly show_line_numbers: boolean;
  readonly show_window_bar: boolean;
  readonly show_errors: boolean;
  readonly show_inlay_hints: boolean;
  readonly scale: number;
}

export interface RenderOutput {
  readonly pixel_width: number;
  readonly pixel_height: number;
  readonly fit_width: number;
}

export const configuration = (): { readonly locale: string } => {
  const root = document.getElementById("flick-snippet");
  return { locale: root?.dataset.locale ?? "en" };
};

export const canvasNode = (id: string, className: string): Ui =>
  element("canvas", { id, className }, {}, []);

export const notify = (id: string): void => {
  queueMicrotask(() => document.getElementById(id)?.click());
};

let latestInput: RenderInput | undefined;
let cachedAnalysisCode = "";
let cachedAnalysis: SnippetAnalysis = EMPTY_ANALYSIS;
let analysisController: AbortController | undefined;
let inFlightAnalysis: Promise<void> | undefined;
let renderSeq = 0;

const toSpec = (input: RenderInput, analysis: SnippetAnalysis): SnippetRenderSpec => ({
  parsed: parseSnippetDirectives(input.code),
  analysis,
  filename: input.filename,
  fontId: input.font_id,
  fontSize: input.font_size,
  ligatures: input.ligatures,
  themeId: input.theme_id,
  backgroundId: input.background_id,
  customBackground: input.custom_bg,
  width: input.width,
  padding: input.padding,
  showLineNumbers: input.show_line_numbers,
  showWindowBar: input.show_window_bar,
  showErrors: input.show_errors,
  showInlayHints: input.show_inlay_hints,
  scale: input.scale === 1 ? 1 : input.scale === 3 ? 3 : 2,
});

export const renderPreview = async (input: RenderInput): Promise<RenderOutput> => {
  const canvas = document.getElementById("flick-snippet-canvas");
  if (!(canvas instanceof HTMLCanvasElement)) {
    return { pixel_width: 0, pixel_height: 0, fit_width: input.width };
  }
  latestInput = input;
  const seq = ++renderSeq;
  const analysis = input.code === cachedAnalysisCode ? cachedAnalysis : EMPTY_ANALYSIS;
  const metrics = await renderSnippetCanvas(canvas, toSpec(input, analysis), () => seq !== renderSeq);
  return {
    pixel_width: metrics.pixelWidth,
    pixel_height: metrics.pixelHeight,
    fit_width: metrics.fitWidth,
  };
};

export const warmCompiler = (): Promise<string> => warmSnippetCompiler();

export const analyzeAndRender = async (input: RenderInput): Promise<RenderOutput> => {
  const canvas = document.getElementById("flick-snippet-canvas");
  if (!(canvas instanceof HTMLCanvasElement)) {
    return { pixel_width: 0, pixel_height: 0, fit_width: input.width };
  }
  latestInput = input;
  analysisController?.abort();
  const controller = new AbortController();
  analysisController = controller;

  const parsed = parseSnippetDirectives(input.code);
  const needsCompiler = input.show_errors || input.show_inlay_hints || parsed.pins.length > 0;

  let resolveWait: () => void = () => undefined;
  const wait = new Promise<void>((resolve) => {
    resolveWait = resolve;
  });
  inFlightAnalysis = wait;

  try {
    let analysis: SnippetAnalysis = EMPTY_ANALYSIS;
    if (needsCompiler) {
      analysis = await analyzeSnippet(
        parsed,
        { includeDiagnostics: input.show_errors, includeInlayHints: input.show_inlay_hints },
        controller.signal,
      );
      if (controller.signal.aborted) {
        return { pixel_width: 0, pixel_height: 0, fit_width: input.width };
      }
    }
    cachedAnalysisCode = input.code;
    cachedAnalysis = analysis;

    const current = latestInput ?? input;
    if (current.code !== input.code) {
      return { pixel_width: 0, pixel_height: 0, fit_width: current.width };
    }
    const seq = ++renderSeq;
    const metrics = await renderSnippetCanvas(canvas, toSpec(current, analysis), () => seq !== renderSeq);
    return {
      pixel_width: metrics.pixelWidth,
      pixel_height: metrics.pixelHeight,
      fit_width: metrics.fitWidth,
    };
  } finally {
    resolveWait();
    if (inFlightAnalysis === wait) inFlightAnalysis = undefined;
  }
};

export const formatCode = (source: string): Promise<string> => formatSnippetSource(source);

export const downloadPng = async (filename: string): Promise<void> => {
  await inFlightAnalysis?.catch(() => undefined);
  const canvas = document.getElementById("flick-snippet-canvas");
  if (!(canvas instanceof HTMLCanvasElement)) throw new Error("Snippet canvas is missing");
  await downloadCanvasPng(canvas, filename);
};

export const copyPng = async (): Promise<string> => {
  await inFlightAnalysis?.catch(() => undefined);
  const canvas = document.getElementById("flick-snippet-canvas");
  if (!(canvas instanceof HTMLCanvasElement)) throw new Error("Snippet canvas is missing");
  return copyCanvasPng(canvas);
};

export const openInPlayground = async (ru: boolean, source: string): Promise<string> => {
  const parsed = parseSnippetDirectives(source);
  const encoded = await encodeCodeParam(parsed.compiledSource);
  const envBase = (import.meta as { readonly env?: { readonly BASE_URL?: string } }).env?.BASE_URL ?? "/";
  const base = envBase.replace(/\/$/, "");
  const url = new URL(`${base}${ru ? "/ru" : ""}/play/`, location.origin);
  url.hash = new URLSearchParams({ code: encoded }).toString();
  const opened = window.open(url.href, "_blank", "noopener");
  if (!opened) location.assign(url.href);
  return "opened";
};

export const parseIntClamped = (raw: string, fallback: number, min: number, max: number): number => {
  const parsed = Number.parseInt(raw, 10);
  if (Number.isNaN(parsed)) return fallback;
  return Math.max(min, Math.min(max, parsed));
};
