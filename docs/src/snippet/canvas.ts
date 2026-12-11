// High-DPI HTML5 Canvas 2D renderer for Flick code snippet images.
// Deterministic, CORS-free (all fonts are self-hosted on the same origin),
// supporting syntax highlighting, ligatures, window chrome, line numbers,
// inlay hints, compiler diagnostics, and `// ^?` type callouts.
import type { SnippetAnalysis, VisibleDiagnostic, VisibleInlayHint, VisibleTypePin } from "./analyze.ts";
import {
  buildLineParts,
  drawRoundedRect,
  drawSquiggle,
  fontString,
  type LinePart,
  measureColumnX,
  paintBackground,
  wrapText,
} from "./canvas-layout.ts";
import type { ParsedSnippet } from "./directives.ts";
import { ensureFontLoaded, fontById } from "./fonts.ts";
import { highlightSnippet } from "./themes.ts";

export { BACKGROUND_PRESETS, type BackgroundPreset } from "./canvas-layout.ts";

export interface SnippetRenderSpec {
  readonly parsed: ParsedSnippet;
  readonly analysis: SnippetAnalysis;
  readonly filename: string;
  readonly fontId: string;
  readonly fontSize: number;
  readonly ligatures: boolean;
  readonly themeId: string;
  readonly backgroundId: string;
  readonly customBackground: string;
  readonly width: number;
  readonly padding: number;
  readonly showLineNumbers: boolean;
  readonly showWindowBar: boolean;
  readonly showErrors: boolean;
  readonly showInlayHints: boolean;
  readonly scale: 1 | 2 | 3;
}

export interface RenderMetrics {
  readonly cssWidth: number;
  readonly cssHeight: number;
  readonly pixelWidth: number;
  readonly pixelHeight: number;
  readonly fitWidth: number;
}

export const renderSnippetCanvas = async (
  canvas: HTMLCanvasElement,
  spec: SnippetRenderSpec,
  isStale?: () => boolean,
): Promise<RenderMetrics> => {
  const font = fontById(spec.fontId);
  await ensureFontLoaded(font.id).catch(() => undefined);
  if (isStale?.()) {
    return { cssWidth: 0, cssHeight: 0, pixelWidth: 0, pixelHeight: 0, fitWidth: spec.width };
  }

  const highlighted = await highlightSnippet(spec.parsed.visibleSource, spec.themeId);
  if (isStale?.()) {
    return { cssWidth: 0, cssHeight: 0, pixelWidth: 0, pixelHeight: 0, fitWidth: spec.width };
  }
  const { palette } = highlighted;
  const ctx = canvas.getContext("2d");
  if (ctx === null) throw new Error("Canvas 2D context is unavailable");

  canvas.style.fontVariantLigatures = spec.ligatures && font.hasLigatures ? "contextual common-ligatures" : "none";

  const fontSize = Math.max(11, Math.min(24, spec.fontSize));
  const hintFontSize = Math.max(10, Math.round(fontSize * 0.84));
  const calloutFontSize = Math.max(11, Math.round(fontSize * 0.86));
  const lineHeight = Math.round(fontSize * 1.62);
  const padding = Math.max(0, Math.min(180, spec.padding));
  const cardPadX = 24;
  const cardPadY = 22;
  const chromeHeight = spec.showWindowBar ? 42 : 0;
  const cardRadius = 12;

  const lines = spec.parsed.visibleLines.length > 0
    ? spec.parsed.visibleLines
    : [{ originalLineNumber: 1, compiledLineIndex: 0, compiledStart: 0, compiledEnd: 0, text: "" }];

  const hintsByLine = new Map<number, Array<VisibleInlayHint>>();
  if (spec.showInlayHints) {
    for (const hint of spec.analysis.inlayHints) {
      const bucket = hintsByLine.get(hint.visibleLine) ?? [];
      bucket.push(hint);
      hintsByLine.set(hint.visibleLine, bucket);
    }
  }

  const diagsByLine = new Map<number, Array<VisibleDiagnostic>>();
  if (spec.showErrors) {
    for (const diag of spec.analysis.diagnostics) {
      const bucket = diagsByLine.get(diag.visibleLine) ?? [];
      bucket.push(diag);
      diagsByLine.set(diag.visibleLine, bucket);
    }
  }

  const pinsByLine = new Map<number, Array<VisibleTypePin>>();
  for (const pin of spec.analysis.typePins) {
    const bucket = pinsByLine.get(pin.visibleLine) ?? [];
    bucket.push(pin);
    pinsByLine.set(pin.visibleLine, bucket);
  }

  ctx.font = fontString(font.family, fontSize, false, false);
  const gutterDigits = Math.max(2, String(lines.length).length);
  const gutterWidth = spec.showLineNumbers
    ? Math.ceil(ctx.measureText("9".repeat(gutterDigits)).width) + 20
    : 0;

  // Measure tightest content width for "Fit to code"
  let maxContentWidth = 220;
  const linePartsList: Array<Array<LinePart>> = [];
  for (let i = 0; i < lines.length; i++) {
    const tokens = highlighted.lines[i] ?? [{ text: lines[i]!.text, color: palette.fg, fontStyle: 0 }];
    const parts = buildLineParts(tokens, hintsByLine.get(i) ?? [], palette);
    linePartsList.push(parts);

    let lineW = 0;
    for (const part of parts) {
      if (part.kind === "hint") {
        ctx.font = fontString(font.family, hintFontSize, false, false);
        lineW += ctx.measureText(part.text).width + 14;
      } else {
        ctx.font = fontString(font.family, fontSize, part.bold, part.italic);
        lineW += ctx.measureText(part.text).width;
      }
    }
    if (lineW > maxContentWidth) maxContentWidth = lineW;
  }

  if (spec.showWindowBar && spec.filename.trim().length > 0) {
    ctx.font = fontString(font.family, 13, false, false);
    const titleNeeded = ctx.measureText(spec.filename.trim()).width + 180;
    if (titleNeeded > maxContentWidth + gutterWidth) {
      maxContentWidth = titleNeeded - gutterWidth;
    }
  }

  const fitWidth = Math.max(
    360,
    Math.min(2400, Math.ceil((maxContentWidth + gutterWidth + cardPadX * 2 + padding * 2) / 10) * 10),
  );

  const cssWidth = Math.max(360, Math.min(2400, spec.width));
  const cardWidth = Math.max(240, cssWidth - padding * 2);
  const codeAreaWidth = Math.max(160, cardWidth - cardPadX * 2 - gutterWidth);

  // First pass: measure vertical layout for code lines + type callouts + diagnostic boxes
  interface RowLayout {
    readonly lineIndex: number;
    readonly codeY: number;
    readonly pins: ReadonlyArray<{ readonly pin: VisibleTypePin; readonly y: number; readonly lines: ReadonlyArray<string>; readonly boxH: number }>;
    readonly diags: ReadonlyArray<{ readonly diag: VisibleDiagnostic; readonly y: number; readonly lines: ReadonlyArray<string>; readonly boxH: number }>;
  }

  const rows: Array<RowLayout> = [];
  let yCursor = padding + chromeHeight + cardPadY;
  const calloutLineH = Math.round(calloutFontSize * 1.45);

  for (let i = 0; i < lines.length; i++) {
    const codeY = yCursor;
    yCursor += lineHeight;

    const pinLayouts: Array<{ readonly pin: VisibleTypePin; readonly y: number; readonly lines: ReadonlyArray<string>; readonly boxH: number }> = [];
    const linePins = pinsByLine.get(i) ?? [];
    for (const pin of linePins) {
      ctx.font = fontString(font.family, calloutFontSize, false, false);
      const wrapped = wrapText(ctx, pin.label, Math.max(120, codeAreaWidth - 24));
      const boxH = wrapped.length * calloutLineH + 14;
      yCursor += 7; // caret height + gap
      pinLayouts.push({ pin, y: yCursor, lines: wrapped, boxH });
      yCursor += boxH + 8;
    }

    const diagLayouts: Array<{ readonly diag: VisibleDiagnostic; readonly y: number; readonly lines: ReadonlyArray<string>; readonly boxH: number }> = [];
    const lineDiags = diagsByLine.get(i) ?? [];
    for (const diag of lineDiags) {
      ctx.font = fontString(font.family, calloutFontSize, false, false);
      const prefix = diag.code ? `${diag.code}: ` : "";
      const wrapped = wrapText(ctx, `${prefix}${diag.message}`, Math.max(120, codeAreaWidth - 28));
      const boxH = wrapped.length * calloutLineH + 14;
      yCursor += 5;
      diagLayouts.push({ diag, y: yCursor, lines: wrapped, boxH });
      yCursor += boxH + 7;
    }

    rows.push({ lineIndex: i, codeY, pins: pinLayouts, diags: diagLayouts });
  }

  const cardHeight = yCursor - padding + cardPadY;
  const cssHeight = Math.ceil(cardHeight + padding * 2);
  const scale = spec.scale;
  const pixelWidth = Math.round(cssWidth * scale);
  const pixelHeight = Math.round(cssHeight * scale);

  canvas.width = pixelWidth;
  canvas.height = pixelHeight;

  ctx.setTransform(scale, 0, 0, scale, 0, 0);
  ctx.clearRect(0, 0, cssWidth, cssHeight);

  // 1. Background
  paintBackground(ctx, cssWidth, cssHeight, spec.backgroundId, spec.customBackground);

  // 2. Card shadow + fill + border
  const cardX = padding;
  const cardY = padding;
  ctx.save();
  ctx.shadowColor = palette.isDark ? "rgba(6, 9, 24, 0.52)" : "rgba(14, 17, 22, 0.2)";
  ctx.shadowBlur = padding > 0 ? 34 : 0;
  ctx.shadowOffsetY = padding > 0 ? 16 : 0;
  drawRoundedRect(ctx, cardX, cardY, cardWidth, cardHeight, cardRadius);
  ctx.fillStyle = palette.bg;
  ctx.fill();
  ctx.restore();

  // Clip card internals so chrome bar & highlights stay cleanly inside rounded corners
  ctx.save();
  drawRoundedRect(ctx, cardX, cardY, cardWidth, cardHeight, cardRadius);
  ctx.clip();

  // 3. Optional window bar
  if (spec.showWindowBar) {
    ctx.fillStyle = palette.chromeBg;
    ctx.fillRect(cardX, cardY, cardWidth, chromeHeight);
    ctx.fillStyle = palette.border;
    ctx.fillRect(cardX, cardY + chromeHeight - 1, cardWidth, 1);

    const dotY = cardY + chromeHeight / 2;
    const dotColors = ["#ff5f57", "#febc2e", "#28c840"];
    dotColors.forEach((dotColor, idx) => {
      ctx.beginPath();
      ctx.arc(cardX + 20 + idx * 20, dotY, 5.5, 0, Math.PI * 2);
      ctx.fillStyle = dotColor;
      ctx.fill();
    });

    if (spec.filename.trim().length > 0) {
      ctx.font = fontString(font.family, 12.5, false, false);
      ctx.fillStyle = palette.titleFg;
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText(spec.filename.trim(), cardX + cardWidth / 2, dotY + 0.5);
    }

    // Subtle right-hand Flick badge
    ctx.font = fontString(font.family, 11, true, false);
    ctx.fillStyle = palette.gutterFg;
    ctx.textAlign = "right";
    ctx.textBaseline = "middle";
    ctx.fillText("flick", cardX + cardWidth - 18, dotY + 0.5);
    ctx.textAlign = "left";
  }

  // 4. Code lines, gutter, inlay hints, squiggles, type pins, diagnostics
  const codeStartX = cardX + cardPadX + gutterWidth;
  ctx.textAlign = "left";
  ctx.textBaseline = "alphabetic";

  for (const row of rows) {
    const line = lines[row.lineIndex]!;
    const parts = linePartsList[row.lineIndex] ?? [];
    const baselineY = row.codeY + Math.round(fontSize * 1.15);
    const lineHints = hintsByLine.get(row.lineIndex) ?? [];

    // Subtle error line tint when diagnostics exist on this line
    if (row.diags.length > 0) {
      const hasError = row.diags.some((d) => d.diag.severity === "error");
      ctx.fillStyle = hasError ? palette.errorBg : palette.warningBg;
      ctx.fillRect(cardX, row.codeY, cardWidth, lineHeight);
    }

    // Line number
    if (spec.showLineNumbers) {
      ctx.font = fontString(font.family, fontSize, false, false);
      ctx.fillStyle = palette.gutterFg;
      ctx.textAlign = "right";
      ctx.fillText(String(row.lineIndex + 1), codeStartX - 18, baselineY);
      ctx.textAlign = "left";
    }

    // Tokens + inline inlay hint pills
    let x = codeStartX;
    for (const part of parts) {
      if (part.kind === "hint") {
        ctx.font = fontString(font.family, hintFontSize, false, false);
        const textW = ctx.measureText(part.text).width;
        const pillW = textW + 10;
        const pillH = Math.round(hintFontSize * 1.38);
        const pillY = row.codeY + Math.round((lineHeight - pillH) / 2);
        x += 3;
        drawRoundedRect(ctx, x, pillY, pillW, pillH, 4);
        ctx.fillStyle = palette.hintBg;
        ctx.fill();
        ctx.fillStyle = palette.hintFg;
        ctx.fillText(part.text, x + 5, baselineY - 0.5);
        x += pillW + 3;
      } else {
        ctx.font = fontString(font.family, fontSize, part.bold, part.italic);
        ctx.fillStyle = part.color;
        ctx.fillText(part.text, x, baselineY);
        x += ctx.measureText(part.text).width;
      }
    }

    // Wavy diagnostic underlines
    for (const { diag } of row.diags) {
      const startX = codeStartX + measureColumnX(ctx, font.family, fontSize, hintFontSize, line.text, lineHints, diag.startCol);
      const endX = codeStartX + measureColumnX(ctx, font.family, fontSize, hintFontSize, line.text, lineHints, diag.endCol);
      const color = diag.severity === "error" ? palette.errorColor : palette.warningColor;
      drawSquiggle(ctx, startX, baselineY + 3.5, Math.max(8, endX - startX), color);
    }

    // `// ^?` type callout cards
    for (const pinRow of row.pins) {
      ctx.font = fontString(font.family, calloutFontSize, false, false);
      const caretX = Math.min(
        cardX + cardWidth - cardPadX - 14,
        codeStartX + measureColumnX(ctx, font.family, fontSize, hintFontSize, line.text, lineHints, pinRow.pin.column) + 4,
      );
      const textWidth = Math.max(...pinRow.lines.map((l) => ctx.measureText(l).width), 40);
      const boxW = Math.min(codeAreaWidth, textWidth + 22);
      const maxBoxX = cardX + cardWidth - cardPadX - boxW;
      const boxX = Math.max(codeStartX, Math.min(caretX - 16, maxBoxX));

      // Upward caret triangle
      ctx.beginPath();
      ctx.moveTo(caretX, pinRow.y - 6);
      ctx.lineTo(caretX - 6, pinRow.y + 1);
      ctx.lineTo(caretX + 6, pinRow.y + 1);
      ctx.closePath();
      ctx.fillStyle = palette.calloutBorder;
      ctx.fill();

      drawRoundedRect(ctx, boxX, pinRow.y, boxW, pinRow.boxH, 6);
      ctx.fillStyle = palette.calloutBg;
      ctx.fill();
      ctx.strokeStyle = palette.calloutBorder;
      ctx.lineWidth = 1;
      ctx.stroke();

      ctx.fillStyle = palette.calloutFg;
      pinRow.lines.forEach((textLine, idx) => {
        ctx.fillText(textLine, boxX + 11, pinRow.y + 7 + (idx + 1) * calloutLineH - 3);
      });
    }

    // Diagnostic message boxes
    for (const diagRow of row.diags) {
      const isError = diagRow.diag.severity === "error";
      const accent = isError ? palette.errorColor : palette.warningColor;
      const bg = isError ? palette.errorBg : palette.warningBg;
      const boxX = codeStartX;
      const boxW = codeAreaWidth;

      drawRoundedRect(ctx, boxX, diagRow.y, boxW, diagRow.boxH, 6);
      ctx.fillStyle = bg;
      ctx.fill();
      ctx.fillStyle = accent;
      ctx.fillRect(boxX, diagRow.y, 3, diagRow.boxH);

      ctx.font = fontString(font.family, calloutFontSize, false, false);
      ctx.fillStyle = palette.fg;
      diagRow.lines.forEach((textLine, idx) => {
        ctx.fillText(textLine, boxX + 12, diagRow.y + 7 + (idx + 1) * calloutLineH - 3);
      });
    }
  }

  ctx.restore();

  // Crisp outer card border
  drawRoundedRect(ctx, cardX + 0.5, cardY + 0.5, cardWidth - 1, cardHeight - 1, cardRadius);
  ctx.strokeStyle = palette.border;
  ctx.lineWidth = 1;
  ctx.stroke();

  return { cssWidth, cssHeight, pixelWidth, pixelHeight, fitWidth };
};

export const pngFilename = (filename: string): string => {
  const clean = filename.trim().replace(/\.fl$/i, "") || "snippet";
  return `${clean.replace(/[^A-Za-z0-9._-]+/g, "-")}.png`;
};

const canvasToPngBlob = (canvas: HTMLCanvasElement): Promise<Blob> =>
  new Promise((resolve, reject) => {
    canvas.toBlob((blob) => {
      if (blob === null) reject(new Error("Could not encode PNG image"));
      else resolve(blob);
    }, "image/png");
  });

export const downloadCanvasPng = async (canvas: HTMLCanvasElement, filename: string): Promise<void> => {
  const blob = await canvasToPngBlob(canvas);
  const url = URL.createObjectURL(blob);
  const link = document.createElement("a");
  link.href = url;
  link.download = pngFilename(filename);
  link.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
};

export const copyCanvasPng = async (canvas: HTMLCanvasElement): Promise<string> => {
  if (typeof ClipboardItem === "undefined" || !navigator.clipboard?.write) {
    return "unsupported";
  }
  const blob = await canvasToPngBlob(canvas);
  await navigator.clipboard.write([new ClipboardItem({ "image/png": blob })]);
  return "copied";
};
