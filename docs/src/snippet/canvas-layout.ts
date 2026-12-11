// Pure layout, typography, wrapping, and background helpers for the Flick code snippet Canvas renderer.
import type { VisibleInlayHint } from "./analyze.ts";
import type { ThemePalette, TokenSpan } from "./themes.ts";

export interface BackgroundPreset {
  readonly id: string;
  readonly kind: "gradient" | "solid" | "none";
  readonly stops?: readonly [string, string];
  readonly color?: string;
}

export const BACKGROUND_PRESETS: ReadonlyArray<BackgroundPreset> = [
  { id: "violet", kind: "gradient", stops: ["#5b3fd6", "#1560d4"] },
  { id: "transit", kind: "gradient", stops: ["#1560d4", "#0e8f5a"] },
  { id: "midnight", kind: "gradient", stops: ["#0b1230", "#252d63"] },
  { id: "coral", kind: "gradient", stops: ["#e8455c", "#5b3fd6"] },
  { id: "amber", kind: "gradient", stops: ["#f59e0b", "#e8455c"] },
  { id: "ink", kind: "solid", color: "#0e1116" },
  { id: "stone", kind: "solid", color: "#e3e6ea" },
  { id: "paper", kind: "solid", color: "#ffffff" },
  { id: "none", kind: "none" },
];

const bgMap = new Map(BACKGROUND_PRESETS.map((preset) => [preset.id, preset]));

export interface LinePart {
  readonly kind: "code" | "hint";
  readonly text: string;
  readonly color: string;
  readonly bold: boolean;
  readonly italic: boolean;
}

const FONT_STYLE_ITALIC = 1;
const FONT_STYLE_BOLD = 2;

export const fontString = (family: string, size: number, bold: boolean, italic: boolean): string =>
  `${italic ? "italic " : ""}${bold ? "700 " : "400 "}${size}px ${family}`;

export const drawRoundedRect = (
  ctx: CanvasRenderingContext2D,
  x: number,
  y: number,
  w: number,
  h: number,
  r: number,
): void => {
  const radius = Math.min(r, w / 2, h / 2);
  ctx.beginPath();
  ctx.moveTo(x + radius, y);
  ctx.arcTo(x + w, y, x + w, y + h, radius);
  ctx.arcTo(x + w, y + h, x, y + h, radius);
  ctx.arcTo(x, y + h, x, y, radius);
  ctx.arcTo(x, y, x + w, y, radius);
  ctx.closePath();
};

export const drawSquiggle = (
  ctx: CanvasRenderingContext2D,
  x: number,
  y: number,
  width: number,
  color: string,
): void => {
  const step = 4;
  const amp = 1.6;
  const end = x + Math.max(width, 6);
  ctx.save();
  ctx.strokeStyle = color;
  ctx.lineWidth = 1.35;
  ctx.lineCap = "round";
  ctx.lineJoin = "round";
  ctx.beginPath();
  let cur = x;
  let up = true;
  ctx.moveTo(cur, y);
  while (cur < end) {
    const next = Math.min(cur + step, end);
    ctx.lineTo(next, y + (up ? -amp : amp));
    cur = next;
    up = !up;
  }
  ctx.stroke();
  ctx.restore();
};

export const wrapText = (
  ctx: CanvasRenderingContext2D,
  text: string,
  maxWidth: number,
): Array<string> => {
  const out: Array<string> = [];
  for (const rawLine of text.split("\n")) {
    if (ctx.measureText(rawLine).width <= maxWidth) {
      out.push(rawLine);
      continue;
    }
    const words = rawLine.split(/(\s+)/);
    let current = "";
    for (const word of words) {
      const candidate = current + word;
      if (current.length > 0 && ctx.measureText(candidate).width > maxWidth) {
        out.push(current.trimEnd());
        current = word.trimStart();
      } else {
        current = candidate;
      }
    }
    if (current.length > 0) out.push(current.trimEnd());
  }
  return out.length > 0 ? out : [""];
};

/** Splits Shiki tokens for one line and interleaves any inlay hints at their exact columns. */
export const buildLineParts = (
  tokens: ReadonlyArray<TokenSpan>,
  hints: ReadonlyArray<VisibleInlayHint>,
  palette: ThemePalette,
): Array<LinePart> => {
  if (hints.length === 0) {
    return tokens.map((token) => ({
      kind: "code",
      text: token.text,
      color: token.color,
      bold: (token.fontStyle & FONT_STYLE_BOLD) !== 0,
      italic: (token.fontStyle & FONT_STYLE_ITALIC) !== 0,
    }));
  }

  const sortedHints = [...hints].sort((a, b) => a.column - b.column);
  const parts: Array<LinePart> = [];
  let hintIdx = 0;
  let col = 0;

  const flushHintsUpTo = (limit: number): void => {
    while (hintIdx < sortedHints.length && sortedHints[hintIdx]!.column <= limit) {
      const hint = sortedHints[hintIdx++]!;
      parts.push({
        kind: "hint",
        text: hint.label.trim(),
        color: palette.hintFg,
        bold: false,
        italic: false,
      });
    }
  };

  for (const token of tokens) {
    let offset = 0;
    const bold = (token.fontStyle & FONT_STYLE_BOLD) !== 0;
    const italic = (token.fontStyle & FONT_STYLE_ITALIC) !== 0;
    while (offset < token.text.length) {
      flushHintsUpTo(col);
      const nextHint = sortedHints[hintIdx];
      const tokenEnd = col + (token.text.length - offset);
      if (nextHint !== undefined && nextHint.column < tokenEnd) {
        const cut = Math.max(0, nextHint.column - col);
        if (cut > 0) {
          parts.push({ kind: "code", text: token.text.slice(offset, offset + cut), color: token.color, bold, italic });
          offset += cut;
          col += cut;
        }
        flushHintsUpTo(col);
      } else {
        parts.push({ kind: "code", text: token.text.slice(offset), color: token.color, bold, italic });
        col = tokenEnd;
        break;
      }
    }
  }
  flushHintsUpTo(Number.MAX_SAFE_INTEGER);
  return parts;
};

/** Computes the x-coordinate of UTF-16 `targetCol` on a line that may contain inlay hint pills. */
export const measureColumnX = (
  ctx: CanvasRenderingContext2D,
  family: string,
  fontSize: number,
  hintFontSize: number,
  lineText: string,
  hints: ReadonlyArray<VisibleInlayHint>,
  targetCol: number,
): number => {
  const clamped = Math.max(0, Math.min(targetCol, lineText.length));
  ctx.font = fontString(family, fontSize, false, false);
  let x = ctx.measureText(lineText.slice(0, clamped)).width;
  if (hints.length > 0) {
    ctx.font = fontString(family, hintFontSize, false, false);
    for (const hint of hints) {
      if (hint.column <= clamped) {
        x += ctx.measureText(hint.label.trim()).width + 14;
      }
    }
  }
  return x;
};

export const paintBackground = (
  ctx: CanvasRenderingContext2D,
  width: number,
  height: number,
  backgroundId: string,
  customBackground: string,
): void => {
  if (backgroundId === "none") return;
  if (backgroundId === "custom") {
    ctx.fillStyle = /^#[0-9a-f]{3,8}$/i.test(customBackground) ? customBackground : "#5b3fd6";
    ctx.fillRect(0, 0, width, height);
    return;
  }
  const preset = bgMap.get(backgroundId) ?? BACKGROUND_PRESETS[0]!;
  if (preset.kind === "none") return;
  if (preset.kind === "solid" && preset.color) {
    ctx.fillStyle = preset.color;
    ctx.fillRect(0, 0, width, height);
    return;
  }
  const [from, to] = preset.stops ?? ["#5b3fd6", "#1560d4"];
  const grad = ctx.createLinearGradient(0, 0, width, height);
  grad.addColorStop(0, from);
  grad.addColorStop(1, to);
  ctx.fillStyle = grad;
  ctx.fillRect(0, 0, width, height);
};
