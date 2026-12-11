// Lazy Shiki syntax highlighter and curated popular themes for `/snippet/`.
// Each Shiki theme module is dynamically imported on demand so zero themes
// bloat eager page chunks.
import type { HighlighterCore, LanguageRegistration, ThemeRegistration } from "shiki/core";
import { flickDark, flickLight } from "../styles/code-themes.mjs";

export interface SnippetThemeMeta {
  readonly id: string;
  readonly label: string;
  readonly mode: "dark" | "light";
  readonly bg: string;
  readonly fg: string;
  readonly accent: string;
  readonly shikiName: string;
  readonly loader?: () => Promise<{ readonly default: ThemeRegistration }>;
}

export interface ThemePalette {
  readonly bg: string;
  readonly fg: string;
  readonly isDark: boolean;
  readonly chromeBg: string;
  readonly border: string;
  readonly gutterFg: string;
  readonly titleFg: string;
  readonly errorColor: string;
  readonly errorBg: string;
  readonly warningColor: string;
  readonly warningBg: string;
  readonly hintBg: string;
  readonly hintFg: string;
  readonly calloutBg: string;
  readonly calloutBorder: string;
  readonly calloutFg: string;
}

export interface TokenSpan {
  readonly text: string;
  readonly color: string;
  readonly fontStyle: number;
}

export interface HighlightedSnippet {
  readonly lines: ReadonlyArray<ReadonlyArray<TokenSpan>>;
  readonly palette: ThemePalette;
}

export const SNIPPET_THEMES: ReadonlyArray<SnippetThemeMeta> = [
  {
    id: "flick-dark",
    label: "Flick Dark",
    mode: "dark",
    bg: "#141c40",
    fg: "#f4f6f8",
    accent: "#b7a5ff",
    shikiName: flickDark.name,
  },
  {
    id: "flick-light",
    label: "Flick Light",
    mode: "light",
    bg: "#ffffff",
    fg: "#0e1116",
    accent: "#5b3fd6",
    shikiName: flickLight.name,
  },
  {
    id: "tokyo-night",
    label: "Tokyo Night",
    mode: "dark",
    bg: "#1a1b26",
    fg: "#c0caf5",
    accent: "#7aa2f7",
    shikiName: "tokyo-night",
    loader: () => import("shiki/themes/tokyo-night.mjs"),
  },
  {
    id: "catppuccin-mocha",
    label: "Catppuccin Mocha",
    mode: "dark",
    bg: "#1e1e2e",
    fg: "#cdd6f4",
    accent: "#cba6f7",
    shikiName: "catppuccin-mocha",
    loader: () => import("shiki/themes/catppuccin-mocha.mjs"),
  },
  {
    id: "catppuccin-latte",
    label: "Catppuccin Latte",
    mode: "light",
    bg: "#eff1f5",
    fg: "#4c4f69",
    accent: "#8839ef",
    shikiName: "catppuccin-latte",
    loader: () => import("shiki/themes/catppuccin-latte.mjs"),
  },
  {
    id: "github-dark-default",
    label: "GitHub Dark",
    mode: "dark",
    bg: "#0d1117",
    fg: "#e6edf3",
    accent: "#d2a8ff",
    shikiName: "github-dark-default",
    loader: () => import("shiki/themes/github-dark-default.mjs"),
  },
  {
    id: "github-light-default",
    label: "GitHub Light",
    mode: "light",
    bg: "#ffffff",
    fg: "#1f2328",
    accent: "#8250df",
    shikiName: "github-light-default",
    loader: () => import("shiki/themes/github-light-default.mjs"),
  },
  {
    id: "dracula",
    label: "Dracula",
    mode: "dark",
    bg: "#282a36",
    fg: "#f8f8f2",
    accent: "#bd93f9",
    shikiName: "dracula",
    loader: () => import("shiki/themes/dracula.mjs"),
  },
  {
    id: "one-dark-pro",
    label: "One Dark Pro",
    mode: "dark",
    bg: "#282c34",
    fg: "#abb2bf",
    accent: "#c678dd",
    shikiName: "one-dark-pro",
    loader: () => import("shiki/themes/one-dark-pro.mjs"),
  },
  {
    id: "nord",
    label: "Nord",
    mode: "dark",
    bg: "#2e3440",
    fg: "#d8dee9",
    accent: "#88c0d0",
    shikiName: "nord",
    loader: () => import("shiki/themes/nord.mjs"),
  },
  {
    id: "gruvbox-dark-medium",
    label: "Gruvbox Dark",
    mode: "dark",
    bg: "#282828",
    fg: "#ebdbb2",
    accent: "#fabd2f",
    shikiName: "gruvbox-dark-medium",
    loader: () => import("shiki/themes/gruvbox-dark-medium.mjs"),
  },
  {
    id: "rose-pine",
    label: "Rosé Pine",
    mode: "dark",
    bg: "#191724",
    fg: "#e0def4",
    accent: "#c4a7e7",
    shikiName: "rose-pine",
    loader: () => import("shiki/themes/rose-pine.mjs"),
  },
  {
    id: "vesper",
    label: "Vesper",
    mode: "dark",
    bg: "#101010",
    fg: "#ffffff",
    accent: "#ffc799",
    shikiName: "vesper",
    loader: () => import("shiki/themes/vesper.mjs"),
  },
  {
    id: "kanagawa-wave",
    label: "Kanagawa Wave",
    mode: "dark",
    bg: "#1f1f28",
    fg: "#dcd7ba",
    accent: "#957fb8",
    shikiName: "kanagawa-wave",
    loader: () => import("shiki/themes/kanagawa-wave.mjs"),
  },
];

const themeMap = new Map(SNIPPET_THEMES.map((theme) => [theme.id, theme]));
export const themeById = (id: string): SnippetThemeMeta =>
  themeMap.get(id) ?? SNIPPET_THEMES[0]!;

let highlighterPromise: Promise<HighlighterCore> | undefined;
const loadedThemeNames = new Set<string>();

const getHighlighter = (): Promise<HighlighterCore> => {
  highlighterPromise ??= (async () => {
    const [{ createHighlighterCore }, { createJavaScriptRegexEngine }, flickGrammar] = await Promise.all([
      import("shiki/core"),
      import("shiki/engine/javascript"),
      import("../../../editors/vscode/syntaxes/flick.tmLanguage.json", { with: { type: "json" } }),
    ]);
    const core = await createHighlighterCore({
      engine: createJavaScriptRegexEngine(),
      themes: [flickDark as ThemeRegistration, flickLight as ThemeRegistration],
      langs: [{ ...flickGrammar.default, name: "flick" } as LanguageRegistration],
    });
    loadedThemeNames.add(flickDark.name);
    loadedThemeNames.add(flickLight.name);
    return core;
  })().catch((error: unknown) => {
    highlighterPromise = undefined;
    throw error;
  });
  return highlighterPromise;
};

const hexToRgb = (hex: string): [number, number, number] | null => {
  const clean = hex.replace("#", "").trim();
  if (clean.length !== 6) return null;
  const n = Number.parseInt(clean, 16);
  if (Number.isNaN(n)) return null;
  return [(n >> 16) & 0xff, (n >> 8) & 0xff, n & 0xff];
};

const mixHex = (a: string, b: string, weightB: number): string => {
  const ra = hexToRgb(a);
  const rb = hexToRgb(b);
  if (!ra || !rb) return a;
  const mix = (x: number, y: number): number => Math.round(x * (1 - weightB) + y * weightB);
  const toHex = (v: number): string => v.toString(16).padStart(2, "0");
  return `#${toHex(mix(ra[0], rb[0]))}${toHex(mix(ra[1], rb[1]))}${toHex(mix(ra[2], rb[2]))}`;
};

const paletteFrom = (meta: SnippetThemeMeta, actualBg?: string, actualFg?: string): ThemePalette => {
  const bg = actualBg ?? meta.bg;
  const fg = actualFg ?? meta.fg;
  const isDark = meta.mode === "dark";
  return {
    bg,
    fg,
    isDark,
    chromeBg: isDark ? mixHex(bg, "#000000", 0.22) : mixHex(bg, "#0e1116", 0.045),
    border: isDark ? mixHex(bg, "#ffffff", 0.14) : mixHex(bg, "#0e1116", 0.14),
    gutterFg: isDark ? mixHex(bg, fg, 0.42) : mixHex(bg, fg, 0.44),
    titleFg: isDark ? mixHex(bg, fg, 0.72) : mixHex(bg, fg, 0.68),
    errorColor: isDark ? "#ff7a8c" : "#c8283f",
    errorBg: isDark ? mixHex(bg, "#ff4d6d", 0.18) : mixHex(bg, "#c8283f", 0.09),
    warningColor: isDark ? "#ffc20e" : "#a16207",
    warningBg: isDark ? mixHex(bg, "#ffc20e", 0.16) : mixHex(bg, "#c48a00", 0.1),
    hintBg: isDark ? mixHex(bg, fg, 0.12) : mixHex(bg, fg, 0.075),
    hintFg: isDark ? mixHex(bg, fg, 0.72) : mixHex(bg, fg, 0.62),
    calloutBg: isDark ? mixHex(bg, meta.accent, 0.2) : mixHex(bg, meta.accent, 0.09),
    calloutBorder: isDark ? mixHex(bg, meta.accent, 0.62) : mixHex(bg, meta.accent, 0.5),
    calloutFg: fg,
  };
};

/** Highlights `code` as Flick under `themeId`, loading the Shiki theme lazily if needed. */
export const highlightSnippet = async (code: string, themeId: string): Promise<HighlightedSnippet> => {
  const meta = themeById(themeId);
  const core = await getHighlighter();
  if (!loadedThemeNames.has(meta.shikiName) && meta.loader) {
    const loaded = await meta.loader();
    await core.loadTheme(loaded.default);
    loadedThemeNames.add(meta.shikiName);
  }
  const tokenized = core.codeToTokens(code, { lang: "flick", theme: meta.shikiName });
  const palette = paletteFrom(meta, tokenized.bg, tokenized.fg);
  const lines: Array<Array<TokenSpan>> = tokenized.tokens.map((line) =>
    line.map((token) => ({
      text: token.content,
      color: token.color ?? palette.fg,
      fontStyle: token.fontStyle ?? 0,
    })),
  );
  return { lines, palette };
};
