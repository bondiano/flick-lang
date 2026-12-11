// Self-hosted OFL coding fonts loaded on demand for `/snippet/` so other pages
// pay zero font bytes and HTML5 Canvas renders crisp glyphs without CORS taint.

export interface SnippetFont {
  readonly id: string;
  readonly label: string;
  readonly family: string;
  readonly hasLigatures: boolean;
  readonly faces: ReadonlyArray<{
    readonly file: string;
    readonly weight: string;
    readonly unicodeRange: string;
  }>;
}

const LATIN_RANGE =
  "U+0000-00FF, U+0131, U+0152-0153, U+02BB-02BC, U+02C6, U+02DA, U+02DC, U+0304, U+0308, U+0329, U+2000-206F, U+20AC, U+2122, U+2191, U+2193, U+2212, U+2215, U+FEFF, U+FFFD";
const CYRILLIC_RANGE = "U+0301, U+0400-045F, U+0490-0491, U+04B0-04B1, U+2116";

export const SNIPPET_FONTS: ReadonlyArray<SnippetFont> = [
  {
    id: "fira-code",
    label: "Fira Code",
    family: "'Fira Code', 'JetBrains Mono', ui-monospace, monospace",
    hasLigatures: true,
    faces: [
      { file: "fira-code-latin.woff2", weight: "300 700", unicodeRange: LATIN_RANGE },
      { file: "fira-code-cyrillic.woff2", weight: "300 700", unicodeRange: CYRILLIC_RANGE },
    ],
  },
  {
    id: "jetbrains-mono",
    label: "JetBrains Mono",
    family: "'JetBrains Mono', ui-monospace, monospace",
    hasLigatures: true,
    faces: [
      { file: "jetbrains-mono-latin.woff2", weight: "100 800", unicodeRange: LATIN_RANGE },
      { file: "jetbrains-mono-cyrillic.woff2", weight: "100 800", unicodeRange: CYRILLIC_RANGE },
    ],
  },
  {
    id: "ibm-plex-mono",
    label: "IBM Plex Mono",
    family: "'IBM Plex Mono', 'JetBrains Mono', ui-monospace, monospace",
    hasLigatures: false,
    faces: [
      { file: "ibm-plex-mono-latin.woff2", weight: "400", unicodeRange: LATIN_RANGE },
      { file: "ibm-plex-mono-latin-bold.woff2", weight: "700", unicodeRange: LATIN_RANGE },
      { file: "ibm-plex-mono-cyrillic.woff2", weight: "400", unicodeRange: CYRILLIC_RANGE },
      { file: "ibm-plex-mono-cyrillic-bold.woff2", weight: "700", unicodeRange: CYRILLIC_RANGE },
    ],
  },
  {
    id: "cascadia-code",
    label: "Cascadia Code",
    family: "'Cascadia Code', 'JetBrains Mono', ui-monospace, monospace",
    hasLigatures: true,
    faces: [
      { file: "cascadia-code-latin.woff2", weight: "200 700", unicodeRange: LATIN_RANGE },
      { file: "cascadia-code-cyrillic.woff2", weight: "200 700", unicodeRange: CYRILLIC_RANGE },
    ],
  },
  {
    id: "source-code-pro",
    label: "Source Code Pro",
    family: "'Source Code Pro', 'JetBrains Mono', ui-monospace, monospace",
    hasLigatures: false,
    faces: [
      { file: "source-code-pro-latin.woff2", weight: "200 900", unicodeRange: LATIN_RANGE },
      { file: "source-code-pro-cyrillic.woff2", weight: "200 900", unicodeRange: CYRILLIC_RANGE },
    ],
  },
];

const fontMap = new Map(SNIPPET_FONTS.map((font) => [font.id, font]));
const loadedFonts = new Map<string, Promise<void>>();

export const fontById = (id: string): SnippetFont =>
  fontMap.get(id) ?? SNIPPET_FONTS[0]!;

const basePrefix = (): string => {
  const envBase = (import.meta as { readonly env?: { readonly BASE_URL?: string } }).env?.BASE_URL ?? "/";
  return envBase.replace(/\/$/, "");
};

/** Loads the requested coding font's WOFF2 faces into `document.fonts` once. */
export const ensureFontLoaded = (id: string): Promise<void> => {
  const font = fontById(id);
  const existing = loadedFonts.get(font.id);
  if (existing !== undefined) return existing;

  const task = (async () => {
    if (typeof document === "undefined" || typeof FontFace === "undefined") return;
    // JetBrains Mono is already declared via @font-face in custom.css; still warm both weights.
    if (font.id !== "jetbrains-mono") {
      const prefix = basePrefix();
      await Promise.all(
        font.faces.map(async (face) => {
          const url = `${prefix}/fonts/${face.file}`;
          const fontFace = new FontFace(font.label, `url(${url}) format('woff2')`, {
            style: "normal",
            weight: face.weight,
            unicodeRange: face.unicodeRange,
          });
          const loaded = await fontFace.load();
          document.fonts.add(loaded);
        }),
      );
    }
    await Promise.all([
      document.fonts.load(`400 16px "${font.label}"`, "-> |> () => Привет"),
      document.fonts.load(`700 16px "${font.label}"`, "module Main Привет"),
    ]);
  })().catch((error: unknown) => {
    loadedFonts.delete(font.id);
    throw error;
  });
  loadedFonts.set(font.id, task);
  return task;
};
