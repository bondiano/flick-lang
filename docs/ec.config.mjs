import { readFileSync } from "node:fs";
import path from "node:path";

import { repoRoot, sharedExamplesCompiler } from "./examples-compiler.mjs";
import { flickExamplesPlugin } from "./expressive-examples.mjs";
import { flickDark, flickLight } from "./src/styles/code-themes.mjs";

/** The TextMate grammars of the VS Code extension highlight `flick` and `fln` blocks. */
const grammar = JSON.parse(
  readFileSync(path.join(repoRoot, "editors/vscode/syntaxes/flick.tmLanguage.json"), "utf8"),
);
const flnGrammar = JSON.parse(
  readFileSync(path.join(repoRoot, "editors/vscode/syntaxes/fln.tmLanguage.json"), "utf8"),
);

export default {
  plugins: [flickExamplesPlugin(sharedExamplesCompiler())],
  themes: [flickDark, flickLight],
  useStarlightUiThemeColors: false,
  frames: { showCopyToClipboardButton: false },
  shiki: {
    langs: [
      { ...grammar, name: "flick" },
      { ...flnGrammar, name: "fln" },
    ],
  },
  styleOverrides: {
    borderRadius: "0",
    borderColor: "var(--sl-color-hairline)",
    codeFontFamily: "var(--sl-font-mono)",
    uiFontFamily: "var(--sl-font)",
    codeLineHeight: "1.6",
    frames: { frameBoxShadowCssValue: "none" },
  },
};
