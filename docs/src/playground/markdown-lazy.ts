// Lazy loader for `markdownToUi` so `mdast-util-from-markdown` stays out of
// eager page chunks and static `Playground.fl` bundle budgets.
import { uiPre, uiText, type Ui } from "@flick-lang/runtime/ui/react/nodes";
import { loadHighlighting } from "./highlight.ts";

let cachedRenderer: ((markdown: string) => Ui) | undefined;
let pendingLoad: Promise<void> | undefined;

/** Dynamically loads `markdownToUi` and Shiki syntax highlighting before rendering Markdown. */
export const ensureMarkdownRenderer = (): Promise<void> => {
  pendingLoad ??= Promise.all([
    import("./markdown.ts").then((mod) => {
      cachedRenderer = mod.markdownToUi;
    }),
    loadHighlighting().catch(() => undefined),
  ]).then(() => undefined);
  return pendingLoad;
};

/** Renders `markdown` to a Flick `Ui` tree once loaded, or falls back to plain `<pre>`. */
export const renderMarkdownUi = (markdown: string): Ui =>
  cachedRenderer !== undefined ? cachedRenderer(markdown) : uiPre({ class_name: "fp-hover" }, [uiText(markdown)]);
