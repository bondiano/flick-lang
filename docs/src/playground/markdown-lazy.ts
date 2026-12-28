// Lazy loader for `markdownToUi` so `mdast-util-from-markdown` stays out of
// eager page chunks and static `Playground.fl` bundle budgets.
import { loadHighlighting } from "./highlight.ts";

export interface Markup<Ui> {
  tag: (name: string) => (attrs: ReadonlyArray<readonly [string, string]>) => (children: ReadonlyArray<Ui>) => Ui;
  text: (value: string) => Ui;
}

let cachedRenderer: typeof import("./markdown.ts").markdownToUi | undefined;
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
export const renderMarkdownUi = <Ui>(markup: Markup<Ui>, markdown: string): Ui =>
  cachedRenderer !== undefined
    ? cachedRenderer(markup, markdown)
    : markup.tag("pre")([["class", "fp-hover"]])([markup.text(markdown)]);
