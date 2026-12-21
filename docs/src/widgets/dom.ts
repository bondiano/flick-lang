import { element, uiText, type Ui } from "@flick-lang/runtime/ui/react/nodes";

/** Host attributes `Ui.Host` does not type (`title`, `popoverTarget`, …): Flick retains the node's state and event handlers. */
export const attributes = (pairs: ReadonlyArray<readonly [string, string]>, node: Ui): Ui => {
  if (node.kind !== "element") throw new TypeError("Host attributes require a direct Ui element");
  return Object.freeze({ ...node, attrs: Object.freeze({ ...node.attrs, ...Object.fromEntries(pairs) }) });
};

/** Semantic inline `<code>` element for backticked identifiers in diagnostics and UI copy. */
export const inlineCode = (className: string, value: string): Ui =>
  element("code", className.length > 0 ? { className } : {}, {}, [uiText(value)]);

/** Shows the selected language panel (`flick`, `js`, or `go`) inside a `.flick-code-example` wrapper. */
export const selectCodePanel = (blockId: string, panel: string): void => {
  const block = document.getElementById(blockId);
  if (!block) return;
  block.querySelectorAll<HTMLElement>(":scope > .flick-code-panel").forEach((el) => {
    el.hidden = el.dataset.panel !== panel;
  });
};

/** Scrolls a mounted Lishp REPL log container to its newest entry on the next paint. */
export const scrollLogToBottom = (rootId: string): void => {
  requestAnimationFrame(() => {
    const log = document.getElementById(rootId)?.querySelector<HTMLElement>(".lishp-repl-log");
    if (log) log.scrollTop = log.scrollHeight;
  });
};
