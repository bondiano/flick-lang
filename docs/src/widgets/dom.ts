import type { Ui } from "@flick-lang/runtime/ui/react/nodes";

/** Host attributes `Ui.Host` does not type (`title`, `popoverTarget`, …): Flick retains the node's state and event handlers. */
export const attributes = (pairs: ReadonlyArray<readonly [string, string]>, node: Ui): Ui => {
  if (node.kind !== "element") throw new TypeError("Host attributes require a direct Ui element");
  return Object.freeze({ ...node, attrs: Object.freeze({ ...node.attrs, ...Object.fromEntries(pairs) }) });
};

/** Shows the selected language panel (`flick`, `js`, or `go`) inside a `.flick-code-example` wrapper. */
export const selectCodePanel = (blockId: string, panel: string): void => {
  const block = document.getElementById(blockId);
  if (!block) return;
  block.querySelectorAll<HTMLElement>(":scope > .flick-code-panel").forEach((element) => {
    element.hidden = element.dataset.panel !== panel;
  });
};
