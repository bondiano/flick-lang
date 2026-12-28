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
