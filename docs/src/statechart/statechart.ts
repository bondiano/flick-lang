// Mounts the statechart view in an element of a page: the playground's result
// panel or a panel of an editor.
import { run } from "@flick-lang/runtime/rt/runner/browser";

import { Host, type AskProgram, type Reveal, type Simulate } from "./host.ts";
import { mount } from "./Statechart.fl";
import "./statechart.css";

export { textOf } from "./host.ts";
export type { AskProgram, Host, Place, Problem, Reveal, Simulate } from "./host.ts";

/** `root` needs an id. */
export const openStatechart = (root: HTMLElement, russian: boolean, reveal: Reveal, simulate: Simulate, askProgram: AskProgram): Host => {
  const host = new Host(root, reveal, simulate, askProgram);
  void run(mount, { id: root.id, ru: russian, host });
  return host;
};
