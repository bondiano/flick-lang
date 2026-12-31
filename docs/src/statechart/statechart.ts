// Mounts the statechart view in an element of a page: the playground's result
// panel or a panel of an editor.
import { run } from "@flick-lang/runtime/rt/runner/browser";

import { Host, type Reveal } from "./host.ts";
import { mount } from "./Statechart.fl";
import "./statechart.css";

export type { Host, Place, Problem, Reveal } from "./host.ts";

/** `root` needs an id. */
export const openStatechart = (root: HTMLElement, russian: boolean, reveal: Reveal): Host => {
  const host = new Host(root, reveal);
  void run(mount, { id: root.id, ru: russian, host });
  return host;
};
