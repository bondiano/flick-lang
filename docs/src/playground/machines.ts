// The statechart of the module in the editor, beside the compiler and the
// editor. The view itself and what it shows are in Flick.
import type { AskProgram, Host, Place } from "../statechart/statechart.ts";
import type { Diagnostic } from "./compiler.worker.ts";
import { machines, simulate } from "./compiler.ts";
import { controlled } from "./control.ts";
import { onCursor, showRange } from "./editor.ts";

let opening: Promise<Host> | undefined;
/** How many programs the editor has opened: the one it has now is that many. */
let opened = 0;

const view = () => import("../statechart/statechart.ts");

const place = (source: string, offset: number): Place => {
  const before = source.slice(0, offset);
  const start = before.lastIndexOf("\n") + 1;
  return { line: before.split("\n").length - 1, character: offset - start };
};

const offset = (source: string, { line, character }: Place): number =>
  source.split("\n").slice(0, line).reduce((sum, text) => sum + text.length + 1, character);

/** The program lets a page of any site ask, and answers one that has its key. */
const askProgram: AskProgram = async (address, question, signal) => {
  const answer = await fetch(address, {
    method: "POST",
    body: question,
    signal: AbortSignal.any([signal, AbortSignal.timeout(10_000)]),
    // the key goes to this address and to no other
    redirect: "error",
    credentials: "omit",
    referrerPolicy: "no-referrer",
  });
  if (!answer.ok) throw new Error(`HTTP ${answer.status}`);
  const { textOf } = await view();
  return textOf(answer);
};

const open = async (): Promise<Host> => {
  const { openStatechart } = await view();
  const root = document.getElementById("fp-machines");
  if (root === null) throw new Error("The playground has no place for a statechart");
  const host = openStatechart(root, document.documentElement.lang === "ru", (source, start, end) => {
    showRange(source, offset(source, start), offset(source, end));
  }, simulate, askProgram, controlled);
  onCursor((source, at) => host.cursor(source, place(source, at)));
  return host;
};

/** Draws the machines of `source`; until the compiler has read them, the picture before it is marked as old. */
export const drawMachines = async (source: string, diagnostics: ReadonlyArray<Diagnostic>, signal: AbortSignal): Promise<void> => {
  const pending = opening ??= open();
  let host: Host;
  try {
    host = await pending;
  } catch (error) {
    // a later request loads the view again
    if (opening === pending) opening = undefined;
    throw error;
  }
  host.text(String(opened), source);
  host.problems(diagnostics.filter((one) => one.start >= 0).map((one) => ({
    start: place(source, one.start),
    end: place(source, one.end),
    message: one.message,
  })));
  try {
    host.answer(source, await machines(source, signal));
  } catch (error) {
    if (signal.aborted) throw error;
    host.failed(source, error instanceof Error ? error.message : String(error));
  }
};

/** Tells an open view that the editor has another text. */
export const machinesEdited = (source: string): void => {
  const file = String(opened);
  void opening?.then((host) => host.text(file, source), () => undefined);
};

/** The text that comes next is another program, not an edit of this one. */
export const machinesReplaced = (): void => {
  opened += 1;
};
