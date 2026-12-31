// The foreign surface of the editor: Flick owns the source, CodeMirror shows and edits it.
import type { EditorView } from "@codemirror/view";

import type { Diagnostic } from "./compiler.worker.ts";
import { notify } from "./dom.ts";
import { loadHighlighting } from "./highlight.ts";

let editor: typeof import("./codemirror.ts") | undefined;
let view: EditorView | undefined;

/** Loads CodeMirror and the highlighter; the native field stays when this fails. */
export const loadEditor = async (): Promise<void> => {
  // the playground reports a highlighter that does not load; the editor works without it
  const [loaded] = await Promise.all([import("./codemirror.ts"), loadHighlighting().catch(() => undefined)]);
  editor = loaded;
};

/** Opens CodeMirror on `text` in `#fp-cm`; each edit clicks the hidden `#fp-edit`. A text that is not `writable` is only read. */
export const mountEditor = (text: string, label: string, writable: boolean): void => {
  const parent = document.getElementById("fp-cm");
  if (parent === null || editor === undefined) throw new Error("The editor has not loaded");
  view?.destroy();
  view = editor.create(parent, text, label, "fp-source-hint", () => notify("fp-edit"), !writable, (source, at) => moved?.(source, at));
};

export const editorText = (): string => view?.state.doc.toString() ?? "";

export const setEditorText = (text: string): void => {
  if (view !== undefined) editor?.replace(view, text);
  else {
    const field = document.querySelector<HTMLTextAreaElement>("#flick-playground textarea");
    if (field !== null) field.value = text;
  }
};

export const markDiagnostics = (source: string, diagnostics: ReadonlyArray<Diagnostic>): void => {
  if (view !== undefined) editor?.mark(view, source, diagnostics);
};

/** Marks a range of `source`, when the editor still has it, and leaves the focus where it is. */
export const showRange = (source: string, start: number, end: number): void => {
  if (view !== undefined && view.state.doc.toString() === source) editor?.point(view, start, end);
};

/** The selected range belongs to the source used by the compiler. */
export const selectRange = (source: string, start: number, end: number): void => {
  if (view !== undefined) {
    if (view.state.doc.toString() !== source) return;
    view.dispatch({ selection: { anchor: start, head: end }, scrollIntoView: true });
    view.focus();
  } else {
    const field = document.querySelector<HTMLTextAreaElement>("#flick-playground textarea");
    if (field?.value !== source) return;
    field.focus();
    field.setSelectionRange(start, end);
  }
};

let moved: ((source: string, at: number) => void) | undefined;

/** Tells `listener` where the cursor of CodeMirror goes in the text. */
export const onCursor = (listener: (source: string, at: number) => void): void => {
  moved = listener;
};

/** Focuses the editor; false when it is not open. */
export const focusEditor = (): boolean => {
  const target = view ?? document.querySelector<HTMLTextAreaElement>("#flick-playground .fp-source textarea");
  target?.focus();
  return target != null;
};

/** Prompts CodeMirror's IDE plugin to refresh semantic tokens after switching compilers. */
export const refreshEditorIde = (): void => {
  if (view !== undefined) editor?.refreshIde(view);
};
