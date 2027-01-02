// The editor of the playground, a chunk of its own that `editor.ts` loads after the page.
import { autocompletion, completionKeymap, type CompletionContext, type CompletionResult } from "@codemirror/autocomplete";
import { defaultKeymap, history, historyKeymap, indentWithTab } from "@codemirror/commands";
import { type Diagnostic as Mark, lintKeymap, setDiagnostics } from "@codemirror/lint";
import { Annotation, EditorState, RangeSetBuilder, StateEffect, StateField } from "@codemirror/state";
import { Decoration, type DecorationSet, EditorView, hoverTooltip, keymap, lineNumbers, type PluginValue, repositionTooltips, ViewPlugin, type ViewUpdate } from "@codemirror/view";

import { codeActions, complete, definition, hover } from "./compiler.ts";
import { ide, refreshIdeEffect, rewrite } from "./ide.ts";
import type { Diagnostic } from "./compiler.worker.ts";
import { highlight } from "./highlight.ts";
import { renderMarkdown } from "./markdown.ts";

/** A change Flick made itself, which it does not need to hear back about. */
const external = Annotation.define<boolean>();

const marks = new Map<string, Decoration>();

/** The source painted with the classes of the docs' highlighter; plain when it has not loaded. */
const paint = (text: string): DecorationSet => {
  const builder = new RangeSetBuilder<Decoration>();
  let at = 0;
  try {
    // shortcut: the whole module on each edit, a few ms for a playground's size; paint the viewport for long files
    for (const token of highlight(text, "flick")) {
      const end = at + token.text.length;
      if (token.class_name !== "") {
        let mark = marks.get(token.class_name);
        if (mark === undefined) marks.set(token.class_name, (mark = Decoration.mark({ class: token.class_name })));
        builder.add(at, end, mark);
      }
      at = end;
    }
  } catch {
    // the highlighter failed to load; the playground says so beside the editor
  }
  return builder.finish();
};

class Colors {
  decorations: DecorationSet;
  constructor(view: EditorView) {
    this.decorations = paint(view.state.doc.toString());
  }
  update(update: ViewUpdate): void {
    if (update.docChanged) this.decorations = paint(update.state.doc.toString());
  }
}

const colors = ViewPlugin.fromClass(Colors, { decorations: (plugin) => plugin.decorations });

/** A range that another pane shows; the browser paints no selection of an editor without the focus. */
const pointAt = StateEffect.define<{ readonly from: number; readonly to: number }>();
const pointed = StateField.define<DecorationSet>({
  create: () => Decoration.none,
  update: (before, transaction) => {
    const range = transaction.effects.find((effect) => effect.is(pointAt))?.value;
    if (range !== undefined && range.from < range.to) return Decoration.set([Decoration.mark({ class: "fp-pointed" }).range(range.from, range.to)]);
    return transaction.docChanged || transaction.selection !== undefined ? Decoration.none : before;
  },
  provide: (field) => EditorView.decorations.from(field),
});

/** Marks a range and moves the cursor to it, without the focus. */
export const point = (view: EditorView, from: number, to: number): void => {
  view.dispatch({ selection: { anchor: from }, effects: pointAt.of({ from, to }), scrollIntoView: true });
};

interface HoverSession {
  generation: number;
  controller?: AbortController;
  fixes?: AbortController;
  coords?: { readonly x: number; readonly y: number };
}

const hoverSessions = new WeakMap<EditorView, HoverSession>();
const getHoverSession = (view: EditorView): HoverSession => {
  let state = hoverSessions.get(view);
  if (state === undefined) {
    state = { generation: 0 };
    hoverSessions.set(view, state);
  }
  return state;
};

const abortHover = (view: EditorView): void => {
  const state = hoverSessions.get(view);
  if (state === undefined) return;
  state.generation++;
  if (state.controller !== undefined) {
    state.controller.abort();
    state.controller = undefined;
  }
  state.coords = undefined;
};

const showBuiltinDefinition = (view: EditorView, at: number, markdown: string): void => {
  document.querySelector(".fp-ide-definition")?.remove();
  const box = document.createElement("div");
  box.className = "fp-ide-definition";
  Object.assign(box.style, {
    position: "fixed",
    zIndex: "100",
    maxWidth: "36rem",
    maxHeight: "20rem",
    overflow: "auto",
    padding: "0.5em 0.75em",
    border: "1px solid #8886",
    borderRadius: "4px",
    background: "var(--sl-color-bg, #fff)",
    boxShadow: "0 4px 12px #0003",
  } satisfies Partial<CSSStyleDeclaration>);
  box.append(renderMarkdown(markdown, view.dom.ownerDocument));
  const where = view.coordsAtPos(at);
  box.style.left = `${(where?.left ?? 8).toString()}px`;
  box.style.top = `${((where?.bottom ?? 8) + 4).toString()}px`;
  document.body.append(box);
  const close = (event: Event): void => {
    if (event instanceof MouseEvent && box.contains(event.target as Node)) return;
    if (event instanceof KeyboardEvent && event.key !== "Escape") return;
    box.remove();
    window.removeEventListener("pointerdown", close);
    window.removeEventListener("keydown", close);
  };
  window.addEventListener("pointerdown", close);
  window.addEventListener("keydown", close);
};

let definitionGeneration = 0;
let definitionController: AbortController | undefined;

const goToDefinition = async (view: EditorView, at: number): Promise<void> => {
  definitionController?.abort();
  const controller = new AbortController();
  definitionController = controller;
  const generation = ++definitionGeneration;
  const source = view.state.doc.toString();
  const target = await definition(source, at, controller.signal).catch(() => null);
  if (definitionController === controller) definitionController = undefined;
  if (controller.signal.aborted || generation !== definitionGeneration || target === null || view.state.doc.toString() !== source) {
    return;
  }
  document.querySelector(".fp-ide-definition")?.remove();
  if (target.kind === "local") {
    const length = view.state.doc.length;
    const from = Math.max(0, Math.min(target.from, length));
    const to = Math.max(from, Math.min(target.to, length));
    view.dispatch({
      selection: { anchor: from, head: to },
      scrollIntoView: true,
    });
    view.focus();
  } else {
    showBuiltinDefinition(view, at, target.preview);
  }
};

class HoverLifecycle implements PluginValue {
  private readonly onLeave: () => void;
  private readonly onMove: (event: MouseEvent) => void;
  private readonly onKeyDown: (event: KeyboardEvent) => void;

  constructor(private readonly view: EditorView) {
    this.onLeave = () => abortHover(view);
    this.onMove = (event: MouseEvent) => {
      const state = hoverSessions.get(view);
      if (state?.controller === undefined) return;
      if (state.coords === undefined) {
        state.coords = { x: event.clientX, y: event.clientY };
        return;
      }
      if (Math.hypot(event.clientX - state.coords.x, event.clientY - state.coords.y) > 12) {
        abortHover(view);
      }
    };
    this.onKeyDown = (event: KeyboardEvent) => {
      if (event.key === "Escape") abortHover(view);
    };
    view.dom.addEventListener("mouseleave", this.onLeave);
    window.addEventListener("mousemove", this.onMove);
    window.addEventListener("keydown", this.onKeyDown);
  }

  update(update: ViewUpdate): void {
    if (update.docChanged) hoverSessions.get(this.view)?.fixes?.abort();
    if (update.docChanged || update.selectionSet) {
      abortHover(this.view);
    }
  }

  destroy(): void {
    abortHover(this.view);
    hoverSessions.get(this.view)?.fixes?.abort();
    definitionController?.abort();
    document.querySelector(".fp-ide-definition")?.remove();
    this.view.dom.removeEventListener("mouseleave", this.onLeave);
    window.removeEventListener("mousemove", this.onMove);
    window.removeEventListener("keydown", this.onKeyDown);
  }
}

const hoverLifecycle = ViewPlugin.fromClass(HoverLifecycle);

/** The type under the pointer, as the language server shows it. */
const types = hoverTooltip(async (view, at) => {
  const state = getHoverSession(view);
  state.controller?.abort();
  const controller = new AbortController();
  const generation = ++state.generation;
  state.controller = controller;
  const coords = view.coordsAtPos(at);
  state.coords = coords !== null ? { x: coords.left, y: coords.top } : undefined;
  const source = view.state.doc.toString();
  const maxSteps = (globalThis as { __FLICK_HOVER_MAX_STEPS__?: number }).__FLICK_HOVER_MAX_STEPS__;
  const shown = await hover(source, at, controller.signal, maxSteps).catch(() => null);
  if (state.controller === controller) state.controller = undefined;
  if (controller.signal.aborted || generation !== state.generation || shown === null || view.state.doc.toString() !== source) {
    return null;
  }
  return {
    pos: shown.from,
    end: shown.to,
    above: true,
    create: () => ({ dom: renderMarkdown(shown.text, view.dom.ownerDocument) }),
  };
});

const KINDS: Readonly<Record<string, string>> = {
  local: "variable",
  value: "function",
  constructor: "enum",
  type: "type",
  module: "namespace",
  field: "property",
  operation: "method",
  keyword: "keyword",
};

const WORD = /[\p{L}\p{N}_']+/u;

const completions = async (context: CompletionContext): Promise<CompletionResult | null> => {
  const word = context.matchBefore(WORD);
  const from = word?.from ?? context.pos;
  const optional = context.state.sliceDoc(from - 2, from) === ".?";
  const dotted = optional || context.state.sliceDoc(from - 1, from) === ".";
  if (word === null && !dotted && !context.explicit) return null;
  const controller = new AbortController();
  context.addEventListener("abort", () => controller.abort(), { onDocChange: true });
  // as the language server does: the text as written, and after a `.` the dot is the place, so that a step of `.address.` reads its record
  const at = optional ? from - 2 : dotted ? from - 1 : from;
  const items = await complete(context.state.doc.toString(), at, dotted, controller.signal).catch(() => null);
  if (items === null || items.length === 0) return null;
  return {
    from,
    options: items.map((item) => ({ label: item.label, type: KINDS[item.kind], detail: item.detail ?? undefined })),
    validFor: /^[\p{L}\p{N}_']*$/u,
  };
};

const SEVERITIES: Readonly<Record<string, Mark["severity"]>> = { error: "error", warning: "warning" };

/** CodeMirror in `parent` over `text`; `changed` hears of each edit the reader makes. */
const pressCheckOrRun = (): boolean => {
  const button = document.getElementById("fp-check") ?? document.getElementById("fp-run");
  if (!(button instanceof HTMLButtonElement) || button.disabled) return false;
  button.click();
  return true;
};

export const create = (parent: HTMLElement, text: string, label: string, describedBy: string, changed: () => void, readOnly = false, moved?: (source: string, at: number) => void): EditorView =>
  new EditorView({
    parent,
    state: EditorState.create({
      doc: text,
      extensions: [
        EditorState.readOnly.of(readOnly),
        lineNumbers(),
        history(),
        colors,
        pointed,
        hoverLifecycle,
        types,
        ide(),
        autocompletion({ override: [completions] }),
        EditorView.domEventHandlers({
          mousedown: (event, view) => {
            if ((event.metaKey || event.ctrlKey) && event.button === 0) {
              const pos = view.posAtCoords({ x: event.clientX, y: event.clientY });
              if (pos !== null) {
                event.preventDefault();
                void goToDefinition(view, pos);
                return true;
              }
            }
            return false;
          },
        }),
        // Ctrl+Enter checks an exercise's answer, or runs the program; F12 jumps to definition
        keymap.of([
          { key: "Mod-Enter", run: pressCheckOrRun },
          {
            key: "F12",
            run: (view) => {
              void goToDefinition(view, view.state.selection.main.head);
              return true;
            },
          },
          ...completionKeymap,
          ...lintKeymap,
          ...defaultKeymap,
          ...historyKeymap,
          indentWithTab,
        ]),
        EditorView.contentAttributes.of({
          "aria-label": label,
          "aria-describedby": describedBy,
          autocapitalize: "off",
          autocorrect: "off",
          spellcheck: "false",
        }),
        EditorView.updateListener.of((update) => {
          if (update.docChanged && !update.transactions.some((t) => t.annotation(external) === true)) changed();
          if (update.selectionSet) moved?.(update.state.doc.toString(), update.state.selection.main.head);
        }),
      ],
    }),
  });

/** Puts `text` in place of the whole source, as one step of the history. */
export const replace = (view: EditorView, text: string): void => {
  if (view.state.doc.toString() === text) return;
  view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: text }, annotations: external.of(true) });
};

const diagnosticButton = (message: HTMLElement, label: string, apply: () => void): HTMLButtonElement => {
  const button = message.ownerDocument.createElement("button");
  button.type = "button";
  button.className = "cm-diagnosticAction";
  button.textContent = label;
  button.addEventListener("mousedown", (event) => event.preventDefault());
  button.addEventListener("click", apply);
  message.append(button);
  return button;
};

/** Ask for checked rewrites only when the reader opens the diagnostic. */
const addQuickFixes = async (message: HTMLElement, view: EditorView, source: string, d: Diagnostic, signal: AbortSignal): Promise<void> => {
  if (d.code === "FLICK-R021") {
    const picker = message.ownerDocument.querySelector<HTMLButtonElement>(".fp-packages-button");
    if (picker?.title) {
      diagnosticButton(message, picker.title, () => {
        if (signal.aborted) return;
        picker.focus();
        picker.click();
      });
    }
    return;
  }
  const actions = await codeActions(source, d.start, d.start, signal).catch(() => null);
  if (signal.aborted || !message.isConnected) return;
  if (actions === null) {
    const label = view.dom.parentElement?.dataset.retryFixes;
    if (!label) return;
    const retry = diagnosticButton(message, label, () => {
      retry.remove();
      if (!signal.aborted) void addQuickFixes(message, view, source, d, signal);
    });
    repositionTooltips(view);
    return;
  }
  for (const action of actions) {
    // The cursor can also offer unrelated refactorings and fixes for an enclosing expression.
    if (action.kind !== "quickfix" || !action.edits.some((edit) => edit.from === d.start && edit.to === d.end)) continue;
    diagnosticButton(message, action.title, () => {
      if (!signal.aborted) rewrite(view, source, action);
    });
  }
  repositionTooltips(view);
};

/** Underlines the `diagnostics` of `source` with their fixes, unless the text has moved on since. */
export const mark = (view: EditorView, source: string, diagnostics: ReadonlyArray<Diagnostic>): void => {
  if (view.state.doc.toString() !== source) return;
  const session = getHoverSession(view);
  session.fixes?.abort();
  session.fixes = new AbortController();
  const { signal } = session.fixes;
  const length = view.state.doc.length;
  const shown = diagnostics
    .filter((d) => d.start >= 0)
    .map((d): Mark => ({
      from: Math.min(d.start, length),
      to: Math.min(Math.max(d.end, d.start), length),
      severity: SEVERITIES[d.severity] ?? "info",
      source: d.code,
      message: d.message,
      renderMessage: (view) => {
        const current = !signal.aborted && view.state.doc.toString() === source;
        const lines = [d.message];
        if (current) lines.push(...d.related.map((note) => `${note.at} — ${note.message}`), ...d.hints);
        const message = renderMarkdown(lines.join("\n\n"), view.dom.ownerDocument);
        if (current && d.hints.length > 0) void addQuickFixes(message, view, source, d, signal);
        return message;
      },
      actions: d.fixes.map((fix) => ({
        name: fix.message,
        // a fix's offsets are those of `source`, the text it was found in
        apply: (view: EditorView) => {
          if (signal.aborted || view.state.doc.toString() !== source) return;
          view.dispatch({ changes: fix.edits.map((edit) => ({ from: edit.start, to: edit.end, insert: edit.insert })) });
          view.focus();
        },
      })),
    }));
  view.dispatch(setDiagnostics(view.state, shown));
};

/** Re-requests semantic tokens and clears stale lints after a compiler switch. */
export const refreshIde = (view: EditorView): void => {
  hoverSessions.get(view)?.fixes?.abort();
  view.dispatch({ effects: refreshIdeEffect.of(null) });
};
