// Thin CodeMirror 6 mounting and IDE wiring for the web REPL input (#1030)
// and inline cell editing. Reuses the playground's highlighter (`highlight.ts`)
// and Markdown tooltip renderer (`markdown.ts`) while routing semantic tokens,
// hover, completion, signature help, and multi-line classification to
// `ReplSession` (#1027).

import {
  acceptCompletion,
  autocompletion,
  closeCompletion,
  completionKeymap,
  completionStatus,
  startCompletion,
  type CompletionContext,
  type CompletionResult,
} from "@codemirror/autocomplete";
import { defaultKeymap, history, historyKeymap, temporarilySetTabFocusMode } from "@codemirror/commands";
import { Annotation, EditorState, RangeSetBuilder, StateEffect, StateField, type Extension, type Range } from "@codemirror/state";
import {
  Decoration,
  type DecorationSet,
  EditorView,
  type PluginValue,
  ViewPlugin,
  type ViewUpdate,
  WidgetType,
  hoverTooltip,
  keymap,
  tooltips,
} from "@codemirror/view";

import { highlight } from "../playground/highlight.ts";
import type { Signature } from "../playground/ide-worker.ts";
import { renderMarkdown } from "../playground/markdown.ts";
import {
  filterWebReplCompletions,
  isWebReplCommand,
  scanReplCommandPrefix,
  type RawCompletionItem,
} from "./commands.ts";
import type { ReplSessionHost } from "./session-host.ts";

interface TokenSpan {
  readonly from: number;
  readonly to: number;
  readonly type: string;
}

interface TokensPayload {
  readonly types: ReadonlyArray<string>;
  readonly tokens: ReadonlyArray<TokenSpan>;
}

interface HoverPayload {
  readonly text: string;
  readonly from: number;
  readonly to: number;
}

export interface ReplEditorCallbacks {
  readonly onChange: () => void;
  readonly onSubmit: () => void;
  readonly onHistoryUp: () => void;
  readonly onHistoryDown: () => void;
  readonly onInterrupt: () => void;
}

export interface ReplCellEditorCallbacks {
  readonly onChange: () => void;
  readonly onSubmit: () => void;
  readonly onCancel: () => void;
}

export interface ReplEditor {
  view: EditorView;
  setText(text: string): void;
  useGuestInput(guest: boolean): void;
}

export interface ReplCellEditor {
  view: EditorView;
  setText(text: string): void;
}

const external = Annotation.define<boolean>();
const lexMarks = new Map<string, Decoration>();
const semMarks = new Map<string, Decoration>();

const semanticMark = (kind: string): Decoration => {
  let found = semMarks.get(kind);
  if (found === undefined) {
    found = Decoration.mark({ class: `fp-ide-token fp-ide-${kind}` });
    semMarks.set(kind, found);
  }
  return found;
};

const markFor = (className: string): Decoration => {
  let mark = lexMarks.get(className);
  if (mark === undefined) {
    mark = Decoration.mark({ class: className });
    lexMarks.set(className, mark);
  }
  return mark;
};

const paintLexical = (text: string): DecorationSet => {
  const builder = new RangeSetBuilder<Decoration>();
  const scan = scanReplCommandPrefix(text);
  for (const span of scan.spans) {
    if (span.className !== "" && span.to > span.from) {
      builder.add(span.from, span.to, markFor(span.className));
    }
  }
  let at = scan.restStart;
  if (scan.rest.length > 0) {
    try {
      for (const token of highlight(scan.rest, "flick")) {
        const end = at + token.text.length;
        if (token.class_name !== "") {
          builder.add(at, end, markFor(token.class_name));
        }
        at = end;
      }
    } catch {
      // Lexical highlighting is optional; semantic tokens still decorate the input.
    }
  }
  return builder.finish();
};

class LexColors {
  decorations: DecorationSet;
  constructor(view: EditorView) {
    this.decorations = paintLexical(view.state.doc.toString());
  }
  update(update: ViewUpdate): void {
    if (update.docChanged) this.decorations = paintLexical(update.state.doc.toString());
  }
}

const lexColors = ViewPlugin.fromClass(LexColors, { decorations: (p) => p.decorations });

class SignatureLabel extends WidgetType {
  readonly help: Signature;
  constructor(help: Signature) {
    super();
    this.help = help;
  }
  eq(other: SignatureLabel): boolean {
    return other.help.label === this.help.label && other.help.active === this.help.active;
  }
  toDOM(): HTMLElement {
    const span = document.createElement("span");
    span.className = "fp-ide-signature";
    const { label, params, active } = this.help;
    const range = params[active];
    if (range === undefined) {
      span.textContent = label;
    } else {
      const current = document.createElement("strong");
      current.textContent = label.slice(range.from, range.to);
      span.append(label.slice(0, range.from), current, label.slice(range.to));
    }
    return span;
  }
  ignoreEvent(): boolean {
    return true;
  }
}

const showTokens = StateEffect.define<{ readonly text: string; readonly tokens: TokensPayload }>();
const showSignature = StateEffect.define<{ readonly text: string; readonly at: number; readonly help: Signature | null }>();

const clamp = (at: number, len: number): number => Math.max(0, Math.min(at, len));

const buildSemanticDecorations = (doc: string, payload: TokensPayload): DecorationSet => {
  const ranges: Array<Range<Decoration>> = [];
  for (const tok of payload.tokens) {
    const from = clamp(tok.from, doc.length);
    const to = clamp(tok.to, doc.length);
    if (to <= from) continue;
    if (tok.type === "command" && !isWebReplCommand(doc.slice(from, to))) continue;
    ranges.push(semanticMark(tok.type).range(from, to));
  }
  return Decoration.set(ranges, true);
};

const semanticField = StateField.define<{ readonly text: string; readonly decorations: DecorationSet }>({
  create: () => ({ text: "", decorations: Decoration.none }),
  update(value, tr) {
    if (tr.docChanged) return { text: "", decorations: Decoration.none };
    let next = value;
    for (const eff of tr.effects) {
      if (eff.is(showTokens) && eff.value.text === tr.state.doc.toString()) {
        next = { text: eff.value.text, decorations: buildSemanticDecorations(eff.value.text, eff.value.tokens) };
      }
    }
    return next;
  },
  provide: (f) => EditorView.decorations.from(f, (v) => v.decorations),
});

const signatureField = StateField.define<DecorationSet>({
  create: () => Decoration.none,
  update(value, tr) {
    if (tr.docChanged || tr.selection) return Decoration.none;
    let next = value;
    for (const eff of tr.effects) {
      if (eff.is(showSignature)) {
        const { text, at, help } = eff.value;
        next = text !== tr.state.doc.toString() || help === null
          ? Decoration.none
          : Decoration.set([
              Decoration.widget({ widget: new SignatureLabel(help), side: 1 }).range(
                tr.state.doc.lineAt(at).to,
              ),
            ]);
      }
    }
    return next;
  },
  provide: (f) => EditorView.decorations.from(f),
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
  command: "keyword",
  option: "keyword",
};

const WORD_OR_CMD = /(?::[\p{L}\p{N}_!?-]*|--[\p{L}\p{N}_-]*|[\p{L}\p{N}_']+)/u;
const VALID_FOR = /^(?::[\p{L}\p{N}_!?-]*|--[\p{L}\p{N}_-]*|[\p{L}\p{N}_']*)$/u;

const createIdeExtensions = (
  host: ReplSessionHost,
  isDisabled: () => boolean,
): ReadonlyArray<Extension> => {
  const replHover = hoverTooltip(async (view, at) => {
    const doc = view.state.doc.toString();
    if (doc.trim().length === 0 || isDisabled()) return null;
    const shown = (await host.hover(doc, at).catch(() => null)) as HoverPayload | null;
    if (shown === null || view.state.doc.toString() !== doc || isDisabled()) return null;
    return {
      pos: clamp(shown.from, doc.length),
      end: clamp(shown.to, doc.length),
      above: true,
      create: () => ({ dom: renderMarkdown(shown.text, view.dom.ownerDocument) }),
    };
  });

  const replCompletions = async (context: CompletionContext): Promise<CompletionResult | null> => {
    if (isDisabled()) return null;
    const word = context.matchBefore(WORD_OR_CMD);
    const from = word?.from ?? context.pos;
    const optional = context.state.sliceDoc(Math.max(0, from - 2), from) === ".?";
    const dotted = optional || context.state.sliceDoc(Math.max(0, from - 1), from) === ".";
    if (word === null && !dotted && !context.explicit) return null;
    const doc = context.state.doc.toString();
    const at = optional ? from - 2 : dotted ? from - 1 : from;
    const rawItems = (await host.complete(doc, at, dotted).catch(() => null)) as
      | ReadonlyArray<RawCompletionItem>
      | null;
    if (isDisabled()) return null;
    const items = filterWebReplCompletions(doc, context.pos, rawItems ?? []);
    if (items.length === 0) return null;
    return {
      from,
      options: items.map((it) => ({
        label: it.label,
        type: KINDS[it.kind] ?? "text",
        detail: it.detail ?? undefined,
      })),
      validFor: VALID_FOR,
    };
  };

  class ReplIdePlugin implements PluginValue {
    private timer: number | undefined;
    private generation = 0;
    private destroyed = false;
    readonly view: EditorView;

    constructor(view: EditorView) {
      this.view = view;
      this.schedule();
    }

    update(update: ViewUpdate): void {
      if (update.docChanged || update.selectionSet) this.schedule();
    }

    destroy(): void {
      this.destroyed = true;
      if (this.timer !== undefined) clearTimeout(this.timer);
    }

    private schedule(): void {
      if (this.timer !== undefined) clearTimeout(this.timer);
      this.timer = window.setTimeout(() => {
        this.timer = undefined;
        void this.load();
      }, 90);
    }

    private async load(): Promise<void> {
      const source = this.view.state.doc.toString();
      if (source.trim().length === 0 || isDisabled()) return;
      const at = this.view.state.selection.main.head;
      const gen = ++this.generation;
      const [toks, sig] = await Promise.all([
        host.semanticTokens(source).catch(() => null),
        at > 0 && this.view.state.selection.main.empty
          ? host.signatureHelp(source, at).catch(() => null)
          : Promise.resolve(null),
      ]);
      if (
        this.destroyed ||
        gen !== this.generation ||
        this.view.state.doc.toString() !== source ||
        this.view.state.selection.main.head !== at
      ) return;
      if (toks !== null) {
        this.view.dispatch({ effects: showTokens.of({ text: source, tokens: toks as TokensPayload }) });
      }
      this.view.dispatch({
        effects: showSignature.of({ text: source, at, help: sig as Signature | null }),
      });
    }
  }

  return [
    history(),
    lexColors,
    semanticField,
    signatureField,
    replHover,
    ViewPlugin.fromClass(ReplIdePlugin),
    EditorView.lineWrapping,
    tooltips({ position: "fixed" }),
    autocompletion({ override: [replCompletions], interactionDelay: 0, defaultKeymap: false }),
  ];
};

const insertNewline = (view: EditorView): boolean => {
  const pos = view.state.selection.main.head;
  view.dispatch({ changes: { from: pos, to: pos, insert: "\n" }, selection: { anchor: pos + 1 } });
  return true;
};

const handleTab = (view: EditorView): boolean => {
  if (completionStatus(view.state) === "active") {
    return acceptCompletion(view) || true;
  }
  if (view.state.doc.length === 0) return false;
  return startCompletion(view);
};

/** Creates the CodeMirror 6 input editor wired to `host` (`ReplSession`). */
export const createReplEditor = (
  parent: HTMLElement,
  initialText: string,
  label: string,
  host: ReplSessionHost,
  callbacks: ReplEditorCallbacks,
): ReplEditor => {
  let privateInput: EditorState | undefined;
  let session = 0;

  const handleEnter = (view: EditorView): boolean => {
    if (completionStatus(view.state) === "active") {
      // If the suggestion is already typed, Enter still submits the phrase.
      // Whether the worker returned its completions in time must not change that.
      const before = view.state.doc;
      if (!acceptCompletion(view) || !before.eq(view.state.doc)) return true;
    }
    const text = view.state.doc.toString();
    const trimmed = text.trim();
    if (trimmed.length === 0) return true;
    if (trimmed.startsWith(":")) {
      callbacks.onSubmit();
      return true;
    }
    const submittedSession = session;
    const stillCurrent = () => view.state.doc.toString() === text && submittedSession === session;
    void host
      .classify(text)
      .then((res) => {
        if (!stillCurrent()) return;
        if (res.status === "incomplete") {
          const pos = view.state.selection.main.head;
          const insert = `\n${res.indent}`;
          view.dispatch({
            changes: { from: pos, to: pos, insert },
            selection: { anchor: pos + insert.length },
          });
        } else {
          callbacks.onSubmit();
        }
      })
      .catch(() => { if (stillCurrent()) callbacks.onSubmit(); });
    return true;
  };

  const handleEscape = (view: EditorView): boolean => {
    if (completionStatus(view.state) === "active") {
      return closeCompletion(view);
    }
    const stopBtn = document.getElementById("fr-stop-btn");
    if (stopBtn instanceof HTMLButtonElement && !stopBtn.disabled) {
      callbacks.onInterrupt();
      return true;
    }
    return temporarilySetTabFocusMode(view);
  };

  const handleUp = (view: EditorView): boolean => {
    if (completionStatus(view.state) === "active") return false;
    const head = view.state.selection.main.head;
    if (view.state.doc.lineAt(head).number !== 1) return false;
    callbacks.onHistoryUp();
    return true;
  };

  const handleDown = (view: EditorView): boolean => {
    if (completionStatus(view.state) === "active") return false;
    const head = view.state.selection.main.head;
    if (view.state.doc.lineAt(head).number !== view.state.doc.lines) return false;
    callbacks.onHistoryDown();
    return true;
  };

  const handleCtrlC = (view: EditorView): boolean => {
    if (!view.state.selection.main.empty) return false;
    callbacks.onInterrupt();
    return true;
  };

  const ideExtensions = createIdeExtensions(host, () => privateInput !== undefined);

  const makeState = (doc: string) => EditorState.create({
    doc,
    extensions: [
      ...ideExtensions,
      keymap.of([
        { key: "Enter", run: handleEnter },
        { key: "Shift-Enter", run: insertNewline },
        { key: "Tab", run: handleTab },
        { key: "Escape", run: handleEscape },
        { key: "ArrowUp", run: handleUp },
        { key: "ArrowDown", run: handleDown },
        { key: "Ctrl-c", run: handleCtrlC },
        ...completionKeymap,
        ...defaultKeymap,
        ...historyKeymap,
      ]),
      EditorView.contentAttributes.of({
        "aria-label": label,
        "aria-describedby": "fr-prompt-hint",
        autocapitalize: "off",
        autocorrect: "off",
        spellcheck: "false",
      }),
      EditorView.updateListener.of((update) => {
        if (update.docChanged && !update.transactions.some((t) => t.annotation(external) === true)) {
          callbacks.onChange();
        }
      }),
    ],
  });
  const view = new EditorView({ parent, state: makeState(initialText) });
  return {
    view,
    setText: (text) => replaceReplEditorText(view, text),
    useGuestInput(guest) {
      if (guest && !privateInput) {
        privateInput = view.state;
        session++;
        view.setState(makeState(""));
      } else if (!guest && privateInput) {
        const restored = privateInput;
        privateInput = undefined;
        session++;
        view.setState(restored);
      }
    },
  };
};

/** Creates an inline CodeMirror 6 editor for editing and re-running an earlier REPL cell. */
export const createCellEditor = (
  parent: HTMLElement,
  initialText: string,
  label: string,
  host: ReplSessionHost,
  callbacks: ReplCellEditorCallbacks,
): ReplCellEditor => {
  const handleModEnter = (view: EditorView): boolean => {
    if (view.state.doc.toString().trim().length === 0) return true;
    callbacks.onSubmit();
    return true;
  };

  const handleCellEnter = (view: EditorView): boolean => {
    if (completionStatus(view.state) === "active") {
      return acceptCompletion(view) || true;
    }
    // Keep normal Enter newlines when editing multi-line cells; Mod+Enter or the Run button submits.
    if (view.state.doc.lines > 1) return false;
    const text = view.state.doc.toString();
    const trimmed = text.trim();
    if (trimmed.length === 0) return true;
    if (trimmed.startsWith(":")) {
      callbacks.onSubmit();
      return true;
    }
    const stillCurrent = () => view.state.doc.toString() === text;
    void host
      .classify(text)
      .then((res) => {
        if (!stillCurrent()) return;
        if (res.status === "incomplete") {
          const pos = view.state.selection.main.head;
          const insert = `\n${res.indent}`;
          view.dispatch({
            changes: { from: pos, to: pos, insert },
            selection: { anchor: pos + insert.length },
          });
        } else {
          callbacks.onSubmit();
        }
      })
      .catch(() => { if (stillCurrent()) callbacks.onSubmit(); });
    return true;
  };

  const handleCellEscape = (view: EditorView): boolean => {
    if (completionStatus(view.state) === "active") {
      return closeCompletion(view);
    }
    callbacks.onCancel();
    return true;
  };

  const view = new EditorView({
    parent,
    state: EditorState.create({
      doc: initialText,
      selection: { anchor: initialText.length },
      extensions: [
        ...createIdeExtensions(host, () => false),
        keymap.of([
          { key: "Mod-Enter", run: handleModEnter },
          { key: "Ctrl-Enter", run: handleModEnter },
          { key: "Enter", run: handleCellEnter },
          { key: "Shift-Enter", run: insertNewline },
          { key: "Tab", run: handleTab },
          { key: "Escape", run: handleCellEscape },
          ...completionKeymap,
          ...defaultKeymap,
          ...historyKeymap,
        ]),
        EditorView.contentAttributes.of({
          "aria-label": label,
          autocapitalize: "off",
          autocorrect: "off",
          spellcheck: "false",
        }),
        EditorView.updateListener.of((update) => {
          if (update.docChanged && !update.transactions.some((t) => t.annotation(external) === true)) {
            callbacks.onChange();
          }
        }),
      ],
    }),
  });

  return {
    view,
    setText: (text) => replaceReplEditorText(view, text),
  };
};

/** Creates the source pane's module editor: Enter breaks lines, `Mod-S` saves. */
export const createSourceEditor = (
  parent: HTMLElement,
  initialText: string,
  label: string,
  onSave: () => void,
): ReplCellEditor => {
  const save = (): boolean => {
    onSave();
    return true;
  };
  const view = new EditorView({
    parent,
    state: EditorState.create({
      doc: initialText,
      extensions: [
        history(),
        lexColors,
        EditorView.lineWrapping,
        keymap.of([{ key: "Mod-s", run: save, preventDefault: true }, ...defaultKeymap, ...historyKeymap]),
        EditorView.contentAttributes.of({
          "aria-label": label,
          autocapitalize: "off",
          autocorrect: "off",
          spellcheck: "false",
        }),
      ],
    }),
  });
  return { view, setText: (text) => replaceReplEditorText(view, text) };
};

const replaceReplEditorText = (view: EditorView, text: string): void => {
  if (view.state.doc.toString() === text) return;
  view.dispatch({
    changes: { from: 0, to: view.state.doc.length, insert: text },
    selection: { anchor: text.length },
    annotations: external.of(true),
  });
};
