// Thin TypeScript bridge connecting Flick (`Bridge.fl`) to `ReplSessionHost`
// (`vm.worker.ts` + `js.worker.ts`) and CodeMirror (`editor.ts`).
// All console state, cell history, folding state, `:help`, `:bc` inspector
// controls, and view rendering live in Flick (`docs/src/repl/*.fl`).

import type { ReplCellEditor, ReplEditor } from "./editor.ts";

import { highlight, loadHighlighting } from "../playground/highlight.ts";
import { ensureMarkdownRenderer, renderMarkdownUi } from "../playground/markdown-lazy.ts";
import { scanReplCommandPrefix } from "./commands.ts";
import { buildValueDisplay, toDiagnosticViews, type DiagnosticView } from "./excerpt.ts";
import type {
  BytecodeResult,
  DocLink,
  DocSectionPayload,
  InspectCommand,
  MeasureResult,
  ReloadSourceResult,
  ReplBackend,
  ReplEvalOutcome,
  SaveSourceResult,
} from "./protocol.ts";
import { ReplSessionHost, type SourcePaneText } from "./session-host.ts";
import {
  SHARE_PARAM,
  SOURCE_MODULE,
  buildReplShareUrl,
  decodeReplShareHash,
  extractLetBangBinders,
  isLetBangPhrase,
  mentionsAnyIdentifier,
} from "./share.ts";
import type { StoredAutosaveCell } from "./storage.ts";

export { renderMarkdownUi as renderMarkdown };

export interface FlickDocLink {
  readonly start: number;
  readonly end: number;
  readonly target: string;
  readonly tag: string;
}

export interface FlickDocSection {
  readonly header: string;
  readonly links: ReadonlyArray<FlickDocLink>;
  readonly has_markdown: boolean;
  readonly markdown: string;
}

export interface BcOperandToken {
  readonly tok_kind: string;
  readonly text: string;
  readonly fn_index: number;
}

export interface BcInstrView {
  readonly pc: number;
  readonly pc_label: string;
  readonly opcode: string;
  readonly family: string;
  readonly operands: string;
  readonly tokens: ReadonlyArray<BcOperandToken>;
  readonly fused: string;
  readonly loop_region: boolean;
  readonly perceus: string;
  readonly target_fn: number;
  readonly is_jump_target: boolean;
}

export interface BcFuncView {
  readonly index: number;
  readonly ir_code: number;
  readonly in_phrase: boolean;
  readonly is_entry: boolean;
  readonly is_root: boolean;
  readonly symbol: string;
  readonly params_label: string;
  readonly slots: number;
  readonly native_region: string;
  readonly vm_only_reason: string;
  readonly fused_count: number;
  readonly instructions: ReadonlyArray<BcInstrView>;
}

export interface BcGlobalView {
  readonly index: number;
  readonly code: number;
  readonly module_name: string;
  readonly name: string;
  readonly in_phrase: boolean;
}

export interface BcOpView {
  readonly index: number;
  readonly effect_name: string;
  readonly op_name: string;
  readonly console_fallback: boolean;
}

export interface BcStatsView {
  readonly phrase_functions: number;
  readonly session_functions: number;
  readonly folded_session_lines: number;
  readonly phrase_instructions: number;
  readonly total_instructions: number;
  readonly max_slots: number;
  readonly phrase_fused: number;
  readonly total_fused: number;
  readonly fused_compute: number;
  readonly fused_compare_branch: number;
  readonly fused_match: number;
  readonly fused_tail: number;
  readonly fused_cell: number;
  readonly fused_other: number;
  readonly perceus_dups: number;
  readonly perceus_drops: number;
  readonly perceus_reuses: number;
  readonly candidate_functions: number;
  readonly loop_candidate_functions: number;
  readonly vm_only_functions: number;
}

export interface BcView {
  readonly phrase: string;
  readonly phrase_module: string;
  readonly release: boolean;
  readonly bc_scope: string;
  readonly view_mode: string;
  readonly copied: boolean;
  readonly focused_fn: number;
  readonly expression: boolean;
  readonly is_task: boolean;
  readonly signature: string;
  readonly signature_links: ReadonlyArray<FlickDocLink>;
  readonly entry: number;
  readonly root: number;
  readonly stats: BcStatsView;
  readonly functions: ReadonlyArray<BcFuncView>;
  readonly globals: ReadonlyArray<BcGlobalView>;
  readonly tags: ReadonlyArray<string>;
  readonly operations: ReadonlyArray<BcOpView>;
  readonly dictionary_fields: ReadonlyArray<string>;
  readonly loops: ReadonlyArray<string>;
  readonly pools_open: boolean;
  readonly text_phrase: string;
  readonly text_all: string;
}

export interface CellOutputRecord {
  readonly tag: string;
  readonly formatted: string;
  readonly value_text: string;
  readonly display_type: string;
  readonly type_links: ReadonlyArray<FlickDocLink>;
  readonly doc_sections: ReadonlyArray<FlickDocSection>;
  readonly bytecode: BcView;
  readonly foldable: boolean;
  readonly fold_summary: string;
  readonly fold_full: string;
  readonly stdout: string;
  readonly stderr: string;
  readonly message: string;
  readonly diagnostics: ReadonlyArray<DiagnosticView>;
  readonly safe_fix_rewritten: string;
  readonly safe_fix_diff: string;
}

const mapDocLinks = (links: ReadonlyArray<DocLink>): ReadonlyArray<FlickDocLink> =>
  links.map((l) => ({ start: l.from, end: l.to, target: l.target, tag: l.kind }));

const mapDocSections = (sections: ReadonlyArray<DocSectionPayload>): ReadonlyArray<FlickDocSection> =>
  sections.map((s) => ({
    header: s.header,
    links: mapDocLinks(s.links),
    has_markdown: s.markdown !== null && s.markdown.trim().length > 0,
    markdown: s.markdown ?? "",
  }));

const OPERAND_RE =
  /"(?:\\.|[^"\\])*"|<[^>]+>|->\s*\d{4,}|\b(?:else|default)\s*(?:->\s*)?\d{4,}|\bcell\[r\d+\]|\br\d+\b|\bf(\d+)\b|\b(?:g\d+|op#\d+|loop#\d+|[A-Z][A-Za-z0-9_.]*#\d+)\b|-?\b\d+(?:\.\d+)?\b/g;

export const tokenizeOperands = (operands: string): ReadonlyArray<BcOperandToken> => {
  if (operands.length === 0) return [];
  const tokens: Array<BcOperandToken> = [];
  let cursor = 0;
  for (const match of operands.matchAll(OPERAND_RE)) {
    const idx = match.index ?? 0;
    if (idx > cursor) {
      tokens.push({ tok_kind: "plain", text: operands.slice(cursor, idx), fn_index: -1 });
    }
    const raw = match[0];
    const fnGroup = match[1];
    let tokKind = "plain";
    let fnIndex = -1;
    if (raw.startsWith('"')) tokKind = "str";
    else if (raw.startsWith("<")) tokKind = "sym";
    else if (raw.startsWith("->") || raw.startsWith("else") || raw.startsWith("default")) tokKind = "jump";
    else if (fnGroup !== undefined) {
      tokKind = "fn";
      fnIndex = Number(fnGroup);
    } else if (raw.startsWith("r") || raw.startsWith("cell[")) tokKind = "reg";
    else if (/^(?:g\d+|op#\d+|loop#\d+|[A-Z])/.test(raw)) tokKind = "tag";
    else tokKind = "num";
    tokens.push({ tok_kind: tokKind, text: raw, fn_index: fnIndex });
    cursor = idx + raw.length;
  }
  if (cursor < operands.length) {
    tokens.push({ tok_kind: "plain", text: operands.slice(cursor), fn_index: -1 });
  }
  return tokens;
};

const EMPTY_STATS: BcStatsView = {
  phrase_functions: 0,
  session_functions: 0,
  folded_session_lines: 0,
  phrase_instructions: 0,
  total_instructions: 0,
  max_slots: 0,
  phrase_fused: 0,
  total_fused: 0,
  fused_compute: 0,
  fused_compare_branch: 0,
  fused_match: 0,
  fused_tail: 0,
  fused_cell: 0,
  fused_other: 0,
  perceus_dups: 0,
  perceus_drops: 0,
  perceus_reuses: 0,
  candidate_functions: 0,
  loop_candidate_functions: 0,
  vm_only_functions: 0,
};

const EMPTY_BYTECODE: BcView = {
  phrase: "",
  phrase_module: "",
  release: false,
  bc_scope: "phrase",
  view_mode: "inspector",
  copied: false,
  focused_fn: -1,
  expression: false,
  is_task: false,
  signature: "",
  signature_links: [],
  entry: 0,
  root: -1,
  stats: EMPTY_STATS,
  functions: [],
  globals: [],
  tags: [],
  operations: [],
  dictionary_fields: [],
  loops: [],
  pools_open: false,
  text_phrase: "",
  text_all: "",
};

const mapBytecodeResult = (res: BytecodeResult, bcScope: string): BcView => {
  const view = res.view;
  if (view === undefined) return EMPTY_BYTECODE;
  return {
    phrase: res.phrase ?? "",
    phrase_module: view.phrase_module,
    release: res.release ?? false,
    bc_scope: bcScope,
    view_mode: "inspector",
    copied: false,
    focused_fn: -1,
    expression: res.expression ?? false,
    is_task: res.isTask ?? false,
    signature: res.signature ?? "",
    signature_links: mapDocLinks(res.signatureLinks ?? []),
    entry: view.entry,
    root: view.root ?? -1,
    stats: view.stats,
    functions: view.functions.map((fn) => {
      const jumpSet = new Set(fn.jump_targets);
      return {
        index: fn.index,
        ir_code: fn.ir_code,
        in_phrase: fn.in_phrase,
        is_entry: fn.is_entry,
        is_root: fn.is_root,
        symbol: fn.symbol ?? "",
        params_label: fn.params.map((r) => `r${r}`).join(", "),
        slots: fn.slots,
        native_region: fn.native_region,
        vm_only_reason: fn.vm_only_reason ?? "",
        fused_count: fn.fused_count,
        instructions: fn.instructions.map((ins) => ({
          pc: ins.pc,
          pc_label: String(ins.pc).padStart(4, "0"),
          opcode: ins.opcode,
          family: ins.family,
          operands: ins.operands,
          tokens: tokenizeOperands(ins.operands),
          fused: ins.fused ?? "",
          loop_region: ins.loop_region,
          perceus: ins.perceus ?? "",
          target_fn: ins.target_fn ?? -1,
          is_jump_target: jumpSet.has(ins.pc),
        })),
      };
    }),
    globals: view.pools.globals.map((g) => ({
      index: g.index,
      code: g.code,
      module_name: g.module,
      name: g.name,
      in_phrase: g.in_phrase,
    })),
    tags: view.pools.tags,
    operations: view.pools.operations.map((op) => ({
      index: op.index,
      effect_name: op.effect,
      op_name: op.op,
      console_fallback: op.console_fallback,
    })),
    dictionary_fields: view.pools.dictionary_fields,
    loops: view.pools.loops,
    pools_open: false,
    text_phrase: view.text_phrase,
    text_all: view.text_all,
  };
};

interface RawFixPlan {
  readonly rewritten?: string | null | undefined;
  readonly diff?: string | null | undefined;
  readonly report?: string | undefined;
}

type EditorModule = typeof import("./editor.ts");

let host: ReplSessionHost | undefined;
let editor: ReplEditor | undefined;
let cellEditor: ReplCellEditor | undefined;
let cellEditMountSeq = 0;
let sourceEditor: ReplCellEditor | undefined;
let sourceMountSeq = 0;
let editorModulePromise: Promise<EditorModule> | undefined;
let disposeShellBindings: (() => void) | undefined;

const loadEditorModule = (): Promise<EditorModule> => {
  editorModulePromise ??= import("./editor.ts");
  return editorModulePromise;
};
let bufferedStdout = "";
let bufferedStderr = "";

const attachReplShellBindings = (): (() => void) => {
  const root = document.getElementById("flick-repl");
  if (root === null) return () => {};

  const syncViewport = (): void => {
    const vv = window.visualViewport;
    const height = vv !== null ? vv.height : window.innerHeight;
    root.style.setProperty("--fr-vvh", `${Math.round(height)}px`);
    if (height <= 460) {
      root.dataset.compactHeight = "true";
    } else {
      delete root.dataset.compactHeight;
    }
    if (vv !== null && vv.offsetTop > 0) {
      window.scrollTo(0, 0);
    }
  };

  const onKeyDown = (ev: KeyboardEvent): void => {
    if (ev.defaultPrevented) return;
    const stopBtn = document.getElementById("fr-stop-btn");
    if (!(stopBtn instanceof HTMLButtonElement) || stopBtn.disabled) return;
    const isCtrlC = ev.ctrlKey && !ev.metaKey && !ev.altKey && ev.key.toLowerCase() === "c";
    const selectionEmpty = (window.getSelection()?.toString() ?? "") === "";
    if (ev.key === "Escape" || (isCtrlC && selectionEmpty)) {
      ev.preventDefault();
      notify("fr-stop");
    }
  };

  syncViewport();
  const vv = window.visualViewport;
  vv?.addEventListener("resize", syncViewport);
  vv?.addEventListener("scroll", syncViewport);
  window.addEventListener("resize", syncViewport);
  root.addEventListener("keydown", onKeyDown);

  return () => {
    vv?.removeEventListener("resize", syncViewport);
    vv?.removeEventListener("scroll", syncViewport);
    window.removeEventListener("resize", syncViewport);
    root.removeEventListener("keydown", onKeyDown);
  };
};

const notify = (id: string): void => {
  queueMicrotask(() => document.getElementById(id)?.click());
};

const getHost = (): ReplSessionHost => {
  if (host !== undefined) return host;
  host = new ReplSessionHost({
    onStdout: (text) => {
      bufferedStdout += text;
      notify("fr-stream");
    },
    onStderr: (text) => {
      bufferedStderr += text;
      notify("fr-stream");
    },
  });
  return host;
};

const emptyOutput = (overrides: Partial<CellOutputRecord>): CellOutputRecord => ({
  tag: "info",
  formatted: "",
  value_text: "",
  display_type: "",
  type_links: [],
  doc_sections: [],
  bytecode: EMPTY_BYTECODE,
  foldable: false,
  fold_summary: "",
  fold_full: "",
  stdout: "",
  stderr: "",
  message: "",
  diagnostics: [],
  safe_fix_rewritten: "",
  safe_fix_diff: "",
  ...overrides,
});

/** Reads locale configuration written by `Repl.astro`. */
export const configuration = (): { readonly locale: string } => {
  const root = document.getElementById("flick-repl");
  return { locale: root?.dataset.locale ?? "en" };
};

/** Boots the VM + compiler worker so first evaluation and IDE queries are ready. */
export const bootRuntime = async (): Promise<void> => {
  await getHost().ready();
};

let highlightingReady = false;

export interface ReplSyntaxToken {
  readonly text: string;
  readonly class_name: string;
}

const highlightSafe = (source: string): ReadonlyArray<ReplSyntaxToken> => {
  if (!highlightingReady || source.length === 0) return [{ text: source, class_name: "" }];
  try {
    return highlight(source, "flick");
  } catch {
    return [{ text: source, class_name: "" }];
  }
};

/** Highlights a submitted REPL phrase, styling recognized `:cmd` and `--flag` tokens too. */
export const highlightFlick = (source: string): ReadonlyArray<ReplSyntaxToken> => {
  if (source.length === 0) return [];
  const scan = scanReplCommandPrefix(source);
  if (scan.command === null) return highlightSafe(source);
  const out: Array<ReplSyntaxToken> = scan.spans.map((span) => ({
    text: span.text,
    class_name: span.className,
  }));
  if (scan.rest.length > 0) out.push(...highlightSafe(scan.rest));
  return out;
};

/** Highlights Flick value expressions and diagnostic code lines. */
export const highlightValue = (source: string): ReadonlyArray<ReplSyntaxToken> => highlightSafe(source);

export const isHighlightingReady = (): boolean => highlightingReady;

/** Loads CodeMirror + highlighter + Markdown renderer and mounts into `#fr-cm`. */
export const mountConsoleEditor = async (initialText: string, label: string): Promise<void> => {
  const [loaded] = await Promise.all([
    loadEditorModule(),
    loadHighlighting()
      .then(() => {
        highlightingReady = true;
      })
      .catch(() => undefined),
    ensureMarkdownRenderer().catch(() => undefined),
  ]);
  const parent = document.getElementById("fr-cm");
  if (parent === null) throw new Error("REPL CodeMirror host #fr-cm is missing");
  editor?.view.destroy();
  disposeShellBindings?.();
  disposeShellBindings = attachReplShellBindings();
  editor = loaded.createReplEditor(parent, initialText, label, getHost(), {
    onChange: () => notify("fr-edit"),
    onSubmit: () => notify("fr-submit"),
    onHistoryUp: () => notify("fr-hist-up"),
    onHistoryDown: () => notify("fr-hist-down"),
    onInterrupt: () => notify("fr-stop"),
  });
};

const waitForCellEditorHost = (cellId: number, seq: number): Promise<HTMLElement | null> =>
  new Promise((resolve) => {
    const targetId = String(cellId);
    const probe = (attempt: number): void => {
      if (seq !== cellEditMountSeq) {
        resolve(null);
        return;
      }
      const el = document.getElementById("fr-cell-edit-cm");
      if (el instanceof HTMLElement && el.dataset.cellId === targetId) {
        resolve(el);
        return;
      }
      if (attempt >= 12) {
        resolve(null);
        return;
      }
      requestAnimationFrame(() => probe(attempt + 1));
    };
    probe(0);
  });

const focusViewWhenVisible = (view: ReplCellEditor["view"], attempt = 0): void => {
  if (cellEditor?.view !== view) return;
  if (view.dom.offsetParent === null && attempt < 10) {
    requestAnimationFrame(() => focusViewWhenVisible(view, attempt + 1));
    return;
  }
  view.requestMeasure();
  view.focus();
  view.dom.closest(".fr-cell-editing")?.scrollIntoView({ block: "nearest" });
};

/** Mounts an inline CodeMirror 6 editor inside the active cell's `#fr-cell-edit-cm` host. */
export const mountCellEditor = async (
  cellId: number,
  initialText: string,
  label: string,
): Promise<boolean> => {
  const seq = ++cellEditMountSeq;
  cellEditor?.view.destroy();
  cellEditor = undefined;

  const [loaded, parent] = await Promise.all([
    loadEditorModule(),
    waitForCellEditorHost(cellId, seq),
  ]);
  if (seq !== cellEditMountSeq || parent === null) return false;

  parent.parentElement?.classList.add("fr-editor-open");
  parent.replaceChildren();
  const mounted = loaded.createCellEditor(parent, initialText, label, getHost(), {
    onChange: () => notify("fr-cell-edit-sync"),
    onSubmit: () => notify("fr-cell-edit-submit"),
    onCancel: () => notify("fr-cell-edit-cancel"),
  });
  cellEditor = mounted;
  mounted.view.requestMeasure();
  mounted.view.focus();
  focusViewWhenVisible(mounted.view);
  return true;
};

/** Mounts the source pane's editor on `#fr-source-cm` once the pane renders it. */
export const mountSourceEditor = async (text: string, label: string): Promise<boolean> => {
  const seq = ++sourceMountSeq;
  sourceEditor?.view.destroy();
  sourceEditor = undefined;
  const [loaded, parent] = await Promise.all([loadEditorModule(), waitForElement("fr-source-cm", seq)]);
  if (seq !== sourceMountSeq || parent === null) return false;
  parent.replaceChildren();
  sourceEditor = loaded.createSourceEditor(parent, text, label, () => notify("fr-source-save"));
  return true;
};

/** Destroys the source pane's editor, keeping nothing of its text. */
export const unmountSourceEditor = (): void => {
  sourceMountSeq++;
  sourceEditor?.view.destroy();
  sourceEditor = undefined;
};

export const sourceEditorText = (): string => sourceEditor?.view.state.doc.toString() ?? "";

const waitForElement = (id: string, seq: number): Promise<HTMLElement | null> =>
  new Promise((resolve) => {
    const probe = (attempt: number): void => {
      const el = document.getElementById(id);
      if (seq !== sourceMountSeq || el instanceof HTMLElement || attempt >= 12) {
        resolve(seq === sourceMountSeq && el instanceof HTMLElement ? el : null);
        return;
      }
      requestAnimationFrame(() => probe(attempt + 1));
    };
    probe(0);
  });

/**
 * A save of the source pane, as Flick reads it: `incompatible` is the reload
 * report of a refused save that breaks committed phrases, and a full reload
 * gives the `let!` bindings it lost and the phrases that did not replay.
 */
export interface SourceSave {
  readonly ok: boolean;
  readonly revision: number;
  readonly diagnostics: ReadonlyArray<{ severity: string; message: string; line: number; column: number }>;
  readonly incompatible: string;
  readonly lost: ReadonlyArray<string>;
  readonly failed: ReadonlyArray<string>;
}

const sourceSave = (saved: SaveSourceResult, reload?: ReloadSourceResult): SourceSave => ({
  ok: saved.ok,
  revision: saved.revision,
  diagnostics: saved.diagnostics.map((d) => ({
    severity: d.severity,
    message: d.code ? `${d.code}: ${d.message}` : d.message,
    line: d.start[0] + 1,
    column: d.start[1] + 1,
  })),
  incompatible: saved.incompatible ?? "",
  lost: reload?.lostBindings ?? [],
  failed: (reload?.failedPhrases ?? []).map((p) => `<repl:${p.id}> ${p.source}\n  ${p.message}`),
});

export const saveSource = async (text: string): Promise<SourceSave> =>
  sourceSave(await getHost().saveSource(text));

export const reloadSource = async (text: string, locale: string): Promise<SourceSave> => {
  const reloaded = await getHost().reloadSource(text, normalizeLocale(locale));
  return sourceSave(reloaded, reloaded);
};

/** The session's watches calculated at one accepted revision, as Flick reads them. */
export interface WatchRuns {
  readonly revision: number;
  readonly results: ReadonlyArray<{ status: string; value: string; ty: string; message: string }>;
}

export const runWatches = async (exprs: ReadonlyArray<string>): Promise<WatchRuns> => {
  const runs = await getHost().runWatches(exprs);
  return {
    revision: runs.revision,
    results: runs.watches.map((w) =>
      w.status === "current"
        ? { status: w.status, value: w.value, ty: w.type, message: "" }
        : { status: w.status, value: "", ty: "", message: w.message }),
  };
};

/** Destroys the active inline cell CodeMirror instance, if any. */
export const unmountCellEditor = (): void => {
  cellEditMountSeq++;
  cellEditor?.view.destroy();
  cellEditor = undefined;
};

/** Returns the current text of the active inline cell editor (or its fallback textarea). */
export const cellEditorText = (): string => {
  if (cellEditor !== undefined) return cellEditor.view.state.doc.toString();
  const field = document.getElementById("fr-cell-edit-fallback");
  return field instanceof HTMLTextAreaElement ? field.value : "";
};

export const editorText = (): string => {
  if (editor !== undefined) return editor.view.state.doc.toString();
  const field = document.getElementById("fr-fallback-input");
  return field instanceof HTMLTextAreaElement ? field.value : "";
};

export const setEditorText = (text: string): void => {
  if (editor !== undefined) {
    editor.setText(text);
  } else {
    const field = document.getElementById("fr-fallback-input");
    if (field instanceof HTMLTextAreaElement) field.value = text;
  }
};

export const useGuestEditor = (guest: boolean, draft: string): void => {
  if (editor) editor.useGuestInput(guest);
  else setEditorText(draft);
};

const focusWhenVisible = (attempt = 0): void => {
  if (cellEditor !== undefined) return;
  const editorView = editor?.view;
  if (editorView === undefined) return;
  if (editorView.dom.offsetParent === null && attempt < 10) {
    requestAnimationFrame(() => focusWhenVisible(attempt + 1));
    return;
  }
  editorView.requestMeasure();
  editorView.focus();
};

export const focusEditor = (): boolean => {
  if (cellEditor !== undefined) return false;
  if (editor !== undefined) {
    focusWhenVisible();
    return true;
  }
  const field = document.getElementById("fr-fallback-input");
  if (field instanceof HTMLTextAreaElement) {
    field.focus();
    return true;
  }
  return false;
};

export const scrollTranscript = (): void => {
  requestAnimationFrame(() => {
    const transcript = document.querySelector("#flick-repl .fr-transcript");
    if (transcript instanceof HTMLElement) {
      transcript.scrollTop = transcript.scrollHeight;
    }
  });
};

export const scrollToElement = (id: string): void => {
  requestAnimationFrame(() => {
    const target = document.getElementById(id);
    if (target instanceof HTMLElement) {
      const smooth = !matchMedia("(prefers-reduced-motion: reduce)").matches;
      target.scrollIntoView({ behavior: smooth ? "smooth" : "auto", block: "nearest" });
    }
  });
};

export const copyText = async (text: string): Promise<boolean> => {
  try {
    await navigator.clipboard.writeText(text);
    return true;
  } catch {
    return false;
  }
};

export const takeLiveStreams = (): { readonly stdout: string; readonly stderr: string } => {
  const out = { stdout: bufferedStdout, stderr: bufferedStderr };
  bufferedStdout = "";
  bufferedStderr = "";
  return out;
};

const mapOutcome = (source: string, outcome: ReplEvalOutcome): CellOutputRecord => {
  switch (outcome.kind) {
    case "value": {
      const display = buildValueDisplay(outcome.wireValue, outcome.formatted, outcome.displayType);
      return emptyOutput({
        tag: "value",
        formatted: outcome.formatted,
        value_text: display.value_text,
        display_type: outcome.displayType ?? "",
        type_links: mapDocLinks(outcome.typeLinks),
        foldable: display.foldable,
        fold_summary: display.fold_summary,
        fold_full: display.fold_full,
        stdout: outcome.stdout,
        stderr: outcome.stderr,
      });
    }
    case "declaration":
      return emptyOutput({
        tag: "declaration",
        message: outcome.label ?? "",
        stdout: outcome.stdout,
        stderr: outcome.stderr,
      });
    case "let_bang": {
      const names = outcome.binders.map((b) => b.name).join(", ");
      return emptyOutput({
        tag: "let_bang",
        message: names.length > 0 ? `bound ${names}` : "",
        stdout: outcome.stdout,
        stderr: outcome.stderr,
      });
    }
    case "diagnostics": {
      const fixPlan = outcome.fix as RawFixPlan | null | undefined;
      return emptyOutput({
        tag: "diagnostics",
        diagnostics: toDiagnosticViews(source, outcome.diagnostics),
        safe_fix_rewritten: fixPlan?.rewritten ?? "",
        safe_fix_diff: fixPlan?.diff ?? "",
      });
    }
    case "typed_error":
      return emptyOutput({
        tag: "typed_error",
        message: outcome.errorType ? `${outcome.rendered} : ${outcome.errorType}` : outcome.rendered,
        stdout: outcome.stdout,
        stderr: outcome.stderr,
      });
    case "unhandled_effect":
      return emptyOutput({
        tag: "unhandled_effect",
        message: `${outcome.effect}.${outcome.op} (install a handler with :handle <expr>)`,
        stdout: outcome.stdout,
        stderr: outcome.stderr,
      });
    case "capability_denied":
      return emptyOutput({
        tag: "capability_denied",
        message: `${outcome.capability} (${outcome.binding})`,
        stdout: outcome.stdout,
        stderr: outcome.stderr,
      });
    case "limit_exceeded":
      return emptyOutput({
        tag: "limit_exceeded",
        message: `${outcome.limit}: ${outcome.message}`,
        stdout: outcome.stdout,
        stderr: outcome.stderr,
      });
    case "interrupted":
      return emptyOutput({
        tag: "interrupted",
        stdout: outcome.stdout,
        stderr: outcome.stderr,
      });
    case "fault":
      return emptyOutput({
        tag: "fault",
        message: outcome.message,
        stdout: outcome.stdout,
        stderr: outcome.stderr,
      });
    case "debugger":
      return emptyOutput({
        tag: "inspect",
        formatted: outcome.text,
        stdout: outcome.stdout,
        stderr: outcome.stderr,
      });
  }
};

export const evalPhrase = async (input: string): Promise<CellOutputRecord> => {
  bufferedStdout = "";
  bufferedStderr = "";
  const outcome = await getHost().submit(input, 80);
  return mapOutcome(input, outcome);
};

export const debugCommand = async (input: string): Promise<CellOutputRecord> => {
  bufferedStdout = "";
  bufferedStderr = "";
  const outcome = await getHost().debug(input, 80);
  return mapOutcome(input, outcome);
};

/** Where a paused phrase stopped, `Module.fn:42`, or `""`. */
export const debugLocation = (): string => host?.debugLocation ?? "";

export const inspectQuery = async (command: string, arg: string): Promise<CellOutputRecord> => {
  const cmd = command as InspectCommand;
  if (cmd === "doc") {
    await ensureMarkdownRenderer().catch(() => undefined);
  }
  const res = await getHost().inspect(cmd, arg, 80);
  if (res.ok) {
    const sections = res.sections !== undefined ? mapDocSections(res.sections) : [];
    return emptyOutput({
      tag: cmd === "doc" && sections.length > 0 ? "doc" : "inspect",
      formatted: res.text ?? "",
      type_links: mapDocLinks(res.links ?? []),
      doc_sections: sections,
    });
  }
  if (res.diagnostics !== undefined && res.diagnostics.length > 0) {
    return emptyOutput({
      tag: "diagnostics",
      diagnostics: toDiagnosticViews(arg, res.diagnostics),
    });
  }
  return emptyOutput({
    tag: "fault",
    message: res.message ?? "Inspection failed.",
  });
};

export const irQuery = async (
  expr: string,
  opt: boolean,
  all: boolean,
): Promise<CellOutputRecord> => {
  const res = await getHost().viewIr(expr, opt, all);
  if (res.ok) {
    return emptyOutput({
      tag: "inspect",
      formatted: res.text ?? "",
      type_links: mapDocLinks(res.links ?? []),
    });
  }
  if (res.diagnostics !== undefined && res.diagnostics.length > 0) {
    return emptyOutput({
      tag: "diagnostics",
      diagnostics: toDiagnosticViews(expr, res.diagnostics),
    });
  }
  return emptyOutput({
    tag: "fault",
    message: res.message ?? "IR emission failed.",
  });
};

const mapMeasureResult = (expr: string, res: MeasureResult): CellOutputRecord => {
  if (res.ok) {
    return emptyOutput({
      tag: "inspect",
      formatted: res.formatted,
      type_links: mapDocLinks(res.typeLinks),
      stdout: res.stdout,
      stderr: res.stderr,
    });
  }
  return mapOutcome(expr, res.outcome);
};

export const measureAlloc = async (
  expr: string,
  checkLeaks: boolean,
): Promise<CellOutputRecord> => {
  bufferedStdout = "";
  bufferedStderr = "";
  const res = await getHost().measureAlloc(expr, checkLeaks, 80);
  return mapMeasureResult(expr, res);
};

export const measureTime = async (
  expr: string,
  runs: number,
): Promise<CellOutputRecord> => {
  bufferedStdout = "";
  bufferedStderr = "";
  const res = await getHost().measureTime(expr, runs, 80);
  return mapMeasureResult(expr, res);
};

export const bytecodeQuery = async (
  expr: string,
  release: boolean,
  initialScope: string,
): Promise<CellOutputRecord> => {
  const res = await getHost().bytecode(expr, release);
  if (res.ok && res.view !== undefined) {
    const bc = mapBytecodeResult(res, initialScope);
    return emptyOutput({
      tag: "bytecode",
      formatted: initialScope === "all" ? bc.text_all : bc.text_phrase,
      bytecode: bc,
    });
  }
  if (res.diagnostics !== undefined && res.diagnostics.length > 0) {
    return emptyOutput({
      tag: "diagnostics",
      diagnostics: toDiagnosticViews(expr, res.diagnostics),
    });
  }
  return emptyOutput({
    tag: "fault",
    message: res.message ?? "Bytecode disassembly failed.",
  });
};

export const previewLastFix = async (): Promise<CellOutputRecord> => {
  const plan = (await getHost().previewFix()) as RawFixPlan | null;
  if (plan === null) {
    return emptyOutput({ tag: "info", message: "No failed phrase with safe fixes to preview." });
  }
  const rewritten = plan.rewritten ?? "";
  if (rewritten === "") {
    const report = plan.report?.trim() ?? "";
    return emptyOutput({
      tag: "inspect",
      formatted: report.length > 0 ? report : "No safe fixes available for the last failed phrase.",
    });
  }
  return emptyOutput({
    tag: "diagnostics",
    message: plan.report ?? "",
    safe_fix_rewritten: rewritten,
    safe_fix_diff: plan.diff ?? plan.report ?? "",
  });
};

export const interruptEval = async (): Promise<{ readonly restarted: boolean; readonly lost: ReadonlyArray<string> }> => {
  const res = await getHost().interrupt();
  return { restarted: res.restarted, lost: res.lostLetBang };
};

export const switchEngine = async (
  target: string,
): Promise<{
  readonly backend: string;
  readonly replayed: number;
  readonly restored: ReadonlyArray<string>;
  readonly lost: ReadonlyArray<string>;
  readonly breakpoints: boolean;
  readonly offered: ReadonlyArray<string>;
  readonly packages: ReadonlyArray<string>;
}> => {
  const backend: ReplBackend = target === "js" ? "js" : "vm";
  const report = await getHost().switchBackend(backend);
  return {
    backend: report.backend,
    replayed: report.replayedDeclarations,
    restored: report.restoredLetBang,
    lost: report.lostLetBang,
    breakpoints: report.inactiveBreakpoints ?? false,
    offered: report.offeredPackages ?? (await getHost().offeredPackages()),
    packages: report.packages ?? getHost().packages,
  };
};

/** Selects the official packages the phrases see and starts the session again; gives what it selected. */
export const selectPackages = async (packages: ReadonlyArray<string>): Promise<ReadonlyArray<string>> =>
  getHost().selectPackages(packages);

export const resetEngine = async (): Promise<void> => {
  bufferedStdout = "";
  bufferedStderr = "";
  await getHost().reset();
};

export interface BridgeCellRecord {
  readonly id: number;
  readonly input: string;
  readonly backend: string;
  readonly output: CellOutputRecord;
}

export interface BootRestoreRecord {
  readonly mode: string;
  readonly backend: string;
  /** The official packages the session sees, and those the picker offers. */
  readonly packages: ReadonlyArray<string>;
  readonly offered: ReadonlyArray<string>;
  readonly storage_available: boolean;
  readonly cells: ReadonlyArray<BridgeCellRecord>;
  readonly history: ReadonlyArray<string>;
  readonly lost_bindings: ReadonlyArray<string>;
  readonly hash_changed: boolean;
  readonly saved_build: string;
  readonly current_build: string;
  /** The source pane's text and watches a link or the autosave brings back, unsaved. */
  readonly source: string;
  readonly watches: ReadonlyArray<string>;
}

type RestoredSession = Omit<BootRestoreRecord, "packages" | "offered" | "source" | "watches"> &
  Partial<SourcePaneText>;

const normalizeLocale = (locale: string): "en" | "ru" => (locale === "ru" ? "ru" : "en");

const rehydrateCells = (
  stored: ReadonlyArray<StoredAutosaveCell>,
  lostBindings: ReadonlyArray<string> = [],
  locale: "en" | "ru" = "en",
): ReadonlyArray<BridgeCellRecord> => {
  const lostSet = new Set(lostBindings);
  return stored.map((cell, index) => {
    let message = cell.message;
    if (cell.tag === "let_bang" && lostSet.size > 0) {
      const binders = extractLetBangBinders(cell.input).filter((b) => lostSet.has(b));
      if (binders.length > 0) {
        const names = binders.join(", ");
        message = locale === "ru"
          ? `привязка ${names} помечена потерянной (выполните заново для восстановления)`
          : `binding ${names} marked lost on reload (re-run to recreate)`;
      }
    }
    return {
      id: cell.id > 0 ? cell.id : index + 1,
      input: cell.input,
      backend: cell.backend,
      output: emptyOutput({
        tag: cell.tag,
        formatted: cell.formatted,
        value_text: cell.value_text,
        display_type: cell.display_type,
        foldable: cell.foldable,
        fold_summary: cell.fold_summary,
        fold_full: cell.fold_full,
        stdout: cell.stdout,
        stderr: cell.stderr,
        message,
      }),
    };
  });
};

/**
 * Restores either a shared `#session=...` link (replaying declarations and
 * pure/independent expressions while leaving `let!` cells pending with a "Run"
 * button) or the last autosaved IndexedDB session on page load.
 */
export const restoreOnBoot = async (locale: string): Promise<BootRestoreRecord> => {
  const { source = "", watches = [], ...restored } = await restoreSession(locale);
  const host = getHost();
  return { ...restored, source, watches, packages: host.packages, offered: await host.offeredPackages() };
};

const restoreSession = async (locale: string): Promise<RestoredSession> => {
  const loc = normalizeLocale(locale);
  const share = await decodeReplShareHash(location.hash);

  if (share.status === "invalid" || share.status === "too-large") {
    const storageOk = await getHost().probeStorage();
    return {
      mode: share.status === "too-large" ? "share_too_large" : "share_invalid",
      backend: "vm",
      storage_available: storageOk,
      cells: [],
      history: [],
      lost_bindings: [],
      hash_changed: false,
      saved_build: "",
      current_build: "",
    };
  }

  if (share.status === "ok") {
    const storageOk = await getHost().probeStorage();
    const targetBackend = share.session.backend;
    // starts the session again, seeing the packages the link names on its backend
    await getHost().selectPackages(share.session.packages, targetBackend);

    const cells: Array<BridgeCellRecord> = [];
    const pendingBinders = new Set<string>();
    let nextId = 1;
    // the pane is not saved yet: from the first phrase that uses it on, every phrase waits
    const sourceNames = new Set(share.session.source === "" ? [] : [SOURCE_MODULE]);
    let waitsForSource = false;

    for (const rawPhrase of share.session.phrases) {
      const trimmed = rawPhrase.trim();
      if (trimmed.length === 0) continue;
      waitsForSource ||= mentionsAnyIdentifier(trimmed, sourceNames);
      if (waitsForSource) {
        cells.push({
          id: nextId++,
          input: rawPhrase,
          backend: targetBackend,
          output: emptyOutput({ tag: "pending_let_bang", message: "depends_on_source" }),
        });
        continue;
      }
      if (isLetBangPhrase(trimmed)) {
        for (const binder of extractLetBangBinders(trimmed)) {
          pendingBinders.add(binder);
        }
        cells.push({
          id: nextId++,
          input: rawPhrase,
          backend: targetBackend,
          output: emptyOutput({ tag: "pending_let_bang", message: "" }),
        });
        continue;
      }
      if (pendingBinders.size > 0 && mentionsAnyIdentifier(trimmed, pendingBinders)) {
        cells.push({
          id: nextId++,
          input: rawPhrase,
          backend: targetBackend,
          output: emptyOutput({ tag: "pending_let_bang", message: "depends_on_pending" }),
        });
        continue;
      }
      const evaluated = await evalPhrase(rawPhrase);
      cells.push({
        id: nextId++,
        input: rawPhrase,
        backend: targetBackend,
        output: evaluated,
      });
    }

    return {
      mode: "shared",
      backend: targetBackend,
      storage_available: storageOk,
      cells,
      history: share.session.phrases.map((p) => p.trim()).filter((p) => p.length > 0),
      lost_bindings: [],
      hash_changed: false,
      saved_build: "",
      current_build: "",
      source: share.session.source,
      watches: share.session.watches,
    };
  }

  const restored = await getHost().restoreAutosavedSession(loc);
  switch (restored.kind) {
    case "unavailable":
      return {
        mode: "empty",
        backend: "vm",
        storage_available: false,
        cells: [],
        history: [],
        lost_bindings: [],
        hash_changed: false,
        saved_build: "",
        current_build: "",
      };
    case "empty":
      return {
        mode: "empty",
        backend: "vm",
        storage_available: true,
        cells: [],
        history: [],
        lost_bindings: [],
        hash_changed: false,
        saved_build: "",
        current_build: "",
      };
    case "restored_image":
      return {
        mode: "restored_image",
        backend: "vm",
        storage_available: true,
        cells: rehydrateCells(restored.cells, restored.lostBindings, loc),
        history: restored.history,
        lost_bindings: restored.lostBindings,
        hash_changed: false,
        saved_build: "",
        current_build: "",
        ...restored.pane,
      };
    case "restored_fallback":
      return {
        mode: "restored_fallback",
        backend: restored.backend,
        storage_available: true,
        cells: rehydrateCells(restored.cells, restored.lostBindings, loc),
        history: restored.history,
        lost_bindings: restored.lostBindings,
        hash_changed: restored.hashChanged,
        saved_build: restored.savedBuild,
        current_build: restored.currentBuild,
        ...restored.pane,
      };
  }
};

export const imageSave = async (
  name: string,
  locale: string,
): Promise<{
  readonly ok: boolean;
  readonly message: string;
  readonly backend: string;
  readonly storage_available: boolean;
}> => {
  const res = await getHost().saveNamedImage(name, normalizeLocale(locale));
  return {
    ok: res.ok,
    message: res.message,
    backend: res.backend,
    storage_available: res.storageAvailable,
  };
};

export const imageLoad = async (
  name: string,
  locale: string,
): Promise<{
  readonly ok: boolean;
  readonly message: string;
  readonly backend: string;
  readonly storage_available: boolean;
}> => {
  const res = await getHost().loadNamedImage(name, normalizeLocale(locale));
  return {
    ok: res.ok,
    message: res.message,
    backend: res.backend,
    storage_available: res.storageAvailable,
  };
};

export const imageList = async (
  locale: string,
): Promise<{ readonly ok: boolean; readonly text: string; readonly storage_available: boolean }> => {
  const res = await getHost().listNamedImages(normalizeLocale(locale));
  return {
    ok: res.ok,
    text: res.text,
    storage_available: res.storageAvailable,
  };
};

export const persistAutosave = async (
  cells: ReadonlyArray<BridgeCellRecord>,
  history: ReadonlyArray<string>,
  source: string,
  watches: ReadonlyArray<string>,
): Promise<boolean> => {
  const storedCells: Array<StoredAutosaveCell> = cells
    .filter((c) => c.output.tag !== "help" && c.output.tag !== "bytecode" && c.output.tag !== "doc")
    .map((c) => ({
      id: c.id,
      input: c.input,
      backend: c.backend === "js" ? "js" : "vm",
      tag: c.output.tag,
      formatted: c.output.formatted,
      value_text: c.output.value_text,
      display_type: c.output.display_type,
      foldable: c.output.foldable,
      fold_summary: c.output.fold_summary,
      fold_full: c.output.fold_full,
      stdout: c.output.stdout,
      stderr: c.output.stderr,
      message: c.output.message,
    }));
  return getHost().saveAutosaveSession(storedCells, history, { source, watches });
};

export const clearAutosaveAndHash = async (): Promise<boolean> => {
  try {
    const params = new URLSearchParams(location.hash.replace(/^#/, ""));
    if (params.has(SHARE_PARAM)) {
      history.replaceState(null, "", location.pathname + location.search);
    }
  } catch {
    // History API unavailability in non-browser harnesses is harmless.
  }
  return getHost().clearAutosavedSession();
};

export const shareSessionLink = async (
  backend: string,
  phrases: ReadonlyArray<string>,
  source: string,
  watches: ReadonlyArray<string>,
): Promise<string> => {
  const hostPhrases = getHost().sessionPhrases();
  const effectivePhrases = hostPhrases.length > phrases.length ? hostPhrases : phrases;
  if (effectivePhrases.length === 0 && source === "" && watches.length === 0) return "empty";
  const target: ReplBackend = backend === "js" ? "js" : "vm";
  let url: string;
  try {
    url = await buildReplShareUrl(location.href, {
      backend: target,
      phrases: effectivePhrases,
      packages: getHost().packages,
      source,
      watches,
    });
  } catch (err) {
    return err instanceof RangeError ? "too-large" : "unavailable";
  }
  try {
    history.replaceState(null, "", url);
  } catch {
    // Updating location hash via history may fail in restricted frames.
  }
  try {
    await navigator.clipboard.writeText(url);
    return "copied";
  } catch {
    return "address-bar";
  }
};

export const phraseSourceById = async (phraseId: number): Promise<string> => {
  const src = await getHost().phraseSource(phraseId);
  return src ?? "";
};
