// Thin TypeScript bridge connecting Flick (`Bridge.fl`) to `ReplSessionHost`
// (`vm.worker.ts` + `js.worker.ts`) and CodeMirror (`editor.ts`).
// All console state, cell history, folding state, `:help`, and view rendering
// live in Flick (`docs/src/repl/*.fl`).

import type { EditorView } from "@codemirror/view";

import { loadHighlighting } from "../playground/highlight.ts";
import { buildValueDisplay, toDiagnosticViews, type DiagnosticView } from "./excerpt.ts";
import type { DocLink, ReplBackend, ReplEvalOutcome } from "./protocol.ts";
import { ReplSessionHost } from "./session-host.ts";

export { attributes } from "../widgets/dom.ts";

export interface FlickDocLink {
  readonly start: number;
  readonly end: number;
  readonly target: string;
  readonly tag: string;
}

export interface CellOutputRecord {
  readonly tag: string;
  readonly formatted: string;
  readonly value_text: string;
  readonly display_type: string;
  readonly type_links: ReadonlyArray<FlickDocLink>;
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

interface RawFixPlan {
  readonly rewritten?: string | null | undefined;
  readonly diff?: string | null | undefined;
  readonly report?: string | undefined;
}

let host: ReplSessionHost | undefined;
let editorMod: typeof import("./editor.ts") | undefined;
let editorView: EditorView | undefined;
let bufferedStdout = "";
let bufferedStderr = "";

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

/** Loads CodeMirror + highlighter and mounts into `#fr-cm`. */
export const mountConsoleEditor = async (initialText: string, label: string): Promise<void> => {
  const [loaded] = await Promise.all([
    import("./editor.ts"),
    loadHighlighting().catch(() => undefined),
  ]);
  editorMod = loaded;
  const parent = document.getElementById("fr-cm");
  if (parent === null) throw new Error("REPL CodeMirror host #fr-cm is missing");
  editorView?.destroy();
  editorView = loaded.createReplEditor(parent, initialText, label, getHost(), {
    onChange: () => notify("fr-edit"),
    onSubmit: () => notify("fr-submit"),
    onHistoryUp: () => notify("fr-hist-up"),
    onHistoryDown: () => notify("fr-hist-down"),
    onInterrupt: () => notify("fr-stop"),
  });
};

export const editorText = (): string => {
  if (editorView !== undefined) return editorView.state.doc.toString();
  const field = document.getElementById("fr-fallback-input");
  return field instanceof HTMLTextAreaElement ? field.value : "";
};

export const setEditorText = (text: string): void => {
  if (editorView !== undefined && editorMod !== undefined) {
    editorMod.replaceReplEditorText(editorView, text);
  } else {
    const field = document.getElementById("fr-fallback-input");
    if (field instanceof HTMLTextAreaElement) field.value = text;
  }
};

const focusWhenVisible = (attempt = 0): void => {
  if (editorView === undefined) return;
  if (editorView.dom.offsetParent === null && attempt < 10) {
    requestAnimationFrame(() => focusWhenVisible(attempt + 1));
    return;
  }
  editorView.requestMeasure();
  editorView.focus();
};

export const focusEditor = (): boolean => {
  if (editorView !== undefined) {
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
  }
};

export const evalPhrase = async (input: string): Promise<CellOutputRecord> => {
  bufferedStdout = "";
  bufferedStderr = "";
  const outcome = await getHost().submit(input, 80);
  return mapOutcome(input, outcome);
};

export const inspectQuery = async (command: string, arg: string): Promise<CellOutputRecord> => {
  const cmd = command as "type" | "kind" | "info" | "browse" | "doc";
  const res = await getHost().inspect(cmd, arg, 80);
  if (res.ok) {
    return emptyOutput({
      tag: "inspect",
      formatted: res.text ?? "",
      type_links: mapDocLinks(res.links ?? []),
    });
  }
  return emptyOutput({
    tag: "diagnostics",
    diagnostics: toDiagnosticViews(arg, res.diagnostics ?? []),
  });
};

export const previewLastFix = async (): Promise<CellOutputRecord> => {
  const plan = (await getHost().previewFix()) as RawFixPlan | null;
  if (plan === null) {
    return emptyOutput({ tag: "info", message: "No failed phrase with safe fixes to preview." });
  }
  return emptyOutput({
    tag: "diagnostics",
    message: plan.report ?? "",
    safe_fix_rewritten: plan.rewritten ?? "",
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
}> => {
  const backend: ReplBackend = target === "js" ? "js" : "vm";
  const report = await getHost().switchBackend(backend);
  return {
    backend: report.backend,
    replayed: report.replayedDeclarations,
    restored: report.restoredLetBang,
    lost: report.lostLetBang,
  };
};

export const resetEngine = async (): Promise<void> => {
  bufferedStdout = "";
  bufferedStderr = "";
  await getHost().reset();
};
