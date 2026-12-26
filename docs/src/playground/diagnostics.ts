/** The package that holds the modules of a project around the one being analysed. */
export const PROJECT = "project";

/** A change a fix makes, in UTF-16 offsets of the module. */
export interface Edit {
  readonly start: number;
  readonly end: number;
  readonly insert: string;
}

export interface Fix {
  readonly message: string;
  readonly edits: Array<Edit>;
}

/** `start` and `end` are UTF-16 offsets of the module, or -1 for a place elsewhere. */
export interface Diagnostic extends Related {
  readonly code: string;
  readonly severity: string;
  readonly related: Array<Related>;
  readonly hints: Array<string>;
  readonly fixes: Array<Fix>;
}

interface Related {
  readonly message: string;
  readonly at: string;
  readonly start: number;
  readonly end: number;
}

interface Located {
  readonly from?: number;
  readonly to?: number;
}

export interface DiagnosticEvent extends Located {
  readonly code: string;
  readonly severity: string;
  readonly message: string;
  /** `line:column` in the module, from the compiler; absent elsewhere. */
  readonly at?: string;
  /** `null` for one of no file, as when a backend did not load. */
  readonly path?: string | null;
  readonly related?: ReadonlyArray<Located & { readonly message: string; readonly path: string }>;
  readonly fixes?: Array<{ readonly message: string; readonly edits: Array<Located & { readonly replacement: string }> }>;
}

/** The file of a project's own module, as its tab names it; empty for any other. */
const projectFile = (path?: string | null): string => {
  const root = `packages/${PROJECT}/`;
  return path?.startsWith(root) ? path.slice(root.length) : "";
};

export const diagnostics = (source: string, events: ReadonlyArray<DiagnosticEvent>): Array<Diagnostic> => events.map((event) => ({
  code: event.code,
  severity: event.severity,
  message: event.message,
  at: event.at ?? projectFile(event.path),
  start: event.from ?? -1,
  end: event.to ?? -1,
  related: (event.related ?? []).map(({ path, message, from, to }) => {
    // WASM leaves built-in module ranges in bytes. Only Main.fl belongs to the editor.
    if (path !== "Main.fl" || from === undefined || to === undefined || from < 0 || from > to || to > source.length) {
      return { message, at: projectFile(path) || path, start: -1, end: -1 };
    }
    const before = source.slice(0, from);
    const line = (before.match(/\n/g)?.length ?? 0) + 1;
    const column = from - before.lastIndexOf("\n");
    return { message, at: `${line}:${column}`, start: from, end: to };
  }),
  // The compiler also uses fixes with no edits for advice that requires a decision.
  hints: (event.fixes ?? []).filter((fix) => fix.edits.length === 0).map((fix) => fix.message),
  fixes: (event.fixes ?? []).flatMap((fix) => {
    const edits: Edit[] = [];
    for (const { from, to, replacement } of fix.edits) {
      // Only Main.fl edits have UTF-16 offsets. Never apply part of a multi-file change.
      if (from === undefined || to === undefined || from < 0 || from > to || to > source.length) return [];
      edits.push({ start: from, end: to, insert: replacement });
    }
    return edits.some((edit) => source.slice(edit.start, edit.end) !== edit.insert)
      ? [{ message: fix.message, edits }]
      : [];
  }),
}));
