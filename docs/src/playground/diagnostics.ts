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
  readonly related?: ReadonlyArray<Located & { readonly message: string; readonly path: string }>;
  readonly fixes?: Array<{ readonly message: string; readonly edits: Array<Located & { readonly replacement: string }> }>;
}

export const diagnostics = (source: string, events: ReadonlyArray<DiagnosticEvent>): Array<Diagnostic> => events.map((event) => ({
  code: event.code,
  severity: event.severity,
  message: event.message,
  at: event.at ?? "",
  start: event.from ?? -1,
  end: event.to ?? -1,
  related: (event.related ?? []).map(({ path, message, from, to }) => {
    // WASM leaves built-in module ranges in bytes. Only Main.fl belongs to the editor.
    if (path !== "Main.fl" || from === undefined || to === undefined || from < 0 || from > to || to > source.length) {
      return { message, at: path, start: -1, end: -1 };
    }
    const before = source.slice(0, from);
    const line = (before.match(/\n/g)?.length ?? 0) + 1;
    const column = from - before.lastIndexOf("\n");
    return { message, at: `${line}:${column}`, start: from, end: to };
  }),
  // a fix that edits a built-in module cannot apply to the editor
  fixes: (event.fixes ?? [])
    .filter((fix) => fix.edits.every((edit) => edit.from !== undefined))
    .map((fix) => ({
      message: fix.message,
      edits: fix.edits.map((edit) => ({ start: edit.from ?? 0, end: edit.to ?? 0, insert: edit.replacement })),
    })),
}));
