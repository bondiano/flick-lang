// Authoritative browser Web REPL colon-command catalog, prefix tokenizer,
// and completion filter shared by `editor.ts`, `bridge.ts`, and `session-host.ts`.

export interface WebReplCommandSpec {
  readonly name: string;
  readonly detail: string;
}

export const WEB_REPL_COMMANDS: ReadonlyArray<WebReplCommandSpec> = [
  { name: ":t", detail: "print the type of an expression without evaluating it" },
  { name: ":type", detail: "print the type of an expression without evaluating it" },
  { name: ":k", detail: "print the kind of a type expression" },
  { name: ":kind", detail: "print the kind of a type expression" },
  { name: ":i", detail: "inspect a name, its definition, and instances in scope" },
  { name: ":info", detail: "inspect a name, its definition, and instances in scope" },
  { name: ":browse", detail: "list exports of a module (or the current session)" },
  { name: ":b", detail: "list exports of a module (or the current session)" },
  { name: ":ls", detail: "list visible names or narrow by module or name prefix" },
  { name: ":doc", detail: "render documentation for a name or module" },
  { name: ":search", detail: "search functions by type signature or name" },
  { name: ":ir", detail: "show portable IR for a phrase" },
  { name: ":bc", detail: "inspect Engine register VM bytecode without evaluating" },
  { name: ":bytecode", detail: "inspect Engine register VM bytecode without evaluating" },
  { name: ":alloc", detail: "measure VM allocations, FBIP reuse, RC ops, and leaks" },
  { name: ":time", detail: "measure evaluation wall time" },
  { name: ":fix", detail: "preview safe fixes for the last failed phrase" },
  { name: ":fix!", detail: "apply safe fixes for the last failed phrase immediately" },
  { name: ":handle", detail: "install a session-wide effect handler" },
  { name: ":provide", detail: "install a session-wide service layer" },
  { name: ":image", detail: "save, load, or list named VM images in IndexedDB" },
  { name: ":rerun", detail: "re-run a recorded phrase by number" },
  { name: ":watch", detail: "watch an expression over the source pane's module" },
  { name: ":watches", detail: "list the watches with their values and revisions" },
  { name: ":unwatch", detail: "remove a watch by number" },
  { name: ":break", detail: "stop at a function, an operation or a raised failure (VM)" },
  { name: ":breaks", detail: "list the breakpoints" },
  { name: ":delete", detail: "delete a breakpoint by number" },
  { name: ":continue", detail: "run the paused phrase on to its next stop" },
  { name: ":step", detail: "step the paused phrase to the next line, into calls" },
  { name: ":next", detail: "step the paused phrase to the next line, over calls" },
  { name: ":finish", detail: "run the paused phrase until its function returns" },
  { name: ":stack", detail: "list the paused phrase's frames (--handlers with their handlers)" },
  { name: ":frame", detail: "select a frame of the paused phrase and show its values" },
  { name: ":locals", detail: "show the selected frame's values" },
  { name: ":abort", detail: "end the paused phrase, running its finalizers" },
  { name: ":backend", detail: "show or switch the active execution backend (vm | js)" },
  { name: ":reset", detail: "clear all committed phrases and reset the session" },
  { name: ":clear", detail: "clear all committed phrases and reset the session" },
  { name: ":help", detail: "show available web REPL commands" },
  { name: ":h", detail: "show available web REPL commands" },
  { name: ":?", detail: "show available web REPL commands" },
];

export const WEB_REPL_COMMAND_SET: ReadonlySet<string> = new Set(
  WEB_REPL_COMMANDS.map((c) => c.name),
);

export const WEB_REPL_BACKENDS: ReadonlySet<string> = new Set(["vm", "js"]);

export const isWebReplCommand = (token: string): boolean => WEB_REPL_COMMAND_SET.has(token);

export interface CommandPrefixSpan {
  readonly from: number;
  readonly to: number;
  readonly text: string;
  readonly className: string;
}

export interface CommandPrefixScan {
  readonly command: string | null;
  readonly recognized: boolean;
  readonly spans: ReadonlyArray<CommandPrefixSpan>;
  readonly restStart: number;
  readonly rest: string;
}

const FLAG_PATTERNS: Readonly<Record<string, RegExp>> = {
  ":bc": /^(\s+)(--(?:all|debug|release)|--)(?=\s|$)([\s\S]*)$/,
  ":bytecode": /^(\s+)(--(?:all|debug|release)|--)(?=\s|$)([\s\S]*)$/,
  ":ir": /^(\s+)(--(?:all|opt)|--)(?=\s|$)([\s\S]*)$/,
  ":alloc": /^(\s+)(--check-leaks|--)(?=\s|$)([\s\S]*)$/,
  ":time": /^(\s+)(--runs(?:=\S+)?|--)(?=\s|$)([\s\S]*)$/,
  ":search": /^(\s+)(--all|--)(?=\s|$)([\s\S]*)$/,
};

/**
 * Splits any leading `:token` (and known `--flags` or subcommands) from a REPL phrase.
 * Only recognized browser Web REPL commands receive `fr-token-cmd` styling so typos
 * such as `:dc` are never falsely highlighted as valid commands.
 */
export const scanReplCommandPrefix = (source: string): CommandPrefixScan => {
  const cmdMatch = /^(\s*)(:\S+)([\s\S]*)$/.exec(source);
  if (cmdMatch === null) {
    return { command: null, recognized: false, spans: [], restStart: 0, rest: source };
  }
  const [, lead = "", cmd = "", tail = ""] = cmdMatch;
  const spans: Array<CommandPrefixSpan> = [];
  let at = 0;
  if (lead.length > 0) {
    spans.push({ from: 0, to: lead.length, text: lead, className: "" });
    at = lead.length;
  }
  const recognized = isWebReplCommand(cmd);
  spans.push({
    from: at,
    to: at + cmd.length,
    text: cmd,
    className: recognized ? "fr-token-cmd" : "",
  });
  at += cmd.length;
  let rest = tail;

  if (recognized) {
    const flagRe = FLAG_PATTERNS[cmd];
    if (flagRe !== undefined) {
      let m = flagRe.exec(rest);
      while (m !== null) {
        const ws = m[1] ?? "";
        const flag = m[2] ?? "";
        if (ws.length > 0) {
          spans.push({ from: at, to: at + ws.length, text: ws, className: "" });
          at += ws.length;
        }
        spans.push({ from: at, to: at + flag.length, text: flag, className: "fr-token-flag" });
        at += flag.length;
        rest = m[3] ?? "";
        if (flag === "--") break;
        if (flag === "--runs") {
          const valMatch = /^(\s+)(\S+)([\s\S]*)$/.exec(rest);
          if (valMatch !== null) {
            const valWs = valMatch[1] ?? "";
            const valTok = valMatch[2] ?? "";
            if (valWs.length > 0) {
              spans.push({ from: at, to: at + valWs.length, text: valWs, className: "" });
              at += valWs.length;
            }
            spans.push({ from: at, to: at + valTok.length, text: valTok, className: "fp-token-num" });
            at += valTok.length;
            rest = valMatch[3] ?? "";
          }
        }
        m = flagRe.exec(rest);
      }
    } else if (cmd === ":image") {
      const m = /^(\s+)(save|load|list)(?=\s|$)([\s\S]*)$/.exec(rest);
      if (m !== null) {
        const ws = m[1] ?? "";
        const sub = m[2] ?? "";
        if (ws.length > 0) {
          spans.push({ from: at, to: at + ws.length, text: ws, className: "" });
          at += ws.length;
        }
        spans.push({ from: at, to: at + sub.length, text: sub, className: "fr-token-flag" });
        at += sub.length;
        rest = m[3] ?? "";
      }
    } else if (cmd === ":backend") {
      const m = /^(\s+)(vm|js)(?=\s|$)([\s\S]*)$/.exec(rest);
      if (m !== null) {
        const ws = m[1] ?? "";
        const sub = m[2] ?? "";
        if (ws.length > 0) {
          spans.push({ from: at, to: at + ws.length, text: ws, className: "" });
          at += ws.length;
        }
        spans.push({ from: at, to: at + sub.length, text: sub, className: "fr-token-flag" });
        at += sub.length;
        rest = m[3] ?? "";
      }
    }
  }

  return { command: cmd, recognized, spans, restStart: at, rest };
};

export interface RawCompletionItem {
  readonly label: string;
  readonly kind: string;
  readonly detail: string | null;
}

/**
 * Filters compiler completion items to commands and backends supported in the
 * browser REPL, and adds browser subcommand completions for `:image`.
 */
export const filterWebReplCompletions = (
  doc: string,
  pos: number,
  items: ReadonlyArray<RawCompletionItem>,
): ReadonlyArray<RawCompletionItem> => {
  const before = doc.slice(0, pos);
  const cmdOnly = /^\s*(:\S*)$/.exec(before);
  if (cmdOnly !== null) {
    const prefix = cmdOnly[1] ?? ":";
    return WEB_REPL_COMMANDS
      .filter((c) => c.name.startsWith(prefix))
      .map((c) => ({ label: c.name, kind: "command", detail: c.detail }));
  }
  const backendArg = /^\s*:backend\s+\S*$/.test(before);
  if (backendArg) {
    return items.filter((it) => WEB_REPL_BACKENDS.has(it.label));
  }
  const imageArg = /^\s*:image\s+(\S*)$/.exec(before);
  if (imageArg !== null) {
    const subPrefix = imageArg[1] ?? "";
    return [
      { label: "save", kind: "keyword", detail: "save a named VM image in IndexedDB" },
      { label: "load", kind: "keyword", detail: "load a named VM image from IndexedDB" },
      { label: "list", kind: "keyword", detail: "list saved VM images in IndexedDB" },
    ].filter((it) => it.label.startsWith(subPrefix));
  }
  return items.filter((it) => it.kind !== "command" || isWebReplCommand(it.label));
};
