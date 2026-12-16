// Per-project REPL session manager, status bar, output channel, inline decorations,
// and buffer diagnostics for VS Code (`#1024`).
const path = require("node:path");
const { ReplConnection, findProjectRoot } = require("./repl-protocol.js");
const { phraseAtLine } = require("./repl-phrase.js");

function createReplClient(vscode, getCommand, options = {}) {
  const connectionFactory =
    options.createConnection ||
    ((connOpts) => new ReplConnection(connOpts));

  const outputChannel = vscode.window.createOutputChannel("Flick REPL");
  const statusBar = vscode.window.createStatusBarItem(
    "flick.replStatusBar",
    vscode.StatusBarAlignment.Left,
    -1,
  );
  const diagnostics =
    typeof vscode.languages?.createDiagnosticCollection === "function"
      ? vscode.languages.createDiagnosticCollection("flick-repl")
      : null;
  const resultDecorationType =
    typeof vscode.window.createTextEditorDecorationType === "function"
      ? vscode.window.createTextEditorDecorationType({
          after: {
            margin: "0 0 0 1em",
            color:
              typeof vscode.ThemeColor === "function"
                ? new vscode.ThemeColor("editorCodeLens.foreground")
                : "#888888",
          },
          isWholeLine: false,
        })
      : null;

  /** @type {Map<string, { root: string, conn: ReplConnection, backend: string, inFlight: number, serverBusy: boolean, readonly busy: boolean, closing: boolean }>} */
  const sessions = new Map();
  /** @type {Map<string, Promise<object>>} */
  const pendingSessions = new Map();
  /** @type {Map<string, Map<number, object>>} */
  const inlineResults = new Map();
  /** @type {Map<string, Array<object>>} */
  const trackedDiagnostics = new Map();
  let activeRoot = null;
  let disposed = false;

  function log(line) {
    outputChannel?.appendLine?.(line);
  }

  function formatStatusBar(session) {
    if (!statusBar) return;
    if (!session) {
      statusBar.text = "$(terminal) Flick REPL";
      statusBar.tooltip = "Start or attach to the Flick project REPL.";
      statusBar.command = "flick.repl.start";
      return;
    }
    const backend = session.backend || "vm";
    if (session.busy) {
      statusBar.text = `$(sync~spin) Flick REPL [${backend}: busy]`;
      statusBar.tooltip = `Flick REPL (${backend}) is evaluating. Click to interrupt.`;
      statusBar.command = "flick.repl.interrupt";
    } else {
      statusBar.text = `$(terminal) Flick REPL [${backend}]`;
      statusBar.tooltip = `Flick REPL connected (${backend}, ${session.root}). Click to restart or open output.`;
      statusBar.command = "flick.repl.start";
    }
  }

  formatStatusBar(null);
  statusBar?.show?.();

  function uriKeyForPath(filePath) {
    if (!filePath) return null;
    if (typeof vscode.Uri?.file === "function") {
      return vscode.Uri.file(filePath).toString();
    }
    return `file://${filePath}`;
  }

  function uriObjectForPath(filePath) {
    if (!filePath) return null;
    if (typeof vscode.Uri?.file === "function") {
      return vscode.Uri.file(filePath);
    }
    return { scheme: "file", fsPath: filePath, toString: () => `file://${filePath}` };
  }

  function findEditorsForUri(uriStr) {
    const editors = [];
    if (Array.isArray(vscode.window.visibleTextEditors)) {
      for (const ed of vscode.window.visibleTextEditors) {
        if (ed?.document?.uri?.toString() === uriStr) {
          editors.push(ed);
        }
      }
    }
    const active = vscode.window.activeTextEditor;
    if (active && active.document?.uri?.toString() === uriStr && !editors.includes(active)) {
      editors.push(active);
    }
    return editors;
  }

  function applyDecorationsForUri(uriStr) {
    if (!resultDecorationType) return;
    const perLine = inlineResults.get(uriStr);
    const items = perLine ? [...perLine.values()] : [];
    for (const editor of findEditorsForUri(uriStr)) {
      editor.setDecorations?.(resultDecorationType, items);
    }
  }

  function setInlineResult(editor, range, display) {
    if (!editor?.document || !display || !resultDecorationType) return;
    const uriStr = editor.document.uri.toString();
    const endLine = range?.end?.line ?? editor.selection?.active?.line ?? 0;
    if (!Number.isInteger(endLine) || endLine < 0) return;
    const lineCount = editor.document.lineCount;
    if (typeof lineCount === "number" && (lineCount <= 0 || endLine >= lineCount)) {
      return;
    }
    let lineEndChar;
    if (typeof editor.document.lineAt === "function") {
      try {
        lineEndChar = editor.document.lineAt(endLine).text.length;
      } catch {
        return;
      }
    } else {
      lineEndChar = range?.end?.character ?? 0;
    }
    const decoRange =
      typeof vscode.Range === "function"
        ? new vscode.Range(endLine, lineEndChar, endLine, lineEndChar)
        : { start: { line: endLine, character: lineEndChar }, end: { line: endLine, character: lineEndChar } };
    let perLine = inlineResults.get(uriStr);
    if (!perLine) {
      perLine = new Map();
      inlineResults.set(uriStr, perLine);
    }
    perLine.set(endLine, {
      range: decoRange,
      renderOptions: {
        after: {
          contentText: ` => ${display}`,
        },
      },
    });
    applyDecorationsForUri(uriStr);
  }

  function clearInlineResultsForUri(uriStr) {
    if (!inlineResults.has(uriStr)) return;
    inlineResults.delete(uriStr);
    applyDecorationsForUri(uriStr);
  }

  function clearAllInlineResults() {
    for (const uriStr of [...inlineResults.keys()]) {
      inlineResults.delete(uriStr);
      applyDecorationsForUri(uriStr);
    }
  }

  function toVscodeDiagnostic(diag) {
    const startLine = diag?.range?.start?.line ?? Math.max(0, (diag?.line ?? 1) - 1);
    const startChar = diag?.range?.start?.character ?? Math.max(0, (diag?.column ?? 1) - 1);
    const endLine = diag?.range?.end?.line ?? startLine;
    const endChar = diag?.range?.end?.character ?? startChar + 1;
    const range =
      typeof vscode.Range === "function"
        ? new vscode.Range(startLine, startChar, endLine, endChar)
        : { start: { line: startLine, character: startChar }, end: { line: endLine, character: endChar } };
    const sevMap = vscode.DiagnosticSeverity || { Error: 0, Warning: 1, Information: 2, Hint: 3 };
    const severity =
      diag?.severity === "warning"
        ? sevMap.Warning
        : diag?.severity === "info"
          ? sevMap.Information
          : sevMap.Error;
    const item =
      typeof vscode.Diagnostic === "function"
        ? new vscode.Diagnostic(range, diag?.message || "REPL evaluation error", severity)
        : { range, message: diag?.message || "REPL evaluation error", severity };
    item.source = "flick-repl";
    if (diag?.code) {
      item.code = diag.code;
    }
    return item;
  }

  function publishDiagnostics(filePath, uriObj, diagList) {
    if (!diagnostics) return;
    const targetUri = uriObj || uriObjectForPath(filePath);
    if (!targetUri) return;
    const key = targetUri.toString();
    const mapped = (diagList || []).map(toVscodeDiagnostic);
    if (mapped.length === 0) {
      trackedDiagnostics.delete(key);
      diagnostics.delete?.(targetUri);
    } else {
      trackedDiagnostics.set(key, mapped);
      diagnostics.set(targetUri, mapped);
    }
  }

  function clearDiagnosticsForRange(filePath, uriObj, range) {
    if (!diagnostics) return;
    const targetUri = uriObj || uriObjectForPath(filePath);
    if (!targetUri) return;
    const key = targetUri.toString();
    const existing = trackedDiagnostics.get(key);
    if (!existing || existing.length === 0) {
      return;
    }
    if (!range) {
      trackedDiagnostics.delete(key);
      diagnostics.delete?.(targetUri);
      return;
    }
    const startLine = range.start?.line ?? 0;
    const endLine = range.end?.line ?? startLine;
    const remaining = existing.filter((d) => {
      const dStart = d.range?.start?.line ?? 0;
      const dEnd = d.range?.end?.line ?? dStart;
      return dEnd < startLine || dStart > endLine;
    });
    if (remaining.length === 0) {
      trackedDiagnostics.delete(key);
      diagnostics.delete?.(targetUri);
    } else {
      trackedDiagnostics.set(key, remaining);
      diagnostics.set(targetUri, remaining);
    }
  }

  function clearAllDiagnostics() {
    trackedDiagnostics.clear();
    diagnostics?.clear?.();
  }

  function resolveRootForEditor(editor) {
    const fsPath = editor?.document?.uri?.fsPath;
    if (fsPath) {
      return findProjectRoot(fsPath);
    }
    const folders = vscode.workspace?.workspaceFolders;
    if (Array.isArray(folders) && folders.length > 0 && folders[0]?.uri?.fsPath) {
      return findProjectRoot(folders[0].uri.fsPath);
    }
    if (activeRoot) {
      return activeRoot;
    }
    return findProjectRoot(process.cwd());
  }

  function beginEval(session) {
    session.inFlight += 1;
    if (activeRoot === session.root && sessions.get(session.root) === session) {
      formatStatusBar(session);
    }
  }

  function endEval(session) {
    session.inFlight = Math.max(0, session.inFlight - 1);
    if (activeRoot === session.root && sessions.get(session.root) === session) {
      formatStatusBar(session);
    }
  }

  async function openSession(root) {
    const command = typeof getCommand === "function" ? getCommand() : "flick";
    const conn = connectionFactory({
      projectRoot: root,
      command,
      env: options.env || process.env,
      preferStdio: options.preferStdio,
      socketPath: options.socketPath,
      discoveryPath: options.discoveryPath,
    });

    const session = {
      root,
      conn,
      backend: "vm",
      inFlight: 0,
      serverBusy: false,
      get busy() {
        return this.inFlight > 0 || this.serverBusy;
      },
      closing: false,
    };

    conn.onNotification(({ method, params }) => {
      if (disposed) return;
      if (method === "state") {
        if (typeof params.backend === "string" && params.backend.length > 0) {
          session.backend = params.backend;
        }
        if (params.status === "busy") {
          session.serverBusy = true;
        } else if (params.status === "idle") {
          session.serverBusy = false;
          if (params.interrupted) {
            log(`[${session.backend}] interrupted`);
          }
        } else if (params.status === "restarted") {
          session.serverBusy = false;
          clearAllInlineResults();
          clearAllDiagnostics();
          const lost = Array.isArray(params.lostBindings) && params.lostBindings.length > 0
            ? ` (lost: ${params.lostBindings.join(", ")})`
            : "";
          log(`[${session.backend}] restarted${params.summary ? `: ${params.summary}` : ""}${lost}`);
        }
        if (activeRoot === root && sessions.get(root) === session) {
          formatStatusBar(session);
        }
      } else if (method === "output") {
        if (typeof params.text === "string" && params.text.length > 0) {
          log(params.text.replace(/\r?\n$/, ""));
        }
      } else if (method === "result") {
        if (typeof params.display === "string" && params.display.length > 0) {
          log(`=> ${params.display}`);
        }
      } else if (method === "diagnostics") {
        const list = Array.isArray(params.diagnostics) ? params.diagnostics : [];
        for (const d of list) {
          const loc = d.file ? `${d.file}:${d.line ?? 1}:${d.column ?? 1}` : `${d.line ?? 1}:${d.column ?? 1}`;
          log(`${loc}: ${d.message || "error"}`);
        }
        if (params.file) {
          publishDiagnostics(params.file, null, list);
        }
      }
    });

    conn.onStderr((text) => {
      const trimmed = text.trim();
      if (trimmed) log(`[stderr] ${trimmed}`);
    });

    conn.onClose(() => {
      if (sessions.get(root) === session) {
        sessions.delete(root);
      }
      session.inFlight = 0;
      session.serverBusy = false;
      if (activeRoot === root) {
        formatStatusBar(null);
      }
    });

    try {
      await conn.connect();
      const desc = await conn.request("describe", {});
      if (disposed) {
        throw new Error("Flick REPL client is disposed");
      }
      if (desc && typeof desc.backend === "string") {
        session.backend = desc.backend;
      }
    } catch (err) {
      session.closing = true;
      await conn.close().catch(() => {});
      throw err;
    }
    sessions.set(root, session);
    activeRoot = root;
    formatStatusBar(session);
    log(`[${session.backend}] connected to ${path.basename(root)} (${conn.transportKind || "stdio"})`);
    return session;
  }

  async function ensureSession(editor) {
    if (disposed) {
      throw new Error("Flick REPL client is disposed");
    }
    const root = resolveRootForEditor(editor);
    const existing = sessions.get(root);
    if (existing && existing.conn.connected && !existing.closing) {
      activeRoot = root;
      formatStatusBar(existing);
      return existing;
    }

    const pending = pendingSessions.get(root);
    if (pending) {
      const session = await pending;
      if (disposed) {
        throw new Error("Flick REPL client is disposed");
      }
      activeRoot = root;
      if (sessions.get(root) === session) {
        formatStatusBar(session);
      }
      return session;
    }

    const connectPromise = openSession(root);
    pendingSessions.set(root, connectPromise);
    try {
      return await connectPromise;
    } finally {
      if (pendingSessions.get(root) === connectPromise) {
        pendingSessions.delete(root);
      }
    }
  }

  function currentSession(editor) {
    const root = resolveRootForEditor(editor);
    return sessions.get(root) || (activeRoot ? sessions.get(activeRoot) : null) || null;
  }

  async function evalRange(editor, text, range) {
    const session = await ensureSession(editor);
    const doc = editor?.document;
    const filePath = doc?.uri?.fsPath;
    const params = filePath && range ? { file: filePath, range, text } : { text };
    beginEval(session);
    try {
      const result = await session.conn.request("eval", params);
      if (result?.ok) {
        if (filePath) {
          clearDiagnosticsForRange(filePath, doc.uri, range);
        }
        if (result.display) {
          setInlineResult(editor, range, result.display);
        }
      } else if (result?.diagnostics && filePath) {
        publishDiagnostics(filePath, doc.uri, result.diagnostics);
      }
      return result;
    } finally {
      endEval(session);
    }
  }

  async function start() {
    const editor = vscode.window.activeTextEditor;
    const session = await ensureSession(editor);
    outputChannel?.show?.(true);
    return session;
  }

  async function sendPhrase(explicitEditor) {
    const editor = explicitEditor || vscode.window.activeTextEditor;
    if (!editor?.document) {
      vscode.window.showInformationMessage?.("Open a Flick file to send a phrase to the REPL.");
      return null;
    }
    const source = editor.document.getText();
    const line = editor.selection?.active?.line ?? 0;
    const found = phraseAtLine(source, line);
    if (!found) {
      vscode.window.showInformationMessage?.("No evaluable Flick phrase at the cursor.");
      return null;
    }
    return evalRange(editor, found.text, found.range);
  }

  async function sendSelection(explicitEditor) {
    const editor = explicitEditor || vscode.window.activeTextEditor;
    if (!editor?.document) {
      vscode.window.showInformationMessage?.("Open a Flick file to send a selection to the REPL.");
      return null;
    }
    const sel = editor.selection;
    if (!sel || sel.isEmpty) {
      return sendPhrase(editor);
    }
    const text = editor.document.getText(sel);
    if (!text.trim()) {
      return sendPhrase(editor);
    }
    const range = {
      start: { line: sel.start.line, character: sel.start.character },
      end: { line: sel.end.line, character: sel.end.character },
    };
    return evalRange(editor, text, range);
  }

  async function sendFile(explicitEditor) {
    const editor = explicitEditor || vscode.window.activeTextEditor;
    if (!editor?.document) {
      vscode.window.showInformationMessage?.("Open a Flick file to send to the REPL.");
      return null;
    }
    const session = await ensureSession(editor);
    const doc = editor.document;
    const filePath = doc.uri?.fsPath;
    const text = doc.getText();
    beginEval(session);
    try {
      const result = await session.conn.request("evalBuffer", filePath ? { file: filePath, text } : { text });
      if (result?.ok) {
        if (filePath) {
          clearDiagnosticsForRange(filePath, doc.uri, null);
        }
      } else if (filePath && Array.isArray(result?.diagnostics)) {
        publishDiagnostics(filePath, doc.uri, result.diagnostics);
      }
      if (Array.isArray(result?.results)) {
        for (const item of result.results) {
          if (item?.display && item?.span?.range) {
            setInlineResult(editor, item.span.range, item.display);
          }
        }
      }
      return result;
    } finally {
      endEval(session);
    }
  }

  async function interrupt(explicitEditor) {
    const editor = explicitEditor || vscode.window.activeTextEditor;
    const session = currentSession(editor);
    if (!session || !session.conn.connected) {
      return null;
    }
    return session.conn.interrupt();
  }

  async function restart(explicitEditor) {
    const editor = explicitEditor || vscode.window.activeTextEditor;
    const session = currentSession(editor) || (await ensureSession(editor));
    clearAllInlineResults();
    clearAllDiagnostics();
    const res = await session.conn.request("restart", {});
    if (res && typeof res.backend === "string") {
      session.backend = res.backend;
    }
    session.serverBusy = false;
    if (activeRoot === session.root && sessions.get(session.root) === session) {
      formatStatusBar(session);
    }
    return res;
  }

  const listeners = [];
  if (typeof vscode.workspace?.onDidChangeTextDocument === "function") {
    listeners.push(
      vscode.workspace.onDidChangeTextDocument(({ document, contentChanges }) => {
        if (document?.uri && contentChanges && contentChanges.length > 0) {
          clearInlineResultsForUri(document.uri.toString());
        }
      }),
    );
  }
  if (typeof vscode.workspace?.onDidCloseTextDocument === "function") {
    listeners.push(
      vscode.workspace.onDidCloseTextDocument((document) => {
        if (document?.uri) {
          clearInlineResultsForUri(document.uri.toString());
          const key = document.uri.toString();
          trackedDiagnostics.delete(key);
          diagnostics?.delete?.(document.uri);
        }
      }),
    );
  }
  if (typeof vscode.window?.onDidChangeActiveTextEditor === "function") {
    listeners.push(
      vscode.window.onDidChangeActiveTextEditor((editor) => {
        if (!editor) return;
        const uriStr = editor.document?.uri?.toString();
        if (uriStr && inlineResults.has(uriStr)) {
          applyDecorationsForUri(uriStr);
        }
        const root = resolveRootForEditor(editor);
        const session = sessions.get(root);
        if (session) {
          activeRoot = root;
          formatStatusBar(session);
        }
      }),
    );
  }

  async function dispose() {
    if (disposed) return;
    disposed = true;
    for (const listener of listeners) {
      listener?.dispose?.();
    }
    listeners.length = 0;
    clearAllInlineResults();
    clearAllDiagnostics();
    const closings = [];
    for (const session of sessions.values()) {
      session.closing = true;
      closings.push(session.conn.close().catch(() => {}));
    }
    sessions.clear();
    await Promise.all(closings);
    resultDecorationType?.dispose?.();
    diagnostics?.dispose?.();
    statusBar?.dispose?.();
    outputChannel?.dispose?.();
  }

  return {
    start,
    sendPhrase,
    sendSelection,
    sendFile,
    interrupt,
    restart,
    dispose,
    outputChannel,
    statusBar,
    diagnostics,
    resultDecorationType,
    _sessions: sessions,
    _inlineResults: inlineResults,
    _trackedDiagnostics: trackedDiagnostics,
    _uriKeyForPath: uriKeyForPath,
  };
}

module.exports = { createReplClient };
