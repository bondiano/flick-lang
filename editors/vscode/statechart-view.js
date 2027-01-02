const { createAttachControl } = require("./attach-control.js");

const REFRESH_DELAY_MS = 75;
const ANSWER_LIMIT_MS = 10_000;
const ANSWER_LIMIT = 20_000_000;

function flickFile(document) {
  return document?.languageId === "flick" && document.uri.scheme === "file";
}

const place = ({ line, character }) => ({ line, character });

const AGAINST = ["counterexample", "lasso", "unsettled", "divergence"];

/** The module of the machine that a file of `flick spec` is about: with the first broken condition, when it has one. */
function machineOf(text) {
  const read = (json) => {
    try {
      return JSON.parse(json);
    } catch {
      return undefined;
    }
  };
  const records = read(text)?.records;
  // a recorded run has a line for each turn, and the first one names the machine
  if (!Array.isArray(records)) return read(text.split("\n", 1)[0])?.machine?.name;
  const one = records.find((record) => AGAINST.includes(record?.evidence?.kind)) ?? records[0];
  return one?.claim?.machine?.module;
}

/** How many directories two paths begin with alike. */
function shared(one, other) {
  const names = other.split("/");
  const apart = one.split("/").findIndex((name, at) => name !== names[at]);
  return apart < 0 ? names.length : apart;
}

/** The text of an answer, as far as a view takes it. */
async function textOf(answer) {
  let text = "";
  if (!answer.body) return text;
  for await (const part of answer.body.pipeThrough(new TextDecoderStream())) {
    text += part;
    if (text.length > ANSWER_LIMIT) throw new Error("the answer is larger than 20 MB");
  }
  return text;
}

/** The page: one script and one style of the extension, and nothing from elsewhere. */
function page(webview, root, vscode, russian) {
  const at = (name) => webview.asWebviewUri(vscode.Uri.joinPath(root, "dist", name));
  const policy = `default-src 'none'; script-src ${webview.cspSource}; style-src ${webview.cspSource}; font-src ${webview.cspSource}`;
  return `<!doctype html>
<html lang="${russian ? "ru" : "en"}">
<meta charset="utf-8">
<meta http-equiv="Content-Security-Policy" content="${policy}">
<link rel="stylesheet" href="${at("statechart.css")}">
<title>Flick</title>
<div id="flick-statechart"></div>
<script src="${at("statechart.js")}"></script>
</html>`;
}

/** The statechart of the last active Flick file, in a panel beside its editor. */
function createStatechartView(vscode, { getClient, logError, extensionUri }) {
  let panel;
  let document;
  let ready = false;
  /** The file to go through once the page is there. */
  let opening;
  let timer;
  let pending;
  let running;
  let listeners = [];
  // the question whose answer the page shows
  let driven;
  const control = createAttachControl((why) => post({ about: "lost", number: driven, why }));

  const post = (message) => {
    if (ready) void panel?.webview.postMessage(message);
  };

  function cancel() {
    clearTimeout(timer);
    pending?.cancel();
    pending = undefined;
    stop("the file has changed");
  }

  /** Ends the run that is asked for, and tells the page, which waits for it. */
  function stop(why) {
    if (!running) return;
    const { request, number } = running;
    running = undefined;
    request.cancel();
    post({ about: "stuck", number, why });
  }

  const older = "the Flick language server is older than this view";
  const reason = (error) => (error instanceof Error ? error.message : String(error));

  async function query(client, asked) {
    const version = asked.version;
    const text = asked.getText();
    const request = new vscode.CancellationTokenSource();
    pending = request;
    const current = () => pending === request && document === asked && asked.version === version;
    try {
      const textDocument = client.code2ProtocolConverter.asTextDocumentIdentifier(asked);
      const result = await client.sendRequest("flick/machines", { textDocument }, request.token);
      if (current() && getClient() === client && result?.version === version) {
        post({ about: "answer", text, reply: JSON.stringify(result) });
      }
    } catch (error) {
      if (!current()) return;
      if (error?.code === -32601) {
        post({ about: "failed", text, why: older });
      } else {
        const why = reason(error);
        post({ about: "failed", text, why });
        logError(`Failed to read the state machines: ${why}`);
      }
    } finally {
      if (pending === request) pending = undefined;
      request.dispose();
    }
  }

  /** Runs a machine of the text that the view shows, with the choices of the reader. */
  async function simulate({ number, source, run }) {
    stop("another run was asked for");
    const request = new vscode.CancellationTokenSource();
    const own = { request, number };
    running = own;
    const asked = document;
    const version = asked?.version;
    const stuck = (why) => {
      if (running === own) stop(why);
    };
    try {
      const client = getClient();
      if (!client) return stuck("the Flick language server is not running");
      // the server knows no unsaved text of a closed file
      if (asked?.isClosed) return stuck("the file is closed");
      if (asked?.getText() !== source) return stuck("the file has changed");
      const textDocument = client.code2ProtocolConverter.asTextDocumentIdentifier(asked);
      const result = await client.sendRequest("flick/simulate", { textDocument, run: JSON.parse(run) }, request.token);
      if (result?.version !== version) return stuck("the file has changed");
      if (running !== own) return;
      running = undefined;
      post({ about: "ran", number, reply: JSON.stringify(result) });
    } catch (error) {
      stuck(error?.code === -32601 ? older : reason(error));
    } finally {
      request.dispose();
    }
  }

  /** Asks a running program for the page, which may load nothing itself. */
  async function ask({ number, address, question }) {
    try {
      const answer = await fetch(address, {
        method: "POST",
        body: question,
        // the key goes to this address and to no other
        redirect: "error",
        signal: AbortSignal.timeout(ANSWER_LIMIT_MS),
      });
      if (!answer.ok) throw new Error(`HTTP ${answer.status}`);
      post({ about: "fed", number, reply: await textOf(answer) });
    } catch (error) {
      // `fetch` says only that it failed, and has the reason as the cause
      const cause = error?.cause;
      post({ about: "unfed", number, why: cause?.code ?? cause?.message ?? reason(error) });
    }
  }

  /** Controls a program for the page, which may open no socket. */
  async function drive({ number, asked }) {
    if (asked.what !== "pause") driven = number;
    try {
      const reply = await control.drive(asked);
      if (reply) post({ about: "halted", number, reply: JSON.stringify(reply) });
    } catch (error) {
      post({ about: "lost", number, why: reason(error) });
    }
  }

  function problems() {
    if (!document) return;
    const found = vscode.languages.getDiagnostics(document.uri).map(({ range, message }) => ({
      start: place(range.start),
      end: place(range.end),
      message,
    }));
    post({ about: "problems", problems: found });
  }

  function cursor() {
    const editor = vscode.window.visibleTextEditors.find((one) => one.document === document);
    if (editor) post({ about: "cursor", at: place(editor.selection.active) });
  }

  function refresh() {
    cancel();
    // the server knows no unsaved text of a closed file, so its picture stays
    if (!panel || !ready || !document || document.isClosed) return;
    const text = document.getText();
    post({ about: "text", file: document.uri.toString(), text });
    const client = getClient();
    if (!client) {
      post({ about: "failed", text, why: "the Flick language server is not running" });
      return;
    }
    const asked = document;
    timer = setTimeout(() => void query(client, asked), REFRESH_DELAY_MS);
  }

  function follow(editor) {
    // the panel itself takes the focus from the editor, and stays with its file
    if (!panel || !flickFile(editor?.document)) return;
    if (editor.document !== document) {
      document = editor.document;
      panel.title = `Statechart: ${document.uri.path.split("/").at(-1)}`;
      refresh();
      problems();
    }
    cursor();
  }

  async function reveal({ source, start, end }) {
    if (!document) return;
    // a closed file is opened again, where what was not saved is gone
    const shown = document.isClosed ? await vscode.workspace.openTextDocument(document.uri) : document;
    const same = shown.getText() === source;
    if (!same && shown === document) return;
    const selection = same ? new vscode.Range(start.line, start.character, end.line, end.character) : undefined;
    const editor = vscode.window.visibleTextEditors.find((one) => one.document === shown);
    await vscode.window.showTextDocument(shown, {
      viewColumn: editor?.viewColumn ?? vscode.ViewColumn.One,
      preserveFocus: true,
      selection,
    });
  }

  function received(message) {
    if (message?.about === "ready") {
      ready = true;
      refresh();
      problems();
      cursor();
      if (opening !== undefined) post({ about: "opened", text: opening });
      opening = undefined;
    } else if (message?.about === "reveal") {
      reveal(message).catch((error) => logError(`Failed to show the source: ${String(error)}`));
    } else if (message?.about === "simulate") {
      void simulate(message);
    } else if (message?.about === "ask") {
      void ask(message);
    } else if (message?.about === "drive") {
      void drive(message);
    }
  }

  function closed() {
    cancel();
    control.leave();
    for (const listener of listeners) listener.dispose();
    listeners = [];
    panel = undefined;
    document = undefined;
    ready = false;
    opening = undefined;
  }

  /** Goes through what `flick spec` found, beside the source that it is about. */
  async function open(chosen) {
    const told = (why) => void vscode.window.showErrorMessage(why);
    try {
      const active = vscode.window.activeTextEditor?.document;
      const uri = chosen ?? (active?.languageId === "json" ? active.uri : (await vscode.window.showOpenDialog({ title: "A result of flick spec" }))?.[0]);
      if (!uri) return;
      const name = uri.path.split("/").at(-1);
      const { size } = await vscode.workspace.fs.stat(uri);
      if (size > ANSWER_LIMIT) return told(`${name} is larger than 20 MB.`);
      const text = new TextDecoder().decode(await vscode.workspace.fs.readFile(uri));
      const module = machineOf(text);
      if (typeof module !== "string") return told(`${name} is no result of flick spec.`);
      // another project may have a module of this name: the one around the file is meant
      const found = await vscode.workspace.findFiles(`**/${module.replaceAll(".", "/")}.fl`, "**/node_modules/**");
      const near = (one) => shared(one.path, uri.path);
      const source = found.sort((one, other) => near(other) - near(one))[0];
      if (!source) return told(`${name} is about a machine of ${module}, which is not in this workspace.`);
      const shown = await vscode.workspace.openTextDocument(source);
      const beside = vscode.window.visibleTextEditors.find((one) => one.document === shown);
      await vscode.window.showTextDocument(shown, { viewColumn: beside?.viewColumn ?? vscode.ViewColumn.One });
      show();
      if (ready) post({ about: "opened", text });
      else opening = text;
    } catch (error) {
      told(`The result cannot be opened: ${reason(error)}`);
    }
  }

  function show() {
    const editor = vscode.window.activeTextEditor;
    if (panel) {
      panel.reveal(undefined, true);
      follow(editor);
      return;
    }
    if (!flickFile(editor?.document)) {
      void vscode.window.showInformationMessage("Open a Flick file to see its statechart.");
      return;
    }
    panel = vscode.window.createWebviewPanel(
      "flick.statechart",
      "Statechart",
      { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true },
      { enableScripts: true, retainContextWhenHidden: true, localResourceRoots: [vscode.Uri.joinPath(extensionUri, "dist")] },
    );
    const files = vscode.workspace.createFileSystemWatcher("**/*.fl");
    listeners = [
      files,
      // one that no editor has open may be changed by another program
      files.onDidChange(refresh),
      files.onDidCreate(refresh),
      files.onDidDelete(refresh),
      panel.webview.onDidReceiveMessage(received),
      panel.onDidDispose(closed),
      vscode.window.onDidChangeActiveTextEditor(follow),
      vscode.window.onDidChangeTextEditorSelection(({ textEditor }) => {
        if (textEditor.document === document) cursor();
      }),
      vscode.workspace.onDidChangeTextDocument(({ document: changed, contentChanges }) => {
        // another file may hold a machine that this one draws
        if (contentChanges.length && flickFile(changed)) refresh();
      }),
      vscode.languages.onDidChangeDiagnostics(({ uris }) => {
        if (document && uris.some((uri) => uri.toString() === document.uri.toString())) problems();
      }),
    ];
    panel.webview.html = page(panel.webview, extensionUri, vscode, vscode.env.language.startsWith("ru"));
    follow(editor);
  }

  return {
    show,
    open,
    connectionChanged: refresh,
    dispose() {
      panel?.dispose();
    },
  };
}

module.exports = { createStatechartView };
