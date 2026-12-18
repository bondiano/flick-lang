// Minimal in-memory VS Code API mock shared by REPL extension tests (`#1024`).

export function createMockVscode() {
  class FakeEventEmitter {
    listeners = new Set();
    event = (fn) => {
      this.listeners.add(fn);
      return { dispose: () => this.listeners.delete(fn) };
    };
    fire(v) {
      for (const fn of [...this.listeners]) fn(v);
    }
    dispose() {
      this.listeners.clear();
    }
  }

  const documentChanged = new FakeEventEmitter();
  const documentClosed = new FakeEventEmitter();
  const activeEditorChanged = new FakeEventEmitter();
  const channels = [];
  const statusBars = [];
  const diagnosticCollections = [];
  const decorationTypes = [];
  const infoMessages = [];

  class FakeRange {
    constructor(sl, sc, el, ec) {
      this.start = { line: sl, character: sc };
      this.end = { line: el, character: ec };
    }
  }

  class FakeDiagnostic {
    constructor(range, message, severity) {
      this.range = range;
      this.message = message;
      this.severity = severity;
    }
  }

  class FakeDiagnosticCollection {
    constructor(name) {
      this.name = name;
      this.entries = new Map();
      this.disposed = false;
    }
    set(uri, items) {
      this.entries.set(uri.toString(), items);
    }
    delete(uri) {
      this.entries.delete(uri.toString());
    }
    clear() {
      this.entries.clear();
    }
    get(uri) {
      return this.entries.get(uri.toString()) ?? [];
    }
    dispose() {
      this.disposed = true;
      this.entries.clear();
    }
  }

  const vscode = {
    StatusBarAlignment: { Left: 1, Right: 2 },
    DiagnosticSeverity: { Error: 0, Warning: 1, Information: 2, Hint: 3 },
    ThemeColor: class {
      constructor(id) {
        this.id = id;
      }
    },
    Range: FakeRange,
    Diagnostic: FakeDiagnostic,
    Uri: {
      file(fsPath) {
        return { scheme: "file", fsPath, toString: () => `file://${fsPath}` };
      },
    },
    window: {
      activeTextEditor: undefined,
      visibleTextEditors: [],
      onDidChangeActiveTextEditor: activeEditorChanged.event,
      createOutputChannel(name) {
        const ch = {
          name,
          lines: [],
          shown: false,
          disposed: false,
          appendLine(line) {
            this.lines.push(line);
          },
          show() {
            this.shown = true;
          },
          dispose() {
            this.disposed = true;
          },
        };
        channels.push(ch);
        return ch;
      },
      createStatusBarItem(id, alignment, priority) {
        const item = {
          id,
          alignment,
          priority,
          text: "",
          tooltip: "",
          command: undefined,
          visible: false,
          disposed: false,
          show() {
            this.visible = true;
          },
          dispose() {
            this.disposed = true;
          },
        };
        statusBars.push(item);
        return item;
      },
      createTextEditorDecorationType(options) {
        const deco = { options, disposed: false, dispose() { this.disposed = true; } };
        decorationTypes.push(deco);
        return deco;
      },
      showInformationMessage(msg) {
        infoMessages.push(msg);
      },
    },
    languages: {
      createDiagnosticCollection(name) {
        const col = new FakeDiagnosticCollection(name);
        diagnosticCollections.push(col);
        return col;
      },
    },
    workspace: {
      workspaceFolders: [],
      onDidChangeTextDocument: documentChanged.event,
      onDidCloseTextDocument: documentClosed.event,
    },
  };

  function makeEditor(filePath, content, cursorLine = 0, selection = null) {
    const uri = vscode.Uri.file(filePath);
    let text = content;
    const doc = {
      uri,
      languageId: "flick",
      get lineCount() {
        return text.split("\n").length;
      },
      getText(range) {
        if (!range) return text;
        const lines = text.split("\n");
        if (range.start.line === range.end.line) {
          return (lines[range.start.line] ?? "").slice(range.start.character, range.end.character);
        }
        const parts = [(lines[range.start.line] ?? "").slice(range.start.character)];
        for (let l = range.start.line + 1; l < range.end.line; l++) parts.push(lines[l] ?? "");
        parts.push((lines[range.end.line] ?? "").slice(0, range.end.character));
        return parts.join("\n");
      },
      lineAt(line) {
        const lines = text.split("\n");
        if (!Number.isInteger(line) || line < 0 || line >= lines.length) {
          throw new RangeError(`Illegal value for line: ${line}`);
        }
        return { text: lines[line] };
      },
      setText(next) {
        text = next;
      },
    };
    const decorations = new Map();
    const editor = {
      document: doc,
      selection: selection || {
        isEmpty: true,
        active: { line: cursorLine, character: 0 },
        start: { line: cursorLine, character: 0 },
        end: { line: cursorLine, character: 0 },
      },
      decorations,
      setDecorations(type, items) {
        decorations.set(type, items);
      },
    };
    vscode.window.activeTextEditor = editor;
    vscode.window.visibleTextEditors = [editor];
    return editor;
  }

  return {
    vscode,
    channels,
    statusBars,
    diagnosticCollections,
    decorationTypes,
    infoMessages,
    makeEditor,
    fireDocChange(document) {
      documentChanged.fire({ document, contentChanges: [{ text: " " }] });
    },
    fireDocClose(document) {
      documentClosed.fire(document);
    },
  };
}
