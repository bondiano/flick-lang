// Content-Length JSON-RPC transport and project endpoint discovery for `flick repl --listen`.
const crypto = require("node:crypto");
const fs = require("node:fs");
const net = require("node:net");
const os = require("node:os");
const path = require("node:path");
const { spawn } = require("node:child_process");

const HEADER_SEP_CRLF = Buffer.from("\r\n\r\n");
const HEADER_SEP_LF = Buffer.from("\n\n");

function encodeFrame(message) {
  const body = Buffer.from(JSON.stringify(message), "utf8");
  const header = Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, "ascii");
  return Buffer.concat([header, body]);
}

class FrameDecoder {
  constructor() {
    this.buffer = Buffer.alloc(0);
    this.expectedLength = null;
  }

  push(chunk) {
    const buf = Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk, "utf8");
    this.buffer = this.buffer.length === 0 ? buf : Buffer.concat([this.buffer, buf]);
    const messages = [];

    while (true) {
      if (this.expectedLength === null) {
        const sepCrlf = this.buffer.indexOf(HEADER_SEP_CRLF);
        const sepLf = this.buffer.indexOf(HEADER_SEP_LF);
        let sepIdx = -1;
        let sepLen = 0;
        if (sepCrlf !== -1 && (sepLf === -1 || sepCrlf < sepLf)) {
          sepIdx = sepCrlf;
          sepLen = 4;
        } else if (sepLf !== -1) {
          sepIdx = sepLf;
          sepLen = 2;
        }
        if (sepIdx === -1) {
          break;
        }
        const headerText = this.buffer.subarray(0, sepIdx).toString("ascii");
        this.buffer = this.buffer.subarray(sepIdx + sepLen);
        const match = /content-length:\s*(\d+)/i.exec(headerText);
        if (!match) {
          throw new Error(`Missing Content-Length header in REPL frame: ${headerText}`);
        }
        this.expectedLength = Number.parseInt(match[1], 10);
      }

      if (this.buffer.length < this.expectedLength) {
        break;
      }
      const bodyBytes = this.buffer.subarray(0, this.expectedLength);
      this.buffer = this.buffer.subarray(this.expectedLength);
      this.expectedLength = null;
      messages.push(JSON.parse(bodyBytes.toString("utf8")));
    }

    return messages;
  }
}

function canonicalizeDir(dirPath) {
  try {
    return fs.realpathSync(dirPath);
  } catch {
    return path.resolve(dirPath);
  }
}

function findProjectRoot(startPath) {
  let current = startPath ? path.resolve(startPath) : process.cwd();
  try {
    if (fs.existsSync(current) && fs.statSync(current).isFile()) {
      current = path.dirname(current);
    }
  } catch {
    // Keep current if stat fails.
  }

  let cursor = current;
  while (true) {
    if (fs.existsSync(path.join(cursor, "flick.toml"))) {
      return canonicalizeDir(cursor);
    }
    const parent = path.dirname(cursor);
    if (parent === cursor) {
      return canonicalizeDir(current);
    }
    cursor = parent;
  }
}

function projectEndpointDir(env = process.env) {
  const xdg = env.XDG_CACHE_HOME;
  const localAppData = env.LOCALAPPDATA;
  const home = env.HOME;
  let base;
  if (xdg && xdg.length > 0) {
    base = path.join(xdg, "flick");
  } else if (localAppData && localAppData.length > 0) {
    base = path.join(localAppData, "flick");
  } else if (home && home.length > 0) {
    base = path.join(home, ".cache", "flick");
  } else {
    base = path.join(os.tmpdir(), "flick");
  }
  return path.join(base, "repl");
}

function projectKey(canonicalRoot) {
  return crypto.createHash("sha256").update(Buffer.from(canonicalRoot, "utf8")).digest("hex").slice(0, 16);
}

function defaultSocketPath(canonicalRoot, env = process.env) {
  return path.join(projectEndpointDir(env), `session-${projectKey(canonicalRoot)}.sock`);
}

function defaultDiscoveryPath(canonicalRoot, env = process.env) {
  return path.join(projectEndpointDir(env), `session-${projectKey(canonicalRoot)}.json`);
}

function parseTcpAddr(addr) {
  const trimmed = String(addr || "").trim();
  const lastColon = trimmed.lastIndexOf(":");
  if (lastColon <= 0) {
    throw new Error(`Invalid REPL TCP address: ${addr}`);
  }
  const host = trimmed.slice(0, lastColon).replace(/^\[|\]$/g, "");
  const port = Number.parseInt(trimmed.slice(lastColon + 1), 10);
  if (!Number.isInteger(port) || port <= 0) {
    throw new Error(`Invalid REPL TCP port: ${addr}`);
  }
  return { host, port };
}

function tryConnectStream(connectOptions) {
  return new Promise((resolve, reject) => {
    const socket = net.createConnection(connectOptions);
    const onError = (err) => {
      socket.removeListener("connect", onConnect);
      socket.destroy();
      reject(err);
    };
    const onConnect = () => {
      socket.removeListener("error", onError);
      resolve(socket);
    };
    socket.once("error", onError);
    socket.once("connect", onConnect);
  });
}

// A `watch/changed` notification or a `watch/*` reply replaces the watches a
// client shows only when its `seq` is newer than the snapshot already applied.
function newerWatchSnapshot(current, incoming) {
  if (!incoming || typeof incoming.seq !== "number") return current;
  return current && current.seq >= incoming.seq ? current : incoming;
}

class ReplConnection {
  constructor(options = {}) {
    this.projectRoot = options.projectRoot ? canonicalizeDir(options.projectRoot) : canonicalizeDir(process.cwd());
    this.command = options.command || process.env.FLICK_BIN || "flick";
    this.extraArgs = Array.isArray(options.extraArgs) ? options.extraArgs : [];
    this.env = options.env || process.env;
    this.socketPath = options.socketPath ?? defaultSocketPath(this.projectRoot, this.env);
    this.discoveryPath = options.discoveryPath ?? defaultDiscoveryPath(this.projectRoot, this.env);
    this.preferStdio = Boolean(options.preferStdio);
    this.spawnImpl = options.spawn || spawn;

    this.decoder = new FrameDecoder();
    this.nextId = 1;
    this.pending = new Map();
    this.notificationListeners = new Set();
    this.closeListeners = new Set();
    this.stderrListeners = new Set();

    this.transportKind = null;
    this.socket = null;
    this.child = null;
    this.writer = null;
    this.connected = false;
    this.closed = false;
  }

  onNotification(listener) {
    this.notificationListeners.add(listener);
    return { dispose: () => this.notificationListeners.delete(listener) };
  }

  onClose(listener) {
    this.closeListeners.add(listener);
    return { dispose: () => this.closeListeners.delete(listener) };
  }

  onStderr(listener) {
    this.stderrListeners.add(listener);
    return { dispose: () => this.stderrListeners.delete(listener) };
  }

  async connect() {
    if (this.connected) {
      return;
    }
    this.closed = false;

    if (!this.preferStdio) {
      // 1. Try existing project Unix domain socket on Unix platforms.
      if (process.platform !== "win32" && this.socketPath && fs.existsSync(this.socketPath)) {
        try {
          const sock = await tryConnectStream({ path: this.socketPath });
          this._attachSocket(sock, "unix");
          return;
        } catch {
          // Stale or unreachable socket; fall through to TCP discovery / stdio.
        }
      }

      // 2. Try existing localhost TCP discovery file + bearer token auth.
      if (this.discoveryPath && fs.existsSync(this.discoveryPath)) {
        try {
          const raw = fs.readFileSync(this.discoveryPath, "utf8");
          const disc = JSON.parse(raw);
          if (disc && typeof disc.addr === "string") {
            const { host, port } = parseTcpAddr(disc.addr);
            const sock = await tryConnectStream({ host, port });
            this._attachSocket(sock, "tcp");
            if (typeof disc.token === "string" && disc.token.length > 0) {
              await this.request("auth", { token: disc.token });
            }
            return;
          }
        } catch {
          this._teardownTransport();
        }
      }
    }

    // 3. Fallback: spawn `flick repl --listen stdio` in projectRoot.
    const args = [];
    if (fs.existsSync(path.join(this.projectRoot, "flick.toml"))) {
      args.push("--project", this.projectRoot);
    }
    args.push("repl", "--listen", "stdio", ...this.extraArgs);

    const child = this.spawnImpl(this.command, args, {
      cwd: this.projectRoot,
      env: this.env,
      stdio: ["pipe", "pipe", "pipe"],
    });
    this._attachChild(child);
  }

  /** Connects to `endpoint` and to nothing else. */
  async open(endpoint, token) {
    this.closed = false;
    const socket = await tryConnectStream(endpoint);
    if (this.closed) {
      socket.destroy();
      throw new Error("the connection was closed before it opened");
    }
    this._attachSocket(socket, endpoint.path ? "unix" : "tcp");
    if (token) await this.request("auth", { token });
  }

  _attachSocket(socket, kind) {
    this.socket = socket;
    this.writer = socket;
    this.transportKind = kind;
    this.connected = true;

    socket.on("data", (chunk) => this._handleData(chunk));
    socket.on("error", (err) => this._handleClose(err));
    socket.on("close", () => this._handleClose(null));
  }

  _attachChild(child) {
    this.child = child;
    this.writer = child.stdin;
    this.transportKind = "stdio";
    this.connected = true;

    child.stdout.on("data", (chunk) => this._handleData(chunk));
    child.stderr?.on("data", (chunk) => {
      const text = chunk.toString("utf8");
      for (const listener of [...this.stderrListeners]) {
        listener(text);
      }
    });
    child.on("error", (err) => this._handleClose(err));
    child.on("exit", (code, signal) => {
      const reason = code === 0 || this.closed ? null : new Error(`REPL server exited (${signal ?? code})`);
      this._handleClose(reason);
    });
  }

  _handleData(chunk) {
    let frames;
    try {
      frames = this.decoder.push(chunk);
    } catch (err) {
      this._handleClose(err);
      return;
    }

    for (const msg of frames) {
      if (msg && Object.prototype.hasOwnProperty.call(msg, "id") && msg.id !== null && msg.id !== undefined) {
        const entry = this.pending.get(msg.id);
        if (entry) {
          this.pending.delete(msg.id);
          if (msg.error) {
            const err = new Error(msg.error.message || "REPL RPC error");
            err.code = msg.error.code;
            entry.reject(err);
          } else {
            entry.resolve(msg.result);
          }
        }
      } else if (msg?.error) {
        // the server refuses the connection itself
        this._handleClose(new Error(msg.error.message || "REPL connection refused"));
      } else if (msg && typeof msg.method === "string") {
        for (const listener of [...this.notificationListeners]) {
          listener({ method: msg.method, params: msg.params ?? {} });
        }
      }
    }
  }

  _handleClose(err) {
    const wasConnected = this.connected;
    this.connected = false;
    this.closed = true;
    const error = err || new Error("REPL connection closed");
    for (const [, entry] of this.pending) {
      entry.reject(error);
    }
    this.pending.clear();
    if (wasConnected) {
      for (const listener of [...this.closeListeners]) {
        listener(err);
      }
    }
  }

  _teardownTransport() {
    this.connected = false;
    if (this.socket) {
      try {
        this.socket.destroy();
      } catch {}
      this.socket = null;
    }
    if (this.child) {
      try {
        this.child.stdin?.end();
      } catch {}
      this.child = null;
    }
    this.writer = null;
  }

  request(method, params = {}) {
    if (!this.connected || !this.writer) {
      return Promise.reject(new Error("REPL connection is not open"));
    }
    const id = this.nextId++;
    const payload = encodeFrame({ jsonrpc: "2.0", id, method, params });
    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
      try {
        this.writer.write(payload, (err) => {
          if (err) {
            this.pending.delete(id);
            reject(err);
          }
        });
      } catch (err) {
        this.pending.delete(id);
        reject(err);
      }
    });
  }

  interrupt() {
    return this.request("interrupt", {});
  }

  async close() {
    if (this.closed && !this.socket && !this.child) {
      return;
    }
    this.closed = true;
    const child = this.child;
    if (child && this.connected && this.transportKind === "stdio") {
      try {
        await Promise.race([
          this.request("shutdown", {}),
          new Promise((resolve) => setTimeout(resolve, 1000)),
        ]);
      } catch {}
    }
    if (this.socket) {
      try {
        this.socket.end();
        this.socket.destroy();
      } catch {}
      this.socket = null;
    }
    if (child) {
      try {
        child.stdin?.end();
      } catch {}
      if (child.exitCode === null && !child.killed) {
        try {
          child.kill("SIGTERM");
        } catch {}
      }
      this.child = null;
    }
    this.writer = null;
    this._handleClose(null);
  }
}

module.exports = {
  encodeFrame,
  FrameDecoder,
  findProjectRoot,
  projectEndpointDir,
  projectKey,
  defaultSocketPath,
  defaultDiscoveryPath,
  parseTcpAddr,
  newerWatchSnapshot,
  ReplConnection,
};
