// Zero-dependency HTTP reverse proxy for live Conduit independent-release
// migration and rollback tests (#1632).
//
// Serves static SPA bundles and proxies `/api/*` on the same origin
// (`http://127.0.0.1:<port>`), allowing `/api/*` upstreams and static SPA
// directories to flip atomically while already-open browser tabs remain loaded
// without reloading.
import { existsSync, readFileSync, statSync } from "node:fs";
import http from "node:http";
import { extname, join, resolve, sep } from "node:path";

const MIME_TYPES = Object.freeze({
  ".css": "text/css; charset=utf-8",
  ".gif": "image/gif",
  ".html": "text/html; charset=utf-8",
  ".ico": "image/x-icon",
  ".jpeg": "image/jpeg",
  ".jpg": "image/jpeg",
  ".js": "text/javascript; charset=utf-8",
  ".json": "application/json; charset=utf-8",
  ".map": "application/json; charset=utf-8",
  ".mjs": "text/javascript; charset=utf-8",
  ".png": "image/png",
  ".svg": "image/svg+xml",
  ".ttf": "font/ttf",
  ".txt": "text/plain; charset=utf-8",
  ".webp": "image/webp",
  ".woff": "font/woff",
  ".woff2": "font/woff2",
});

function normalizeUpstream(target) {
  const url = target instanceof URL ? new URL(target.toString()) : new URL(String(target));
  if (url.protocol !== "http:") {
    throw new Error(`Migration proxy only supports http:// upstreams, got ${url.protocol}`);
  }
  return url;
}

function contentTypeFor(filePath) {
  const ext = extname(filePath).toLowerCase();
  return MIME_TYPES[ext] ?? "application/octet-stream";
}

function isApiPath(pathname) {
  return pathname === "/api" || pathname.startsWith("/api/");
}

function acceptsHtml(req) {
  const accept = String(req.headers.accept ?? "");
  return accept.includes("text/html") || accept === "" || accept.includes("*/*");
}

function safeResolveStatic(staticDir, rawPath) {
  const pathOnly = rawPath.split(/[?#]/, 1)[0] ?? "/";
  let decoded;
  try {
    decoded = decodeURIComponent(pathOnly);
  } catch {
    return { status: 400, filePath: null };
  }
  if (decoded.includes("\0")) {
    return { status: 400, filePath: null };
  }
  const segments = decoded.split(/[\\/]/);
  if (segments.includes("..")) {
    return { status: 403, filePath: null };
  }
  const rel = decoded.replace(/^\/+/, "");
  const candidate = resolve(staticDir, rel);
  if (candidate !== staticDir && !candidate.startsWith(`${staticDir}${sep}`)) {
    return { status: 403, filePath: null };
  }
  return { status: 200, filePath: candidate };
}

function serveFile(req, res, filePath, staticRelease, generation) {
  const body = readFileSync(filePath);
  res.writeHead(200, {
    "content-type": contentTypeFor(filePath),
    "content-length": String(body.length),
    "cache-control": "no-store",
    "x-conduit-static-release": staticRelease,
    "x-conduit-proxy-gen": String(generation),
  });
  if (req.method === "HEAD") {
    res.end();
  } else {
    res.end(body);
  }
}

function serveStatic(req, res, rawUrl, pathname, snapshot) {
  if (req.method !== "GET" && req.method !== "HEAD") {
    res.writeHead(405, { "content-type": "text/plain; charset=utf-8", allow: "GET, HEAD" });
    res.end("Method Not Allowed");
    return;
  }

  const resolved = safeResolveStatic(snapshot.staticDir, rawUrl);
  if (resolved.status !== 200 || !resolved.filePath) {
    res.writeHead(resolved.status, { "content-type": "text/plain; charset=utf-8" });
    res.end(resolved.status === 403 ? "Forbidden" : "Bad Request");
    return;
  }

  let targetFile = resolved.filePath;
  if (existsSync(targetFile) && statSync(targetFile).isDirectory()) {
    targetFile = join(targetFile, "index.html");
  }
  if (existsSync(targetFile) && statSync(targetFile).isFile()) {
    serveFile(req, res, targetFile, snapshot.staticRelease, snapshot.generation);
    return;
  }

  const lastSegment = pathname.slice(pathname.lastIndexOf("/") + 1);
  const hasFileExtension = lastSegment.includes(".");
  const indexFile = join(snapshot.staticDir, "index.html");
  if (!hasFileExtension && acceptsHtml(req) && existsSync(indexFile) && statSync(indexFile).isFile()) {
    serveFile(req, res, indexFile, snapshot.staticRelease, snapshot.generation);
    return;
  }

  res.writeHead(404, {
    "content-type": "text/plain; charset=utf-8",
    "cache-control": "no-store",
    "x-conduit-static-release": snapshot.staticRelease,
  });
  res.end("Not Found");
}

/**
 * Create an atomically flippable same-origin reverse proxy for Conduit
 * independent-release migration and rollback scenarios.
 */
export function createMigrationProxy({
  host = "127.0.0.1",
  port = 0,
  apiUpstream,
  upstreamRelease = "initial",
  staticDir,
  staticRelease = "initial",
  onApiExchange = null,
}) {
  if (!apiUpstream) throw new Error("createMigrationProxy requires `apiUpstream`");
  if (!staticDir) throw new Error("createMigrationProxy requires `staticDir`");

  const upstreamAgent = new http.Agent({ keepAlive: false });
  const transitions = [];
  const apiTrace = [];
  let seq = 0;

  let state = Object.freeze({
    apiUpstream: normalizeUpstream(apiUpstream),
    upstreamRelease: String(upstreamRelease),
    staticDir: resolve(staticDir),
    staticRelease: String(staticRelease),
    generation: 1,
  });

  transitions.push({
    generation: state.generation,
    kind: "init",
    at: new Date().toISOString(),
    upstreamRelease: state.upstreamRelease,
    upstreamOrigin: state.apiUpstream.origin,
    staticRelease: state.staticRelease,
    staticDir: state.staticDir,
  });

  const server = http.createServer((req, res) => {
    // Snapshot routing state once so in-flight requests finish on the upstream
    // they started on while subsequent requests atomically see any new flip.
    const snapshot = state;
    const rawUrl = req.url ?? "/";
    let parsedUrl;
    try {
      parsedUrl = new URL(rawUrl, "http://127.0.0.1");
    } catch {
      res.writeHead(400, { "content-type": "text/plain; charset=utf-8" });
      res.end("Bad Request");
      return;
    }

    if (!isApiPath(parsedUrl.pathname)) {
      serveStatic(req, res, rawUrl, parsedUrl.pathname, snapshot);
      return;
    }

    const requestSeq = ++seq;
    const startedAt = Date.now();
    const target = snapshot.apiUpstream;
    const upstreamHeaders = {
      ...req.headers,
      host: target.host,
      connection: "close",
    };

    const upstreamReq = http.request(
      {
        protocol: target.protocol,
        hostname: target.hostname,
        port: target.port || 80,
        method: req.method,
        path: `${parsedUrl.pathname}${parsedUrl.search}`,
        headers: upstreamHeaders,
        agent: upstreamAgent,
      },
      (upstreamRes) => {
        const status = upstreamRes.statusCode ?? 502;
        const responseHeaders = {
          ...upstreamRes.headers,
          "x-conduit-upstream": snapshot.upstreamRelease,
          "x-conduit-proxy-gen": String(snapshot.generation),
        };
        delete responseHeaders["transfer-encoding"];
        if (upstreamRes.headers["transfer-encoding"]) {
          responseHeaders["transfer-encoding"] = upstreamRes.headers["transfer-encoding"];
        }
        res.writeHead(status, responseHeaders);
        upstreamRes.pipe(res);

        const record = {
          seq: requestSeq,
          generation: snapshot.generation,
          upstreamRelease: snapshot.upstreamRelease,
          method: req.method ?? "GET",
          pathname: parsedUrl.pathname,
          status,
          durationMs: Date.now() - startedAt,
        };
        apiTrace.push(record);
        if (typeof onApiExchange === "function") {
          try {
            onApiExchange(record);
          } catch {
            // Diagnostic hooks must never break live HTTP proxying.
          }
        }
      },
    );

    upstreamReq.on("error", (err) => {
      const record = {
        seq: requestSeq,
        generation: snapshot.generation,
        upstreamRelease: snapshot.upstreamRelease,
        method: req.method ?? "GET",
        pathname: parsedUrl.pathname,
        status: 502,
        durationMs: Date.now() - startedAt,
        error: err.code ?? err.message,
      };
      apiTrace.push(record);
      if (!res.headersSent) {
        const payload = JSON.stringify({ error: "upstream_unavailable" });
        res.writeHead(502, {
          "content-type": "application/json; charset=utf-8",
          "content-length": String(Buffer.byteLength(payload)),
          "x-conduit-upstream": snapshot.upstreamRelease,
          "x-conduit-proxy-gen": String(snapshot.generation),
        });
        res.end(payload);
      } else if (!res.writableEnded) {
        res.destroy();
      }
    });

    req.on("aborted", () => {
      upstreamReq.destroy();
    });
    res.on("close", () => {
      if (!res.writableEnded) {
        upstreamReq.destroy();
      }
    });

    req.pipe(upstreamReq);
  });

  let boundAddress = null;

  return {
    start() {
      return new Promise((resolveStart, rejectStart) => {
        server.once("error", rejectStart);
        server.listen(port, host, () => {
          server.removeListener("error", rejectStart);
          const addr = server.address();
          if (!addr || typeof addr === "string") {
            rejectStart(new Error("Migration proxy failed to bind TCP port"));
            return;
          }
          boundAddress = { host, port: addr.port, url: `http://${host}:${addr.port}` };
          resolveStart({ ...boundAddress });
        });
      });
    },

    setApiUpstream(nextUpstream, nextRelease) {
      const normalized = normalizeUpstream(nextUpstream);
      const prev = state;
      const next = Object.freeze({
        ...prev,
        apiUpstream: normalized,
        upstreamRelease: String(nextRelease ?? prev.upstreamRelease),
        generation: prev.generation + 1,
      });
      state = next;
      transitions.push({
        generation: next.generation,
        kind: "api_upstream_flip",
        at: new Date().toISOString(),
        from: { upstreamRelease: prev.upstreamRelease, upstreamOrigin: prev.apiUpstream.origin },
        to: { upstreamRelease: next.upstreamRelease, upstreamOrigin: next.apiUpstream.origin },
      });
      return this.getState();
    },

    setStaticDir(nextDir, nextRelease) {
      const resolvedDir = resolve(nextDir);
      const prev = state;
      const next = Object.freeze({
        ...prev,
        staticDir: resolvedDir,
        staticRelease: String(nextRelease ?? prev.staticRelease),
        generation: prev.generation + 1,
      });
      state = next;
      transitions.push({
        generation: next.generation,
        kind: "static_dir_flip",
        at: new Date().toISOString(),
        from: { staticRelease: prev.staticRelease, staticDir: prev.staticDir },
        to: { staticRelease: next.staticRelease, staticDir: next.staticDir },
      });
      return this.getState();
    },

    getState() {
      return {
        url: boundAddress?.url ?? null,
        generation: state.generation,
        upstreamRelease: state.upstreamRelease,
        upstreamOrigin: state.apiUpstream.origin,
        staticRelease: state.staticRelease,
        staticDir: state.staticDir,
      };
    },

    getTransitions() {
      return transitions.map((entry) => ({ ...entry }));
    },

    getApiTrace() {
      return apiTrace.map((entry) => ({ ...entry }));
    },

    close() {
      return new Promise((resolveClose) => {
        upstreamAgent.destroy();
        if (!server.listening) {
          resolveClose();
          return;
        }
        server.close(() => resolveClose());
        server.closeIdleConnections?.();
        server.closeAllConnections?.();
      });
    },
  };
}
