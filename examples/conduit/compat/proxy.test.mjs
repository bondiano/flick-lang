// Unit tests for the zero-dependency migration reverse proxy (#1632).
import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import http from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

import { createMigrationProxy } from "./proxy.mjs";

function startStubApi(handler) {
  return new Promise((resolveStart, rejectStart) => {
    const srv = http.createServer(handler);
    srv.once("error", rejectStart);
    srv.listen(0, "127.0.0.1", () => {
      const addr = srv.address();
      resolveStart({
        url: `http://127.0.0.1:${addr.port}`,
        close: () =>
          new Promise((resolveClose) => {
            srv.close(() => resolveClose());
            srv.closeAllConnections?.();
          }),
      });
    });
  });
}

test("proxy flips /api/* upstreams and static dirs atomically on the same origin", async () => {
  const root = mkdtempSync(join(tmpdir(), "conduit-proxy-test-"));
  const staticV1 = join(root, "v1");
  const staticV2 = join(root, "v2-client");
  mkdirSync(join(staticV1, "assets"), { recursive: true });
  mkdirSync(join(staticV2, "assets"), { recursive: true });
  writeFileSync(join(staticV1, "index.html"), "<!doctype html><div id='app'>v1</div>");
  writeFileSync(join(staticV1, "assets/app.js"), "window.__ver='v1';");
  writeFileSync(join(staticV2, "index.html"), "<!doctype html><div id='app'>v2-client</div>");
  writeFileSync(join(staticV2, "assets/app.js"), "window.__ver='v2-client';");

  let releaseSlowRequest;
  const slowRequestStarted = new Promise((r) => {
    releaseSlowRequest = r;
  });
  let finishSlowRequest;
  const slowRequestGate = new Promise((r) => {
    finishSlowRequest = r;
  });

  const apiV1 = await startStubApi((req, res) => {
    if (req.url === "/api/slow") {
      releaseSlowRequest();
      slowRequestGate.then(() => {
        res.writeHead(200, { "content-type": "application/json" });
        res.end(JSON.stringify({ servedBy: "v1-inflight" }));
      });
      return;
    }
    if (req.url === "/api/tags") {
      res.writeHead(200, { "content-type": "application/json" });
      res.end(JSON.stringify({ tags: ["initial-v1"] }));
      return;
    }
    res.writeHead(404, { "content-type": "application/json" });
    res.end(JSON.stringify({ error: "not_found" }));
  });

  const apiV2Bridge = await startStubApi((req, res) => {
    if (req.url === "/api/tags") {
      res.writeHead(200, { "content-type": "application/json" });
      res.end(JSON.stringify({ tags: ["initial-v1", "after-upgrade"] }));
      return;
    }
    if (req.url === "/api/v2/tags") {
      res.writeHead(200, { "content-type": "application/json" });
      res.end(JSON.stringify({ items: ["initial-v1", "after-upgrade"] }));
      return;
    }
    res.writeHead(404, { "content-type": "application/json" });
    res.end(JSON.stringify({ error: "not_found" }));
  });

  const proxy = createMigrationProxy({
    apiUpstream: apiV1.url,
    upstreamRelease: "v1",
    staticDir: staticV1,
    staticRelease: "v1",
  });

  try {
    const { url } = await proxy.start();

    // 1. Initial static SPA + /api/tags served from v1
    const homeV1 = await fetch(`${url}/`, { headers: { accept: "text/html" } });
    assert.equal(homeV1.status, 200);
    assert.equal(homeV1.headers.get("cache-control"), "no-store");
    assert.equal(homeV1.headers.get("x-conduit-static-release"), "v1");
    assert.match(await homeV1.text(), /v1/);

    // SPA client route falls back to index.html
    const spaRoute = await fetch(`${url}/editor`, { headers: { accept: "text/html" } });
    assert.equal(spaRoute.status, 200);
    assert.match(await spaRoute.text(), /v1/);

    // Missing asset file with extension returns 404 rather than HTML
    const missingJs = await fetch(`${url}/assets/does-not-exist.js`);
    assert.equal(missingJs.status, 404);

    // Path traversal is refused (raw HTTP so URL normalization cannot hide `..`)
    const traversalStatus = await new Promise((resolveStatus, rejectStatus) => {
      const target = new URL(url);
      const req = http.request(
        { hostname: target.hostname, port: target.port, path: "/%2e%2e/%2e%2e/etc/passwd", method: "GET" },
        (res) => {
          res.resume();
          resolveStatus(res.statusCode);
        },
      );
      req.on("error", rejectStatus);
      req.end();
    });
    assert.equal(traversalStatus, 403);

    const tags1 = await fetch(`${url}/api/tags`);
    assert.equal(tags1.status, 200);
    assert.equal(tags1.headers.get("x-conduit-upstream"), "v1");
    assert.deepEqual(await tags1.json(), { tags: ["initial-v1"] });

    // 2. Start an in-flight request against v1, flip atomically to v2-bridge,
    // verify the in-flight request completes on v1 while new requests hit v2-bridge.
    const slowPromise = fetch(`${url}/api/slow`);
    await slowRequestStarted;

    proxy.setApiUpstream(apiV2Bridge.url, "v2-bridge");

    const tags2 = await fetch(`${url}/api/tags`);
    assert.equal(tags2.status, 200);
    assert.equal(tags2.headers.get("x-conduit-upstream"), "v2-bridge");
    assert.deepEqual(await tags2.json(), { tags: ["initial-v1", "after-upgrade"] });

    const tagsV2 = await fetch(`${url}/api/v2/tags`);
    assert.equal(tagsV2.status, 200);
    assert.equal(tagsV2.headers.get("x-conduit-upstream"), "v2-bridge");
    assert.deepEqual(await tagsV2.json(), { items: ["initial-v1", "after-upgrade"] });

    finishSlowRequest();
    const slowRes = await slowPromise;
    assert.equal(slowRes.status, 200);
    assert.equal(slowRes.headers.get("x-conduit-upstream"), "v1");
    assert.deepEqual(await slowRes.json(), { servedBy: "v1-inflight" });

    // 3. Flip staticDir independently to v2-client on the exact same origin
    proxy.setStaticDir(staticV2, "v2-client");
    const homeV2 = await fetch(`${url}/`, { headers: { accept: "text/html" } });
    assert.equal(homeV2.status, 200);
    assert.equal(homeV2.headers.get("x-conduit-static-release"), "v2-client");
    assert.match(await homeV2.text(), /v2-client/);

    // 4. Stopping apiV1 does not affect proxying to apiV2Bridge
    await apiV1.close();
    const afterStop = await fetch(`${url}/api/v2/tags`);
    assert.equal(afterStop.status, 200);
    assert.equal(afterStop.headers.get("x-conduit-upstream"), "v2-bridge");

    const transitions = proxy.getTransitions();
    assert.equal(transitions.length, 3);
    assert.equal(transitions[0].kind, "init");
    assert.equal(transitions[1].kind, "api_upstream_flip");
    assert.equal(transitions[1].to.upstreamRelease, "v2-bridge");
    assert.equal(transitions[2].kind, "static_dir_flip");
    assert.equal(transitions[2].to.staticRelease, "v2-client");

    const trace = proxy.getApiTrace();
    assert.ok(trace.some((e) => e.pathname === "/api/tags" && e.upstreamRelease === "v1" && e.status === 200));
    assert.ok(trace.some((e) => e.pathname === "/api/tags" && e.upstreamRelease === "v2-bridge" && e.status === 200));
    assert.ok(trace.some((e) => e.pathname === "/api/v2/tags" && e.upstreamRelease === "v2-bridge" && e.status === 200));
  } finally {
    await proxy.close();
    await apiV1.close();
    await apiV2Bridge.close();
    rmSync(root, { recursive: true, force: true });
  }
});
