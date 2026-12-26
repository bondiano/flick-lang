// Worker wrappers, HTTP asset routes, and Chromium/Node evaluation runner for playground-bench.
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { createServer } from "node:http";
import { createRequire, stripTypeScriptTypes } from "node:module";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { Worker as NodeWorker } from "node:worker_threads";

export const PRELUDE_FIXTURE = [
  "// Prelude-only program with zero official-package dependencies.",
  "module Main exposing (answer, double, main)",
  "",
  "double : Int -> Int",
  "let double x = x * 2",
  "",
  "answer : Int",
  "let answer = double 21",
  "",
  "main : Unit ->{} Unit",
  "let main () = ignore answer",
  "",
].join("\n");

const dataUrl = (source) => `data:text/javascript;base64,${Buffer.from(source).toString("base64")}`;

export function createHarness({ root, playgroundDir, wasmDirectory, workerSource, engine }) {
  let worker = stripTypeScriptTypes(workerSource);
  const wasmUrl = pathToFileURL(path.join(wasmDirectory, "flick_wasm.js")).href;
  const sourceUrl = (file) => JSON.stringify(pathToFileURL(path.join(playgroundDir, file)).href);
  const savedPath = path.join(wasmDirectory, "builtin-interfaces.json");
  if (engine === "node") {
    worker = worker
      .replace('"./wasm/flick_wasm.js"', JSON.stringify(wasmUrl))
      // the preamble installs the saved interfaces
      .replace('import { loadCompiler } from "./builtin-interfaces.ts";', "const loadCompiler = (init) => init();")
      .replaceAll(/"\.\/([\w-]+\.ts)"/g, (_, file) => sourceUrl(file))
      .replaceAll("import.meta.url", sourceUrl("compiler.worker.ts"));
  }
  const wasmBytes = readFileSync(path.join(wasmDirectory, "flick_wasm_bg.wasm"));
  const backendAssetPath = (name) => {
    const local = path.join(wasmDirectory, name);
    return existsSync(local) ? local : path.join(root, "backends/js/package", name);
  };
  const backendPinPath = backendAssetPath("backend.json");
  const backendWasmPath = backendAssetPath("component.wasm");
  const backendPinBytes = readFileSync(backendPinPath);
  const backendWasmBytes = readFileSync(backendWasmPath);

  const backendWorkerPath = pathToFileURL(path.join(playgroundDir, "backend.worker.ts")).href;
  const nodeBackendWrapper = `
import { parentPort } from "node:worker_threads";
import { readFileSync } from "node:fs";
const assets = {
  "backend.json": ${JSON.stringify(backendPinPath)},
  "component.wasm": ${JSON.stringify(backendWasmPath)},
};
globalThis.self = globalThis;
globalThis.addEventListener ??= () => {};
const realFetch = globalThis.fetch;
globalThis.fetch = async (url, init) => {
  const href = String(url);
  for (const [name, filePath] of Object.entries(assets)) {
    if (href.endsWith("/" + name) || href.endsWith(name)) {
      return new Response(readFileSync(filePath), { status: 200 });
    }
  }
  return realFetch(url, init);
};
globalThis.onmessage = null;
globalThis.onmessageerror = null;
globalThis.postMessage = (message, options) => {
  const transfer = Array.isArray(options) ? options : options?.transfer;
  parentPort.postMessage(message, transfer);
};
await import(${JSON.stringify(backendWorkerPath)});
// after the import: a message before it would find no handler
parentPort.on("message", ({ message, ports }) => globalThis.onmessage({ data: message, ports }));
`;

  // The production worker still handles every request. This wrapper observes
  // exported WASM calls and its reply; it does not implement a mock compiler.
  const preamble = engine === "node" ? `
import { parentPort } from "node:worker_threads";
import { existsSync, readFileSync } from "node:fs";
import * as compiler from ${JSON.stringify(wasmUrl)};
const { default: init, Session } = compiler;
globalThis.onmessage = null;
globalThis.onmessageerror = null;
globalThis.postMessage = (message) => parentPort.postMessage(message);
parentPort.on("message", ({ message, ports }) => globalThis.onmessage({ data: message, ports }));
const wasm = await init({ module_or_path: readFileSync(${JSON.stringify(path.join(wasmDirectory, "flick_wasm_bg.wasm"))}) });
const saved = ${JSON.stringify(savedPath)};
if (existsSync(saved)) compiler.install_builtin_interfaces?.(readFileSync(saved));
` : `import init, { Session } from "/wasm/flick_wasm.js"; const wasm = await init();`;

  const workerUrl = engine === "node"
    ? dataUrl(worker)
    : "/compiler.worker.js";
  const wrapper = `${preamble}
let calls = [];
let stages = [];
let stack = [];
let started = 0;
// Only the optional stages.patch build imports this function. Production
// builds have no stage hooks and report an empty stages array.
globalThis.__flickBenchMark = (id, enter) => {
  const now = performance.now();
  if (enter) stack.push({ id, at: now, children: 0 });
  else {
    const stage = stack.pop();
    if (stage?.id !== id) throw new Error("unbalanced compiler stage");
    const inclusiveMs = now - stage.at;
    stages.push({ id, inclusiveMs, exclusiveMs: inclusiveMs - stage.children });
    if (stack.length) stack[stack.length - 1].children += inclusiveMs;
  }
};
for (const name of ["select_packages", "update", "prepare_emit", "finish_emit_with_bytes", "emit", "emit_declarations"]) {
  const original = Session.prototype[name];
  if (!original) continue;
  Session.prototype[name] = function (...args) {
    const at = performance.now();
    const result = original.apply(this, args);
    calls.push({ name, ms: performance.now() - at });
    return result;
  };
}
const send = globalThis.postMessage.bind(globalThis);
globalThis.postMessage = (message) => send({ ...message, measurement: {
  workerMs: performance.now() - started,
  calls,
  stages,
  linearMemoryBytes: wasm.memory.buffer.byteLength,
} });
await import(${JSON.stringify(workerUrl)});
const handle = globalThis.onmessage;
globalThis.onmessage = (event) => {
  calls = [];
  stages = [];
  stack = [];
  started = performance.now();
  return handle(event);
};
send({ ready: true });
`;

  const routes = new Map([
    ["/", ["text/html", "<!doctype html><title>Playground compiler benchmark</title>"]],
    ["/probe.worker.js", ["text/javascript", wrapper]],
    ["/compiler.worker.js", ["text/javascript", worker]],
    ["/wasm/flick_wasm.js", ["text/javascript", readFileSync(path.join(wasmDirectory, "flick_wasm.js"))]],
    ["/wasm/flick_wasm_bg.wasm", ["application/wasm", wasmBytes]],
    ...(existsSync(savedPath)
      ? [["/wasm/builtin-interfaces.json", ["application/json", readFileSync(savedPath)]]]
      : []),
    ["/wasm/backend.json", ["application/json", backendPinBytes]],
    ["/wasm/component.wasm", ["application/wasm", backendWasmBytes]],
  ]);
  const modules = new Set(readdirSync(playgroundDir).filter((file) => file.endsWith(".ts")).map((file) => `/${file}`));
  const moduleRoute = (url) => modules.has(url)
    ? ["text/javascript", stripTypeScriptTypes(readFileSync(path.join(playgroundDir, url), "utf8"))]
    : undefined;
  const server = createServer((request, response) => {
    const { pathname } = new URL(request.url, "http://localhost");
    const route = routes.get(pathname) ?? moduleRoute(pathname);
    if (!route) { response.writeHead(404); response.end(); return; }
    response.writeHead(200, { "Content-Type": route[0], "Cache-Control": "no-store" });
    response.end(route[1]);
  });

  async function openSession() {
    if (engine === "node") {
      globalThis.Worker = class {
        constructor(url) {
          this.worker = new NodeWorker(new URL(dataUrl(url === "/backend.worker.ts" ? nodeBackendWrapper : wrapper)));
          this.worker.on("message", (data) => this.onmessage?.({ data }));
          this.worker.on("error", (error) => this.onerror?.({ message: error.message }));
        }
        postMessage(message, ports = []) { this.worker.postMessage({ message, ports }, ports); }
        terminate() { return this.worker.terminate(); }
      };
      return {
        browserVersion: undefined,
        evaluate: (action, input) => action(input),
        close: async () => {},
      };
    }
    const require = createRequire(new URL("../../docs/package.json", import.meta.url));
    const { chromium } = require(process.env.PLAYWRIGHT_MODULE ?? "@playwright/test");
    await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
    const browser = await chromium.launch({
      headless: true,
      ...(process.env.CHROMIUM ? { executablePath: process.env.CHROMIUM } : {}),
    });
    const page = await browser.newPage();
    await page.goto(`http://127.0.0.1:${server.address().port}/`);
    return {
      browserVersion: browser.version(),
      evaluate: (action, input) => page.evaluate(action, input),
      close: async () => {
        await browser.close();
        if (server.listening) await new Promise((resolve) => server.close(resolve));
      },
    };
  }

  return { wasmBytes, openSession };
}
