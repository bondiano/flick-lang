// Build-time compilation and Playground validation for ```flick documentation
// examples. Compiles eligible blocks in one `flick inspect-batch` pass for the
// JS and Go backends, validates standalone Playground sources against
// `flick_wasm`, and caches results under `node_modules/.cache`.
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

// Production `<Code>` prerendering relocates Expressive Code config into `docs/dist/.prerender/chunks`.
const resolveDocsDir = () => {
  let current = path.dirname(fileURLToPath(import.meta.url));
  for (let depth = 0; depth < 6; depth += 1) {
    if (existsSync(path.join(current, "astro.config.mjs"))) return current;
    const parent = path.dirname(current);
    if (parent === current) break;
    current = parent;
  }
  const cwd = process.cwd();
  return existsSync(path.join(cwd, "astro.config.mjs")) ? cwd : path.join(cwd, "docs");
};

export const docsDir = resolveDocsDir();
export const repoRoot = path.resolve(docsDir, "..");
const stdPath = path.join(repoRoot, "packages/std");
const cacheFile = path.join(docsDir, "node_modules/.cache/flick-doc-examples-v1.json");

export const resolveFlickBinary = () => {
  if (process.env.FLICK_BIN) return process.env.FLICK_BIN;
  const local = ["e2e", "release", "debug"]
    .map((profile) => path.join(repoRoot, "target", profile, "flick"))
    .filter((candidate) => existsSync(candidate))
    .sort((a, b) => statSync(b).mtimeMs - statSync(a).mtimeMs)[0];
  return local ?? "flick";
};

const hiddenLine = (line) => line === "#" || line.startsWith("# ");

/** Full source as the compiler checks it, with `# ` prefixes removed. */
export const unhideSource = (raw) =>
  raw
    .split("\n")
    .map((line) => (line === "#" ? "" : line.startsWith("# ") ? line.slice(2) : line))
    .join("\n");

/** Visible source shown on the `Flick` tab. */
export const visibleSource = (raw) =>
  raw
    .split("\n")
    .filter((line) => !hiddenLine(line))
    .join("\n");

/** Whether `meta` marks a block as intentionally failing or uncompilable (`fail` / `ignore`). */
export const isSkippedFenceMeta = (meta) => /^(ignore|fail)(\s|$)/.test((meta ?? "").trim());

const TOP_DECL_RE =
  /^(?:(?:pub|private)\s+)?(?:let!?|foreign|instance|deriving|service|class|suite|test|sql|cli|ui)\b/;
const TOP_MODULE_BIND_RE = /^(?:(?:pub|private)\s+)?module\s+[A-Z][A-Za-z0-9_.]*\s*[=(]/;
const TOP_TYPE_RE = /^(?:(?:pub|private)\s+)?(?:opaque\s+)?type\b/;
const PLAIN_TYPE_ALIAS_RE = /^(?:(?:pub|private)\s+)?type\s+alias\b/;

/**
 * Whether the visible Flick code shown to the reader is a top-level snippet
 * (not an indented expression or mid-function statement fragment).
 */
export const isTopLevelVisibleSnippet = (visible) => {
  const lines = visible.split("\n");
  let firstCodeLine = null;
  for (const line of lines) {
    if (line.trim() === "" || line.trimStart().startsWith("//")) continue;
    firstCodeLine = line;
    break;
  }
  if (firstCodeLine === null) return false;
  if (/^\s/.test(firstCodeLine)) return false;
  if (/^(?:if|match|provide|handle|for|while|return)\b/.test(firstCodeLine)) return false;
  return true;
};

/**
 * Whether the visible Flick code declares at least one construct whose
 * compiled JS/Go representation belongs to the visible code rather than hidden
 * `# ` setup lines.
 */
export const hasVisibleEmittableDecl = (visible) => {
  if (!isTopLevelVisibleSnippet(visible)) return false;
  const lines = visible.split("\n");
  for (let i = 0; i < lines.length; i += 1) {
    const line = lines[i];
    if (line === "" || /^\s/.test(line) || line.startsWith("//") || line.startsWith("@")) {
      continue;
    }
    if (TOP_DECL_RE.test(line) || TOP_MODULE_BIND_RE.test(line)) {
      return true;
    }
    if (TOP_TYPE_RE.test(line)) {
      if (!PLAIN_TYPE_ALIAS_RE.test(line)) return true;
      let block = line;
      for (let j = i + 1; j < lines.length; j += 1) {
        const next = lines[j];
        if (next !== "" && !/^\s/.test(next)) break;
        block += `\n${next}`;
      }
      if (/\bderiving\b/.test(block)) return true;
    }
  }
  return false;
};

/** Strips source-map trailers and rejects empty/import-only JS output. */
export const cleanJsOutput = (raw) => {
  if (!raw) return null;
  const cleaned = raw
    .split("\n")
    .filter((line) => !line.startsWith("//# sourceMappingURL="))
    .join("\n")
    .trim();
  if (!cleaned) return null;
  const substantive = cleaned
    .split("\n")
    .some((line) => {
      const trimmed = line.trim();
      return trimmed !== "" && !trimmed.startsWith("//") && !trimmed.startsWith("import ");
    });
  return substantive ? cleaned : null;
};

/** Strips `//line` directives and empty `init_*` stubs, rejecting boilerplate-only Go output. */
export const cleanGoOutput = (raw) => {
  if (!raw) return null;
  const withoutLines = raw
    .split("\n")
    .filter((line) => !line.startsWith("//line "))
    .join("\n")
    .replace(/\n{3,}/g, "\n\n")
    .replace(/\n+func init_[A-Za-z0-9_]+\(\) \{\}\s*$/, "")
    .trim();
  if (!withoutLines) return null;
  const stripped = withoutLines
    .replace(/^package\s+main\b/, "")
    .replace(/\bimport\s+(?:"[^"]*"|\([\s\S]*?\))/g, "")
    .replace(/\bvar\s+_\s*=\s*flickrt\.Unit\b/g, "")
    .trim();
  return stripped ? withoutLines : null;
};

/** Rewrites or inserts `module Main` so `/Main.fl` in the Playground accepts the snippet. */
export const toPlaygroundCandidate = (unhidden) => {
  const lines = unhidden.split("\n");
  for (let i = 0; i < lines.length; i += 1) {
    const trimmed = lines[i].trimStart();
    if (trimmed === "" || trimmed.startsWith("//") || trimmed.startsWith("@")) {
      continue;
    }
    if (/^(?:private\s+)?module\s+[A-Z][A-Za-z0-9_.]*(?:\s|\(|$)/.test(trimmed)) {
      const updated = [...lines];
      updated[i] = lines[i].replace(
        /^(\s*)(?:private\s+)?module\s+[A-Z][A-Za-z0-9_.]*/,
        "$1module Main",
      );
      return `${updated.join("\n").trimEnd()}\n`;
    }
    break;
  }
  let insertAt = 0;
  while (insertAt < lines.length) {
    const trimmed = lines[insertAt].trimStart();
    if (trimmed === "" || trimmed.startsWith("//")) {
      insertAt += 1;
    } else {
      break;
    }
  }
  const before = lines.slice(0, insertAt);
  const after = lines.slice(insertAt);
  const prefix = before.length > 0 ? `${before.join("\n").trimEnd()}\n\n` : "";
  return `${prefix}module Main exposing (..)\n\n${after.join("\n").trimEnd()}\n`;
};

export const snippetKey = (visible, unhidden) =>
  createHash("sha256").update(visible).update("\0").update(unhidden).digest("hex").slice(0, 20);

const fileSignature = (filePath) => {
  if (!existsSync(filePath)) return "missing";
  const st = statSync(filePath);
  return `${st.size}:${Math.trunc(st.mtimeMs)}`;
};

const jsonSha = (filePath) => {
  if (!existsSync(filePath)) return "missing";
  return createHash("sha256").update(readFileSync(filePath)).digest("hex").slice(0, 16);
};

const compilerCacheSalt = (binary) =>
  [
    binary,
    fileSignature(binary),
    jsonSha(path.join(repoRoot, "backends/js/package/backend.json")),
    jsonSha(path.join(repoRoot, "backends/go/package/backend.json")),
    fileSignature(path.join(docsDir, "src/playground/wasm/flick_wasm_bg.wasm")),
  ].join("|");

const walkFiles = (dir, ext) => {
  if (!existsSync(dir)) return [];
  return readdirSync(dir, { withFileTypes: true }).flatMap((entry) => {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) return walkFiles(full, ext);
    return entry.name.endsWith(ext) ? [full] : [];
  });
};

let wasmSessionPromise = null;

const getWasmSession = async () => {
  if (wasmSessionPromise !== null) return wasmSessionPromise;
  const wasmJsPath = path.join(docsDir, "src/playground/wasm/flick_wasm.js");
  const wasmBinPath = path.join(docsDir, "src/playground/wasm/flick_wasm_bg.wasm");
  if (!existsSync(wasmJsPath) || !existsSync(wasmBinPath)) {
    wasmSessionPromise = Promise.resolve(null);
    return wasmSessionPromise;
  }
  const wasmUrl = pathToFileURL(wasmJsPath).href;
  wasmSessionPromise = import(/* @vite-ignore */ wasmUrl).then((mod) => {
    mod.initSync({ module: readFileSync(wasmBinPath) });
    return new mod.Session();
  });
  return wasmSessionPromise;
};

const canOpenInPlayground = async (candidate) => {
  const session = await getWasmSession();
  if (session === null) return false;
  const diagnostics = JSON.parse(session.update(candidate));
  return Array.isArray(diagnostics) && !diagnostics.some((d) => d.severity === "error");
};

const loadDiskCache = (salt) => {
  try {
    if (!existsSync(cacheFile)) return {};
    const parsed = JSON.parse(readFileSync(cacheFile, "utf8"));
    return parsed?.salt === salt && typeof parsed.entries === "object" && parsed.entries !== null
      ? parsed.entries
      : {};
  } catch {
    return {};
  }
};

const saveDiskCache = (salt, entries) => {
  try {
    mkdirSync(path.dirname(cacheFile), { recursive: true });
    writeFileSync(cacheFile, JSON.stringify({ salt, entries }));
  } catch {
    // Read-only filesystems still succeed with the in-memory map.
  }
};

const collectCorpusEntries = () => {
  const found = new Map();
  const fenceRe = /```flick([^\n]*)\n([\s\S]*?)```/g;
  const mdFiles = [
    ...walkFiles(path.join(docsDir, "src/content/docs"), ".md"),
    ...walkFiles(path.join(docsDir, ".generated"), ".md"),
  ];
  for (const file of mdFiles) {
    const content = readFileSync(file, "utf8");
    for (const match of content.matchAll(fenceRe)) {
      const meta = match[1] ?? "";
      if (isSkippedFenceMeta(meta)) continue;
      const raw = match[2].replace(/\r\n/g, "\n").replace(/\n$/, "");
      const visible = visibleSource(raw);
      const unhidden = unhideSource(raw);
      const key = snippetKey(visible, unhidden);
      if (!found.has(key)) {
        found.set(key, { key, visible, unhidden });
      }
    }
  }
  const apiJsonPath = path.join(docsDir, ".generated/api.json");
  if (existsSync(apiJsonPath)) {
    try {
      const catalog = JSON.parse(readFileSync(apiJsonPath, "utf8"));
      for (const mod of catalog.modules ?? []) {
        if (mod.hidden || !mod.doc) continue;
        for (const match of mod.doc.matchAll(fenceRe)) {
          const meta = match[1] ?? "";
          if (isSkippedFenceMeta(meta)) continue;
          const raw = match[2].replace(/\r\n/g, "\n").replace(/\n$/, "");
          const visible = visibleSource(raw);
          const unhidden = unhideSource(raw);
          const key = snippetKey(visible, unhidden);
          if (!found.has(key)) {
            found.set(key, { key, visible, unhidden });
          }
        }
      }
    } catch {
      // Ignore malformed/absent api.json during partial unit runs.
    }
  }
  const flFiles = [
    ...walkFiles(path.join(docsDir, "tour"), ".fl"),
    ...walkFiles(path.join(docsDir, "exercises"), ".fl"),
  ];
  for (const file of flFiles) {
    const raw = readFileSync(file, "utf8").replace(/\r\n/g, "\n").trimEnd();
    const key = snippetKey(raw, raw);
    if (!found.has(key)) {
      found.set(key, { key, visible: raw, unhidden: raw });
    }
  }
  return found;
};

const compileUncachedEntries = async (binary, entries) => {
  const compileBatch = entries.filter((entry) => hasVisibleEmittableDecl(entry.visible));
  const rawByKey = new Map();
  if (compileBatch.length > 0) {
    const stdout = execFileSync(
      binary,
      ["inspect-batch", "--target", "js", "--target", "go"],
      {
        input: JSON.stringify(compileBatch.map((entry) => ({ id: entry.key, source: entry.unhidden }))),
        encoding: "utf8",
        maxBuffer: 128 * 1024 * 1024,
        env: { ...process.env, FLICK_STD_PATH: process.env.FLICK_STD_PATH ?? stdPath },
      },
    );
    for (const item of JSON.parse(stdout)) {
      rawByKey.set(item.id, item.outputs ?? {});
    }
  }

  const resolved = {};
  for (const entry of entries) {
    const outputs = rawByKey.get(entry.key) ?? {};
    const js = cleanJsOutput(outputs.js ?? null);
    const go = cleanGoOutput(outputs.go ?? null);
    let playground = null;
    if (isTopLevelVisibleSnippet(entry.visible)) {
      const candidate = toPlaygroundCandidate(entry.unhidden);
      // Skip validating thousands of bare stdlib API signatures without `let` bodies.
      const worthTryingPlayground =
        js !== null ||
        go !== null ||
        hasVisibleEmittableDecl(entry.visible) ||
        /(?:^|\n)\s*(?:type|class|service|let|foreign)\b/.test(entry.unhidden);
      if (worthTryingPlayground && (await canOpenInPlayground(candidate))) {
        playground = candidate;
      }
    }
    resolved[entry.key] = { js, go, playground };
  }
  return resolved;
};

/** Creates the stateful registry shared by the Markdown meta plugin and Expressive Code. */
export const createExamplesCompiler = ({ binary }) => {
  const salt = compilerCacheSalt(binary);
  const cache = loadDiskCache(salt);
  const sourceByKey = new Map();
  const inflightByKey = new Map();
  let warmupPromise = null;

  const runCorpusWarmup = async () => {
    const corpus = collectCorpusEntries();
    for (const [key, entry] of corpus) {
      sourceByKey.set(key, entry);
    }
    const missing = [...corpus.values()].filter((entry) => !(entry.key in cache));
    if (missing.length > 0) {
      const compiled = await compileUncachedEntries(binary, missing);
      Object.assign(cache, compiled);
      saveDiskCache(salt, cache);
    }
  };

  const ensureCorpusCompiled = () => {
    if (warmupPromise === null) {
      warmupPromise = runCorpusWarmup();
    }
    return warmupPromise;
  };

  const registerMarkdownBlock = (rawValue, rawMeta) => {
    if (isSkippedFenceMeta(rawMeta)) return "skip";
    const normalized = rawValue.replace(/\r\n/g, "\n").replace(/\n$/, "");
    const visible = visibleSource(normalized);
    const unhidden = unhideSource(normalized);
    const key = snippetKey(visible, unhidden);
    sourceByKey.set(key, { key, visible, unhidden });
    return key;
  };

  const resolveBlock = async (key, fallbackCode) => {
    if (key === "skip") return { js: null, go: null, playground: null };
    await ensureCorpusCompiled();
    const normalizedFallback = fallbackCode.replace(/\r\n/g, "\n").trimEnd();
    const resolvedKey = key ?? snippetKey(normalizedFallback, normalizedFallback);
    if (!(resolvedKey in cache)) {
      let pending = inflightByKey.get(resolvedKey);
      if (!pending) {
        const entry = sourceByKey.get(resolvedKey) ?? {
          key: resolvedKey,
          visible: normalizedFallback,
          unhidden: normalizedFallback,
        };
        pending = compileUncachedEntries(binary, [entry]).then((fresh) => {
          Object.assign(cache, fresh);
          saveDiskCache(salt, cache);
          inflightByKey.delete(resolvedKey);
        });
        inflightByKey.set(resolvedKey, pending);
      }
      await pending;
    }
    return cache[resolvedKey] ?? { js: null, go: null, playground: null };
  };

  return { registerMarkdownBlock, resolveBlock };
};

const sharedKey = Symbol.for("flick.docs.examplesCompiler");

export const sharedExamplesCompiler = () => {
  const globalStore = globalThis;
  if (!globalStore[sharedKey]) {
    globalStore[sharedKey] = createExamplesCompiler({ binary: resolveFlickBinary() });
  }
  return globalStore[sharedKey];
};
