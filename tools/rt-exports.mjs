// The compiler selects an RT binding only when this manifest contains the
// export. Generate it from the built runtime so missing names use the bridge.
import { readFile, readdir, writeFile } from "node:fs/promises";
import { fileURLToPath, pathToFileURL } from "node:url";
import { dirname, join, relative, resolve } from "node:path";

const repo = dirname(dirname(fileURLToPath(import.meta.url)));
const root = join(repo, "runtime/dist");
const manifest = join(repo, "runtime/rt_exports.txt");
const exportFilesManifest = join(repo, "runtime/rt_export_files.txt");
const stubManifest = join(repo, "runtime/rt_stubs.txt");
const unavailableManifest = join(repo, "runtime/rt_unavailable.txt");
const bridgeStubManifest = join(repo, "packages/effect-ts/rt_bridge_stubs.txt");
const runtimePkg = JSON.parse(await readFile(join(repo, "runtime/package.json"), "utf8"));
// The adapter owns overrides and modules that must share its runtime context.
const policy = JSON.parse(await readFile(join(repo, "packages/effect-ts/compiler-bindings.json"), "utf8"));
const bridgeOverrides = policy.bridge_overrides;
const bridgeModules = new Set(policy.bridge_modules);
const bridgeExport = (module) => bridgeModules.has(module);

async function files(dir) {
  const out = [];
  for (const entry of await readdir(dir, { withFileTypes: true })) {
    const path = join(dir, entry.name);
    if (entry.isDirectory()) out.push(...await files(path));
    else if (entry.name.endsWith(".js")) out.push(path);
  }
  return out;
}

const selected = (await files(root)).filter((path) =>
  path === join(root, "rt/index.js") ||
  path.startsWith(join(root, "rt/effect/")) ||
  path.startsWith(join(root, "rt/ui")) ||
  // the runners, by name: a preload beside them runs when imported
  path === join(root, "rt/runner/browser.js") ||
  path === join(root, "rt/runner/node.js") ||
  path.startsWith(join(root, "core/"))
);
const lines = [];
const bridgeStubs = [];
const unavailable = [];
for (const path of selected) {
  const exports = await import(pathToFileURL(path).href);
  const name = relative(root, path).replace(/\.js$/, "");
  const spec = `@flick-lang/runtime/${name === "rt/index" ? "rt" : name}`;
  for (const exportName of Object.keys(exports)) {
    const line = `${spec} ${exportName}`;
    lines.push(line);
    if (typeof exports[exportName] === "function" && exports[exportName][Symbol.for("flick/absent")] === true)
      unavailable.push(line);
    if (bridgeExport(name, exportName) ||
        (typeof exports[exportName] === "function" && exports[exportName][Symbol.for("flick/absent")] === true))
      bridgeStubs.push(line);
  }
}
lines.sort();
for (const line of bridgeOverrides) {
  if (!lines.includes(line)) throw new Error(`missing bridge override: ${line}`);
  bridgeStubs.push(line);
}
const uniqueBridgeStubs = [...new Set(bridgeStubs)].sort();
const contents = `${lines.join("\n")}\n`;
const bridgeStubContents = `${uniqueBridgeStubs.join("\n")}\n`;
const rtEntry = join(root, "rt/index.js");
const rt = await import(pathToFileURL(rtEntry).href);
const stubs = await import(pathToFileURL(join(root, "core/stubs.js")).href);
const stubNames = Object.keys(stubs).filter((name) => rt[name] === stubs[name]).sort();
const stubContents = `${stubNames.join("\n")}\n`;
const unavailableContents = `${unavailable.sort().join("\n")}\n`;

// Resolve each export of `@flick-lang/runtime/rt` to the built file that defines it,
// so compiled code and launchers import only the subpaths they actually use (#1079).
const textCache = new Map();
const modCache = new Map();
const readJs = async (file) => {
  let text = textCache.get(file);
  if (text === undefined) {
    text = await readFile(file, "utf8");
    textCache.set(file, text);
  }
  return text;
};
const loadJs = async (file) => {
  let mod = modCache.get(file);
  if (mod === undefined) {
    mod = await import(pathToFileURL(file).href);
    modCache.set(file, mod);
  }
  return mod;
};
const exportedSubpath = (file) => {
  const rel = relative(root, file).replaceAll("\\", "/");
  if (!rel.endsWith(".js")) return null;
  const stem = rel.slice(0, -3);
  const target = `./dist/${rel}`;
  for (const [key, value] of Object.entries(runtimePkg.exports)) {
    const def = typeof value === "string" ? value : value?.default;
    if (def === target) {
      return key === "." ? "@flick-lang/runtime" : `@flick-lang/runtime/${key.slice(2)}`;
    }
    if (key.endsWith("*") && typeof def === "string" && def.includes("*")) {
      const prefix = def.slice(0, def.indexOf("*"));
      const suffix = def.slice(def.indexOf("*") + 1);
      if (target.startsWith(prefix) && target.endsWith(suffix)) {
        const inner = target.slice(prefix.length, target.length - suffix.length);
        return `@flick-lang/runtime/${key.slice(2, -1)}${inner}`;
      }
    }
  }
  return `@flick-lang/runtime/${stem}`;
};
const resolveExportOrigin = async (file, exportName, seen = new Set()) => {
  const key = `${file}#${exportName}`;
  if (seen.has(key)) return { file, name: exportName };
  seen.add(key);
  const src = await readJs(file);
  // 1. Named re-exports take precedence over `export *` in ES modules.
  for (const match of src.matchAll(/^export\s*\{([^}]*)\}\s*from\s*["']([^"']+)["'];?/gm)) {
    const specList = match[1].split(",").map((s) => s.trim()).filter(Boolean);
    for (const item of specList) {
      const parts = item.split(/\s+as\s+/);
      const orig = parts[0].trim();
      const alias = (parts[1] ?? parts[0]).trim();
      if (alias === exportName) {
        const next = resolve(dirname(file), match[2]);
        return resolveExportOrigin(next, orig, seen);
      }
    }
  }
  // 2. Local declarations or local `export { ... };` (without `from`).
  const localDecl = new RegExp(
    `^export\\s+(?:(?:async\\s+)?function\\*?\\s+|(?:const|let|var|class)\\s+)${exportName}\\b`,
    "m",
  );
  if (localDecl.test(src)) return { file, name: exportName };
  for (const match of src.matchAll(/^export\s*\{([^}]*)\}\s*;/gm)) {
    const specList = match[1].split(",").map((s) => s.trim()).filter(Boolean);
    for (const item of specList) {
      const parts = item.split(/\s+as\s+/);
      const alias = (parts[1] ?? parts[0]).trim();
      if (alias === exportName) return { file, name: exportName };
    }
  }
  // 3. Star re-exports `export * from "..."`.
  for (const match of src.matchAll(/^export\s*\*\s*from\s*["']([^"']+)["'];?/gm)) {
    const next = resolve(dirname(file), match[1]);
    const nextMod = await loadJs(next);
    if (Object.hasOwn(nextMod, exportName)) {
      return resolveExportOrigin(next, exportName, seen);
    }
  }
  return { file, name: exportName };
};

const exportFileLines = [];
for (const exportName of Object.keys(rt).sort()) {
  const origin = await resolveExportOrigin(rtEntry, exportName);
  if (origin.name !== exportName) {
    throw new Error(`rt export ${exportName} is aliased from ${origin.file} as ${origin.name}`);
  }
  const originMod = await loadJs(origin.file);
  if (!Object.is(originMod[origin.name], rt[exportName])) {
    throw new Error(`rt export ${exportName} does not match ${origin.file}`);
  }
  const spec = exportedSubpath(origin.file);
  if (!spec || spec === "@flick-lang/runtime/rt" || spec === "@flick-lang/runtime") {
    throw new Error(`rt export ${exportName} resolved back to barrel (${origin.file})`);
  }
  exportFileLines.push(`${exportName} ${spec}`);
}
const streamEntry = join(root, "rt/effect/Stream.js");
const streamMod = await import(pathToFileURL(streamEntry).href);
for (const exportName of Object.keys(streamMod).sort()) {
  const origin = await resolveExportOrigin(streamEntry, exportName);
  if (origin.name !== exportName) continue;
  const originMod = await loadJs(origin.file);
  if (!Object.is(originMod[origin.name], streamMod[exportName])) continue;
  const spec = exportedSubpath(origin.file);
  if (!spec || spec === "@flick-lang/runtime/rt/effect/Stream") continue;
  exportFileLines.push(`Stream#${exportName} ${spec}`);
}
const exportFilesContents = `${exportFileLines.join("\n")}\n`;

if (process.argv.includes("--check")) {
  if (contents !== await readFile(manifest, "utf8") ||
      exportFilesContents !== await readFile(exportFilesManifest, "utf8") ||
      stubContents !== await readFile(stubManifest, "utf8") ||
      unavailableContents !== await readFile(unavailableManifest, "utf8") ||
      bridgeStubContents !== await readFile(bridgeStubManifest, "utf8")) {
    console.error("RT exports changed; run pnpm -C runtime build && node tools/rt-exports.mjs");
    process.exitCode = 1;
  }
} else {
  await writeFile(manifest, contents);
  await writeFile(exportFilesManifest, exportFilesContents);
  await writeFile(stubManifest, stubContents);
  await writeFile(unavailableManifest, unavailableContents);
  await writeFile(bridgeStubManifest, bridgeStubContents);
  console.log(`${selected.length} modules, ${lines.length} exports, ${exportFileLines.length} rt export files, ${stubNames.length} RT stubs, ${uniqueBridgeStubs.length} bridge stubs`);
}
