// Verify the playground WASM cache wiring and input-hash soundness in docs.yml.
//   node --test .github/scripts/docs-wasm-cache.test.mjs
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");
const docsWorkflow = readFileSync(path.join(repoRoot, ".github/workflows/docs.yml"), "utf8");
const ciDocsWorkflow = readFileSync(path.join(repoRoot, ".github/workflows/ci-docs.yml"), "utf8");

function jobBlock(workflow, name) {
  const marker = `\n  ${name}:\n`;
  const start = workflow.indexOf(marker);
  assert.notEqual(start, -1, `missing job: ${name}`);
  const rest = workflow.slice(start + 1);
  const next = rest.slice(1).search(/^\n?  [a-z0-9_-]+:\n/m);
  return next < 0 ? rest : rest.slice(0, next + 1);
}

function splitSteps(job) {
  const stepsIdx = job.indexOf("\n    steps:\n");
  assert.notEqual(stepsIdx, -1, "job has no steps block");
  const body = job.slice(stepsIdx + "\n    steps:\n".length);
  const parts = [];
  const starts = [...body.matchAll(/^      - /gm)].map((m) => m.index);
  for (let i = 0; i < starts.length; i++) {
    parts.push(body.slice(starts[i], starts[i + 1] ?? body.length));
  }
  return parts;
}

function stepByName(job, name) {
  const found = splitSteps(job).find((s) => s.includes(`- name: ${name}\n`));
  assert.ok(found, `missing step: ${name}`);
  return found;
}

function extractKey(stepText) {
  const folded = stepText.match(/key:\s*>-\n((?:            .*\n)+)/);
  if (folded) {
    return folded[1]
      .split("\n")
      .map((line) => line.trim())
      .filter(Boolean)
      .join(" ");
  }
  const single = stepText.match(/key:\s*(.+)/);
  assert.ok(single, `missing cache key in step:\n${stepText}`);
  return single[1].trim();
}

function extractHashFilesPatterns(stepText) {
  const key = extractKey(stepText);
  const match = key.match(/hashFiles\((.*)\)/);
  assert.ok(match, `expected hashFiles(...) in cache key: ${key}`);
  const patterns = [...match[1].matchAll(/'([^']+)'/g)].map((m) => m[1]);
  assert.ok(patterns.length > 0, "hashFiles(...) must list at least one pattern");
  return patterns;
}

function globToRegex(pat) {
  let re = "^";
  for (let i = 0; i < pat.length;) {
    if (pat.startsWith("/**/", i)) {
      re += "(?:/|/.+/)";
      i += 4;
    } else if (pat.startsWith("**/", i)) {
      re += "(?:.+/)?";
      i += 3;
    } else if (pat.startsWith("/**", i)) {
      re += "/.*";
      i += 3;
    } else if (pat[i] === "*") {
      re += "[^/]*";
      i += 1;
    } else {
      re += pat[i].replace(/[.+^${}()|[\]\\]/g, "\\$&");
      i += 1;
    }
  }
  return new RegExp(`${re}$`);
}

function buildMatcher(patterns) {
  const rules = patterns.map((raw) => {
    const negate = raw.startsWith("!");
    return { negate, raw, regex: globToRegex(negate ? raw.slice(1) : raw) };
  });
  return (relPath) => {
    let matched = false;
    for (const rule of rules) {
      if (rule.regex.test(relPath)) matched = !rule.negate;
    }
    return matched;
  };
}

function parseWasmWorkspaceDeps(manifestRel) {
  const text = readFileSync(path.join(repoRoot, manifestRel), "utf8");
  const crateDir = path.dirname(manifestRel);
  const deps = [];
  let section = "";
  for (const rawLine of text.split(/\r?\n/)) {
    const line = rawLine.split("#")[0].trim();
    if (!line) continue;
    if (line.startsWith("[")) {
      section = line;
      continue;
    }
    const activeSection =
      section === "[dependencies]" ||
      section === "[build-dependencies]" ||
      section === `[target.'cfg(target_arch = "wasm32")'.dependencies]`;
    if (!activeSection) continue;
    const pathMatch = line.match(/\bpath\s*=\s*"([^"]+)"/);
    if (!pathMatch) continue;
    // Optional workspace path deps (`flick-backend-js`, `flick-backend-go`,
    // `flick-wasmtime-host`, `flick-backend` on plugins/vm) are not enabled
    // by `flick-wasm` or `flick-vm-wasm` on wasm32.
    if (/\boptional\s*=\s*true\b/.test(line)) continue;
    const resolved = path.relative(repoRoot, path.resolve(repoRoot, crateDir, pathMatch[1]));
    deps.push(resolved.split(path.sep).join("/"));
  }
  return deps;
}

function reachableWasmCrates() {
  const seen = new Set();
  const queue = ["flick-wasm", "vm/wasm"];
  while (queue.length > 0) {
    const dir = queue.shift();
    if (seen.has(dir)) continue;
    seen.add(dir);
    for (const dep of parseWasmWorkspaceDeps(`${dir}/Cargo.toml`)) {
      if (!seen.has(dep)) queue.push(dep);
    }
  }
  return [...seen].sort();
}

function walkFiles(relDir, out = []) {
  const abs = path.join(repoRoot, relDir);
  if (!existsSync(abs)) return out;
  for (const entry of readdirSync(abs, { withFileTypes: true })) {
    const child = `${relDir}/${entry.name}`;
    if (entry.isDirectory()) walkFiles(child, out);
    else out.push(child);
  }
  return out;
}

function isCfgTestModule(relFile) {
  if (
    relFile.endsWith("_tests.rs") ||
    relFile.endsWith("/tests.rs") ||
    relFile.includes("/tests/") ||
    relFile.includes("_tests/")
  ) {
    return true;
  }
  const dir = path.dirname(relFile);
  const stem = path.basename(relFile, ".rs");
  for (const parent of [path.join(dir, "mod.rs"), `${dir}.rs`]) {
    const absParent = path.join(repoRoot, parent);
    if (!existsSync(absParent)) continue;
    const parentSrc = readFileSync(absParent, "utf8");
    const cfgMod = new RegExp(`#\\[cfg\\([^\\]]*\\btest\\b[^\\]]*\\)\\]\\s*(?:pub(?:\\([^)]*\\))?\\s+)?mod\\s+${stem}\\s*;`);
    if (cfgMod.test(parentSrc)) return true;
  }
  return false;
}

test("wasm job caches docs/src/playground/wasm and skips build steps on hit", () => {
  const wasm = jobBlock(docsWorkflow, "wasm");
  const steps = splitSteps(wasm);
  const cacheIdx = steps.findIndex((s) => s.includes("- name: Cache playground WASM\n"));
  const uploadIdx = steps.findIndex((s) => s.includes("uses: actions/upload-artifact@v7"));
  assert.ok(cacheIdx >= 1, "Cache playground WASM must run after checkout");
  assert.ok(uploadIdx > cacheIdx, "upload-artifact must run after Cache playground WASM");

  const cacheStep = steps[cacheIdx];
  assert.match(cacheStep, /id:\s*wasm-cache/);
  assert.match(cacheStep, /uses:\s*actions\/cache@v6/);
  assert.match(cacheStep, /path:\s*docs\/src\/playground\/wasm/);

  for (let i = cacheIdx + 1; i < uploadIdx; i++) {
    assert.match(
      steps[i],
      /if:\s*steps\.wasm-cache\.outputs\.cache-hit != 'true'/,
      `step between Cache playground WASM and upload-artifact must skip on cache hit:\n${steps[i]}`,
    );
  }

  const rustCacheStep = steps.find((s) => s.includes("uses: Swatinem/rust-cache@v2"));
  assert.ok(rustCacheStep, "wasm job must configure Swatinem/rust-cache@v2");
  assert.match(rustCacheStep, /shared-key:\s*docs-wasm\b/);
  assert.match(rustCacheStep, /save-if:\s*\$\{\{\s*github\.ref == 'refs\/heads\/main'\s*\}\}/);
  assert.doesNotMatch(steps[uploadIdx], /cache-hit != 'true'/, "upload-artifact must still run on cache hit");
});

test("the site build downloads both WASM artifacts from their cache directories", () => {
  const wasmRelease = jobBlock(docsWorkflow, "wasm-release");
  const build = jobBlock(docsWorkflow, "build");
  const site = stepByName(build, "Check and build the site");
  assert.match(build, /needs:\s*\[wasm,\s*wasm-release\]/);
  assert.match(jobBlock(docsWorkflow, "deploy"), /needs:\s*\[build,\s*examples\]/);
  assert.match(wasmRelease, /tag:\s*\$\{\{ steps\.release-tag\.outputs\.tag \}\}/);

  const releaseCache = stepByName(wasmRelease, "Cache release playground WASM");
  assert.match(releaseCache, /uses:\s*actions\/cache@v6/);
  assert.equal(extractKey(releaseCache), "release-wasm-${{ runner.os }}-${{ steps.release-tag.outputs.tag }}");

  for (const [producer, name, dir] of [
    ["wasm", "playground-wasm", "docs/src/playground/wasm"],
    ["wasm-release", "playground-release-wasm", "docs/public/compiler/release"],
  ]) {
    const job = jobBlock(docsWorkflow, producer);
    const cache = producer === "wasm" ? stepByName(job, "Cache playground WASM") : releaseCache;
    const upload = splitSteps(job).find((s) => s.includes("uses: actions/upload-artifact@"));
    const download = splitSteps(build).find((s) => s.includes(`name: ${name}\n`));
    assert.ok(upload && job.indexOf(upload) > job.indexOf(cache), `missing upload after cache for ${name}`);
    assert.ok(download && build.indexOf(download) < build.indexOf(site), `missing download before site build for ${name}`);
    assert.ok(upload.includes(`name: ${name}\n`));
    assert.match(upload, /if-no-files-found:\s*error/);
    assert.match(download, /uses:\s*actions\/download-artifact@/);
    for (const step of [cache, upload, download]) {
      assert.ok(step.includes(`path: ${dir}\n`), `expected ${dir} in step:\n${step}`);
    }

    // Always transfer a cache hit. Only the release bundle can be absent, when there is no tag.
    const release = producer === "wasm-release";
    assert.equal(upload.match(/^\s*if:\s*(.+)$/m)?.[1], release ? "steps.release-tag.outputs.tag != ''" : undefined);
    assert.equal(download.match(/^\s*if:\s*(.+)$/m)?.[1], release ? "needs.wasm-release.outputs.tag != ''" : undefined);
  }
});

test("playground WASM hashFiles key covers every crate, build script, package, and embedded input", () => {
  const wasm = jobBlock(docsWorkflow, "wasm");
  const patterns = extractHashFilesPatterns(stepByName(wasm, "Cache playground WASM"));
  const matches = buildMatcher(patterns);

  // @actions/glob does not expand `{a,b}` braces.
  for (const pat of patterns) {
    assert.doesNotMatch(pat, /[{}]/, `brace globs are not supported by hashFiles(): ${pat}`);
  }

  // Every positive pattern must match at least one tracked file.
  const tracked = execFileSync("git", ["ls-files"], { cwd: repoRoot, encoding: "utf8" })
    .trim()
    .split("\n");
  for (const pat of patterns) {
    if (pat.startsWith("!")) continue;
    const re = globToRegex(pat);
    assert.ok(tracked.some((f) => re.test(f)), `hashFiles pattern matches no tracked files: ${pat}`);
  }

  // Core build configuration, recipe, Binaryen pin, deduplicator, and copied JS backend.
  for (const required of [
    "Cargo.toml",
    "Cargo.lock",
    ".cargo/config.toml",
    "rust-toolchain.toml",
    "flake.nix",
    "flake.lock",
    "justfile",
    "tools/wasm-dedup/index.mjs",
    "tools/wasm-dedup/index.test.mjs",
    "backends/js/package/component.wasm",
    "backends/js/package/backend.json",
    "docs/scripts/bundle-ui-package.mjs",
    "packages/ui/plugin/component.wasm",
  ]) {
    assert.ok(existsSync(path.join(repoRoot, required)), `expected input file to exist: ${required}`);
    assert.ok(matches(required), `missing required docs-wasm input from cache key: ${required}`);
  }

  // Guard the single feature-gated exclusion `!flick-core/src/codegen/go/**`.
  const codegenMod = readFileSync(path.join(repoRoot, "flick-core/src/codegen/mod.rs"), "utf8");
  assert.match(
    codegenMod,
    /#\[cfg\(feature = "native-project"\)\]\r?\npub mod go;/,
    "flick-core/src/codegen/go must remain gated on native-project while excluded from cache key",
  );
  for (const manifest of ["flick-wasm/Cargo.toml", "vm/wasm/Cargo.toml", "vm/flick-vm/Cargo.toml"]) {
    const text = readFileSync(path.join(repoRoot, manifest), "utf8");
    const coreDep = text.match(/flick-core\s*=\s*\{[^\n]*\}/)?.[0] ?? "";
    assert.match(coreDep, /default-features\s*=\s*false/, `${manifest} must disable flick-core defaults`);
    assert.doesNotMatch(coreDep, /native-project|native-js/, `${manifest} must not enable native flick-core features`);
  }

  // Every workspace crate reachable from flick-wasm / flick-vm-wasm.
  const crates = reachableWasmCrates();
  assert.ok(crates.includes("flick-core") && crates.includes("vm/flick-vm"));
  for (const crate of crates) {
    assert.ok(matches(`${crate}/Cargo.toml`), `missing ${crate}/Cargo.toml from cache key`);
    if (existsSync(path.join(repoRoot, crate, "build.rs"))) {
      assert.ok(matches(`${crate}/build.rs`), `missing ${crate}/build.rs from cache key`);
    }
    for (const file of walkFiles(`${crate}/src`)) {
      if (file.startsWith("flick-core/src/codegen/go/")) continue;
      assert.ok(matches(file), `missing crate source from cache key: ${file}`);
    }
    if (existsSync(path.join(repoRoot, crate, "wit"))) {
      for (const file of walkFiles(`${crate}/wit`)) {
        assert.ok(matches(file), `missing crate WIT file from cache key: ${file}`);
      }
    }
  }

  // Every implicit package + core embedded by flick-core/build.rs.
  const implicitSrc = readFileSync(path.join(repoRoot, "flick-core/src/implicit_packages.rs"), "utf8");
  const implicitBlock = implicitSrc.match(/IMPLICIT_PACKAGES:\s*&\[&str\]\s*=\s*&\[([\s\S]*?)\];/);
  assert.ok(implicitBlock, "failed to parse IMPLICIT_PACKAGES");
  const implicitPackages = [...implicitBlock[1].matchAll(/"([^"]+)"/g)].map((m) => m[1]);
  assert.ok(implicitPackages.includes("std"));
  for (const file of walkFiles("packages/core/src").filter((f) => f.endsWith(".fl"))) {
    assert.ok(matches(file), `missing core package source from cache key: ${file}`);
  }
  for (const pkg of implicitPackages) {
    assert.ok(matches(`packages/${pkg}/flick.toml`), `missing packages/${pkg}/flick.toml from cache key`);
    assert.ok(matches(`packages/${pkg}/src/modules.txt`), `missing packages/${pkg}/src/modules.txt from cache key`);
    for (const file of walkFiles(`packages/${pkg}/derive`).filter((f) => f.endsWith(".rs"))) {
      assert.ok(matches(file), `missing derive generator from cache key: ${file}`);
    }
    for (const file of walkFiles(`packages/${pkg}/src`).filter((f) => f.endsWith(".fl"))) {
      assert.ok(matches(file), `missing implicit package source from cache key: ${file}`);
    }
  }

  // Every external `../` input read by flick-backend-support/build.rs.
  const supportBuild = readFileSync(path.join(repoRoot, "flick-backend-support/build.rs"), "utf8");
  for (const m of supportBuild.matchAll(/"(\.\.\/[^"]+)"/g)) {
    const resolved = path.relative(repoRoot, path.resolve(repoRoot, "flick-backend-support", m[1])).split(path.sep).join("/");
    assert.ok(existsSync(path.join(repoRoot, resolved)), `build.rs path missing: ${resolved}`);
    assert.ok(matches(resolved), `missing flick-backend-support/build.rs input from cache key: ${resolved}`);
  }

  // Every external `..` file pulled by `include_str!` / `include_bytes!` in non-test crate sources.
  for (const crate of crates) {
    for (const file of walkFiles(`${crate}/src`)) {
      if (!file.endsWith(".rs") || file.startsWith("flick-core/src/codegen/go/") || isCfgTestModule(file)) {
        continue;
      }
      const src = readFileSync(path.join(repoRoot, file), "utf8");
      const testSection = src.search(/^#\[cfg\(test\)\]\s*mod\s+tests\b/m);
      for (const m of src.matchAll(/include_(?:str|bytes)!\(\s*"(\.\.[^"]+)"\s*\)/g)) {
        if (testSection >= 0 && m.index > testSection) continue;
        // Skip items gated directly on `#[cfg(feature = "native-project")]` (asserted disabled above).
        const context = src.slice(Math.max(0, m.index - 160), m.index);
        if (/#\[cfg\(feature = "native-project"\)\]/.test(context)) continue;
        const resolved = path.relative(repoRoot, path.resolve(repoRoot, path.dirname(file), m[1])).split(path.sep).join("/");
        if (existsSync(path.join(repoRoot, resolved)) && statSync(path.join(repoRoot, resolved)).isFile()) {
          assert.ok(matches(resolved), `missing embedded file ${resolved} (included by ${file}) from cache key`);
        }
      }
    }
  }
});

test("ci-docs.yml shares the exact playground WASM cache key with docs.yml", () => {
  const docsPatterns = extractHashFilesPatterns(stepByName(jobBlock(docsWorkflow, "wasm"), "Cache playground WASM"));
  const ciDocsPatterns = extractHashFilesPatterns(stepByName(jobBlock(ciDocsWorkflow, "build"), "Cache playground WASM"));
  assert.deepEqual(ciDocsPatterns, docsPatterns);
});
