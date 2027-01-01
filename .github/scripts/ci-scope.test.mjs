// Verify change classification, Cargo dependency propagation, and fail-closed
// behavior in .github/scripts/ci-scope.mjs.
//   node --test .github/scripts/ci-scope.test.mjs
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  affectedCrates,
  computeScope,
  crateForFile,
  formatScopeSummary,
  loadWorkspaceGraph,
} from "./ci-scope.mjs";

const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");
const graph = loadWorkspaceGraph(repoRoot);

test("editing the unit workflow exercises both the CLI and VM matrices", () => {
  const { flags } = computeScope({ changedFiles: [".github/workflows/ci-unit.yml"], isPr: true, graph });
  assert.equal(flags.run_unit_flick, true);
  assert.equal(flags.run_unit_vm, true);
});

test("workspace graph loads every member and prefers nested crates by longest prefix", () => {
  assert.ok(graph.crateToDir.has("flick"));
  assert.ok(graph.crateToDir.has("flick-core"));
  assert.ok(graph.crateToDir.has("flick-vm"));
  assert.ok(graph.crateToDir.has("flick-plugin-macros"));
  assert.equal(crateForFile("flick-plugin/macros/src/lib.rs", graph), "flick-plugin-macros");
  assert.equal(crateForFile("flick-plugin/src/lib.rs", graph), "flick-plugin");
  assert.equal(
    crateForFile("packages/effect-ts/tools/surface/tests/coverage.rs", graph),
    "flick-effect-surface",
  );
  assert.equal(crateForFile("docs/src/content/docs/index.mdx", graph), null);
});

test("feature-aware propagation keeps optional Go backend changes out of VM and WASM", () => {
  const goAffected = affectedCrates([{ crate: "flick-backend-go", defaultFeatureOnly: false }], graph);
  assert.ok(goAffected.has("flick-backend-go"));
  assert.ok(goAffected.has("flick-core"));
  assert.ok(goAffected.has("flick"));
  assert.ok(!goAffected.has("flick-vm"), "flick-vm disables flick-core defaults");
  assert.ok(!goAffected.has("flick-wasm"), "flick-wasm disables flick-core defaults");

  const coreGoAffected = affectedCrates([{ crate: "flick-core", defaultFeatureOnly: true }], graph);
  assert.ok(coreGoAffected.has("flick-core"));
  assert.ok(coreGoAffected.has("flick"));
  assert.ok(!coreGoAffected.has("flick-vm"));
  assert.ok(!coreGoAffected.has("flick-wasm"));
});

test("VM-only changes skip core, docs, backends, plugins, Go, JS, and cross-platform jobs", () => {
  const scope = computeScope({
    changedFiles: ["vm/engine/src/machine_ops.rs"],
    isPr: true,
    graph,
  });
  assert.equal(scope.is_full, false);
  assert.equal(scope.lint_rust_scope, "targeted");
  assert.match(scope.lint_rust_packages, /\bflick-vm-engine\b/);
  assert.match(scope.lint_rust_packages, /\bflick-vm\b/);
  assert.doesNotMatch(scope.lint_rust_packages, /\bflick-core\b/);

  assert.equal(scope.flags.run_lint_rust, true);
  assert.equal(scope.flags.run_lint_features_vm, true);
  assert.equal(scope.flags.run_lint_wasm32_vm, true);
  assert.equal(scope.flags.run_unit_vm, true);
  assert.equal(scope.flags.run_unit_flick, true);
  assert.equal(scope.flags.run_unit_crates, true);
  assert.equal(scope.flags.run_features_vm, true);
  assert.equal(scope.flags.run_vm_fast, true);
  assert.equal(scope.flags.run_memory_contract, true);

  for (const skipped of [
    "run_unit_core",
    "run_lint_features_core",
    "run_lint_wasm32_compiler",
    "run_e2e_tests",
    "run_e2e_cases",
    "run_docs",
    "run_backends",
    "run_plugins",
    "run_go_linux",
    "run_go_cross_platform",
    "run_js_packages",
    "run_lean",
    "run_postgres",
    "run_conduit",
    "run_model_reference",
    "run_model_vm",
    "run_vm_heavy",
    "run_vm_cross_platform",
    "run_vm_wasm",
    "run_semantic_linux",
    "run_semantic_cross_platform",
  ]) {
    assert.equal(scope.flags[skipped], false, `expected ${skipped} to be skipped for VM-only edit`);
  }
});

test("a heap crate edit runs the VM feature, wasm32 and memory checks", () => {
  const { flags } = computeScope({ changedFiles: ["vm/heap/src/reserve.rs"], isPr: true, graph });
  for (const flag of ["run_lint_features_vm", "run_lint_wasm32_vm", "run_features_vm", "run_vm_fast", "run_memory_contract"]) {
    assert.equal(flags[flag], true, `expected ${flag} for a heap edit`);
  }
});

test("Go backend edit runs targeted Rust + Go/backends checks and skips VM, JS, docs, plugins", () => {
  const scope = computeScope({
    changedFiles: ["backends/go/src/emit.rs"],
    isPr: true,
    graph,
  });
  assert.equal(scope.lint_rust_scope, "targeted");
  assert.equal(scope.flags.run_unit_core, true);
  assert.equal(scope.flags.run_unit_flick, true);
  assert.equal(scope.flags.run_backends, true);
  assert.equal(scope.flags.run_go_linux, true);
  assert.equal(scope.flags.run_e2e_cases, true);
  assert.equal(scope.flags.run_e2e_tests, true);

  assert.equal(scope.flags.run_js_packages, false);
  assert.equal(scope.flags.run_unit_vm, false);
  assert.equal(scope.flags.run_vm_fast, false);
  assert.equal(scope.flags.run_docs, false);
  assert.equal(scope.flags.run_plugins, false);
  assert.equal(scope.flags.run_go_cross_platform, false);
});

test("parser changes recheck the components that link the parser", () => {
  const scope = computeScope({
    changedFiles: ["flick-syntax/src/syntax/parser/expr.rs"],
    isPr: true,
    graph,
  });
  for (const backend of ["flick-backend-js", "flick-backend-go", "flick-backend-wasm"]) {
    assert.ok(scope.affected_crates.includes(backend), backend);
  }
  assert.equal(scope.flags.run_backends, true);
});

test("IDE-only changes skip backend component checks", () => {
  const scope = computeScope({
    changedFiles: ["flick-core/src/ide/actions/match_on.rs"],
    isPr: true,
    graph,
  });
  assert.equal(scope.flags.run_backends, false);
});

test("docs site edit runs only docs site and docs_examples_check", () => {
  const scope = computeScope({
    changedFiles: ["docs/src/content/docs/handbook/getting-started.md"],
    isPr: true,
    graph,
  });
  assert.equal(scope.flags.run_docs, true);
  assert.equal(scope.flags.run_docs_examples, true);
  assert.equal(scope.flags.run_lint_rust, false);
  assert.equal(scope.flags.run_unit_core, false);
  assert.equal(scope.flags.run_unit_flick, false);
  assert.equal(scope.flags.run_e2e_tests, false);
  assert.equal(scope.flags.run_vm_fast, false);
});

test("non-site docs markdown checks fences via docs_examples without launching Playwright", () => {
  const scope = computeScope({
    changedFiles: ["docs/agents/validation.md"],
    isPr: true,
    graph,
  });
  assert.equal(scope.flags.run_docs_examples, true);
  assert.equal(scope.flags.run_docs, false);
  assert.equal(scope.flags.run_lint_rust, false);
});

test("an edit of the rewrite catalog runs the unit test that reads it", () => {
  const scope = computeScope({ changedFiles: ["docs/formal/rewrite-catalog.md"], isPr: true, graph });
  assert.equal(scope.flags.run_unit_core, true);
  assert.equal(scope.flags.run_unit_flick, false);
});

test("editor-only and top-level doc-only edits skip unrelated suites", () => {
  const emacs = computeScope({ changedFiles: ["editors/emacs/flick-repl.el"], isPr: true, graph });
  assert.equal(emacs.flags.run_emacs, true);
  assert.equal(emacs.flags.run_lint_rust, false);
  assert.equal(emacs.flags.run_zed, false);

  const zed = computeScope({ changedFiles: ["editors/zed/src/lib.rs"], isPr: true, graph });
  assert.equal(zed.flags.run_zed, true);
  assert.equal(zed.flags.run_lint_rust, false);

  const readme = computeScope({ changedFiles: ["README.md", "AGENTS.md", "cubical/src/Flick/Bags.agda"], isPr: true, graph });
  assert.ok(Object.values(readme.flags).every((v) => v === false));
});

test("formal, postgres, conduit, and budget edits trigger only their own gates on PR", () => {
  const formal = computeScope({ changedFiles: ["formal/Formal/Core.lean"], isPr: true, graph });
  assert.equal(formal.flags.run_lean, true);
  assert.equal(formal.flags.run_model_reference, true);
  assert.equal(formal.flags.run_lint_rust, false);

  const postgres = computeScope({ changedFiles: ["tests/postgres/tx.fl"], isPr: true, graph });
  assert.equal(postgres.flags.run_postgres, true);
  assert.equal(postgres.flags.run_lint_rust, false);

  const conduit = computeScope({ changedFiles: ["examples/conduit/server/src/Main.fl"], isPr: true, graph });
  assert.equal(conduit.flags.run_conduit, true);
  assert.equal(conduit.flags.run_lint_rust, false);

  const budgets = computeScope({ changedFiles: ["tools/perf/budgets.json"], isPr: true, graph });
  assert.equal(budgets.flags.run_ratchet, true);
  assert.equal(budgets.flags.run_lint_rust, false);
  assert.equal(budgets.flags.run_e2e_tests, false);

  const budgetsOnMain = computeScope({ changedFiles: ["tools/perf/budgets.json"], isPr: false, graph });
  assert.equal(budgetsOnMain.flags.run_ratchet, false);
});

test("semantic-identity edits run Linux vectors on PR and cross-platform only in full mode", () => {
  const prScope = computeScope({
    changedFiles: ["flick-core/src/ir/identity/hash.rs"],
    isPr: true,
    graph,
  });
  assert.equal(prScope.flags.run_semantic_linux, true);
  assert.equal(prScope.flags.run_semantic_cross_platform, false);

  const full = computeScope({ mode: "full", isPr: false, graph });
  assert.equal(full.is_full, true);
  assert.equal(full.flags.run_semantic_linux, true);
  assert.equal(full.flags.run_semantic_cross_platform, true);
  assert.equal(full.flags.run_go_cross_platform, true);
  assert.equal(full.flags.run_vm_cross_platform, true);
  assert.equal(full.flags.run_vm_heavy, true);
  assert.equal(full.flags.run_lean, true);
  assert.equal(full.flags.run_model_vm, true);
  assert.equal(full.flags.run_model_reference, true);
  assert.equal(full.flags.run_docs_examples, false); // covered by run_unit_core
});

test("effect-ts edits enable flick-effect-surface coverage without running all crates", () => {
  const scope = computeScope({
    changedFiles: ["packages/effect-ts/src/index.ts"],
    isPr: true,
    graph,
  });
  assert.equal(scope.flags.run_unit_crates, true);
  assert.equal(scope.flags.run_unit_crates_effect_coverage, true);
  assert.equal(scope.unit_crates_packages, "flick-effect-surface");
});

test("package edits test the crate that classifies their bindings", () => {
  const scope = computeScope({ changedFiles: ["packages/device/src/Device/Host.fl"], isPr: true, graph });
  const crates = scope.unit_crates_packages;
  assert.ok(crates === "ALL" || crates.split(" ").includes("flick-backend-support"), crates);
});

test("unrecognized top-level paths and null file lists fail closed to Linux checks", () => {
  const unknown = computeScope({ changedFiles: ["brand-new-subsystem/foo.rs"], isPr: true, graph });
  assert.equal(unknown.lint_rust_scope, "workspace");
  assert.equal(unknown.flags.run_unit_core, true);
  assert.equal(unknown.flags.run_e2e_tests, true);
  assert.equal(unknown.flags.run_go_cross_platform, false);

  const fallback = computeScope({ changedFiles: null, isPr: true, graph });
  assert.equal(fallback.lint_rust_scope, "workspace");
  assert.equal(fallback.flags.run_e2e_tests, true);
  assert.equal(fallback.flags.run_vm_fast, true);
  assert.equal(fallback.flags.run_go_cross_platform, false);
});

test("every tracked top-level file and directory is classified (never hits fallback)", () => {
  const tracked = execFileSync("git", ["ls-files"], { cwd: repoRoot, encoding: "utf8" })
    .trim()
    .split(/\r?\n/);
  // Sample one file per top-level directory and per top-level file.
  const samples = new Map();
  for (const file of tracked) {
    const key = file.includes("/") ? file.split("/").slice(0, 2).join("/") : file;
    if (!samples.has(key)) samples.set(key, file);
  }
  for (const file of samples.values()) {
    const scope = computeScope({ changedFiles: [file], isPr: true, graph });
    assert.ok(
      !scope.reasons.includes("workspace-wide or fallback Linux scope"),
      `tracked path ${file} fell through to unclassified fallback`,
    );
  }
});

test("area overrides select focused suites and summary renders cleanly", () => {
  const vmArea = computeScope({ area: "vm", graph });
  assert.equal(vmArea.mode, "area");
  assert.equal(vmArea.flags.run_vm_fast, true);
  assert.equal(vmArea.flags.run_vm_heavy, true);
  assert.equal(vmArea.flags.run_docs, false);

  const summary = formatScopeSummary(vmArea);
  assert.match(summary, /## CI Scope/);
  assert.match(summary, /vm_fast/);
});

test("VM release archive tooling and release workflow enable vm-release-archives", () => {
  const toolScope = computeScope({
    changedFiles: ["tools/release/vm-archives.mjs"],
    isPr: true,
    graph,
  });
  assert.equal(toolScope.flags.run_vm_release_archives, true);
  assert.equal(toolScope.flags.run_docs, false);

  const releaseScope = computeScope({
    changedFiles: [".github/workflows/release.yml"],
    isPr: true,
    graph,
  });
  assert.equal(releaseScope.flags.run_vm_release_archives, true);
});

test("every workflow reference to needs.changes.outputs.* matches changes.outputs and ci-scope.mjs", async () => {
  const { readFileSync } = await import("node:fs");
  const full = computeScope({ mode: "full", graph });
  const produced = new Set([
    "mode",
    "is_full",
    "changed_count",
    "lint_rust_scope",
    "lint_rust_packages",
    "unit_crates_packages",
    ...Object.keys(full.flags),
  ]);

  for (const wf of ["ci.yml", "vm.yml", "semantic-identity.yml"]) {
    const text = readFileSync(path.join(repoRoot, ".github/workflows", wf), "utf8");
    const outputsMatch = text.match(/  changes:\n[\s\S]*?\n    outputs:\n((?:      [a-z0-9_]+: .+\n)+)/);
    assert.ok(outputsMatch, `${wf}: missing changes.outputs block`);
    const declared = new Set(
      outputsMatch[1]
        .trim()
        .split("\n")
        .map((line) => line.trim().split(":")[0]),
    );
    for (const key of declared) {
      assert.ok(produced.has(key), `${wf}: changes.outputs.${key} is not emitted by ci-scope.mjs`);
    }
    const referenced = [...text.matchAll(/needs\.changes\.outputs\.([a-z0-9_]+)/g)].map((m) => m[1]);
    assert.ok(referenced.length > 0, `${wf}: expected at least one needs.changes.outputs.* reference`);
    for (const key of referenced) {
      assert.ok(declared.has(key), `${wf}: references needs.changes.outputs.${key} which is missing from changes.outputs`);
    }
  }
});

test("the fullstack browser job follows the starter, Vite integration and installed server", () => {
  for (const file of [
    "flick/tests/cli/cli_fullstack/Main.fl",
    "flick/tests/cli/cli_fullstack/server.test.mjs",
    "backends/js/src/component/templates/fullstack/Api.fl",
    "flick/tests/cli/cli_fullstack/browser.test.mjs",
    "tools/astro-flick/vite.mjs",
    "flick/src/commands/build.rs",
  ]) {
    const { flags } = computeScope({ changedFiles: [file], isPr: true, graph });
    assert.equal(flags.run_conduit, true, file);
  }
});
