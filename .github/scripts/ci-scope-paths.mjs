// Path classification rules and flag constants for changed-scope CI.
import { crateForFile } from "./ci-workspace-graph.mjs";

export const ALL_FLAGS = [
  "run_ratchet",
  "run_zed",
  "run_emacs",
  "run_lint_rust",
  "run_lint_features_core",
  "run_lint_features_vm",
  "run_lint_wasm32_compiler",
  "run_lint_wasm32_vm",
  "run_unit_core",
  "run_docs_examples",
  "run_unit_flick",
  "run_unit_crates",
  "run_unit_crates_effect_coverage",
  "run_unit_vm",
  "run_features_core",
  "run_features_vm",
  "run_e2e_tests",
  "run_e2e_cases",
  "run_js_packages",
  "run_go_linux",
  "run_kernel",
  "run_memory_contract",
  "run_backends",
  "run_plugins",
  "run_default_backend_release",
  "run_docs",
  "run_type_level_examples",
  "run_lean",
  "run_nix",
  "run_postgres",
  "run_conduit",
  "run_model_reference",
  "run_model_vm",
  "run_go_cross_platform",
  "run_vm_fast",
  "run_vm_graphics_linux",
  "run_vm_release_archives",
  "run_vm_wasm",
  "run_vm_cross_platform",
  "run_vm_heavy",
  "run_semantic_linux",
  "run_semantic_cross_platform",
];

export const CORE_FEATURE_CRATES = new Set([
  "flick-core",
  "flick-backend",
  "flick-wasmtime-host",
  "flick-ffi",
]);

export const VM_FEATURE_CRATES = new Set([
  "flick-vm-alloc",
  "flick-vm-heap",
  "flick-vm-core",
  "flick-vm-stdlib",
  "flick-vm-kernel",
  "flick-vm-reference",
  "flick-vm-engine",
  "flick-vm-host",
  "flick-vm",
]);

export const VM_CRATES = new Set([
  ...VM_FEATURE_CRATES,
  "flick-vm-c",
  "flick-vm-wasm",
  "flick-test-vm-fixture",
  "flick-test-vm-bytes",
  "flick-test-ffi-sample",
]);

export const DEDICATED_UNIT_CRATES = new Set(["flick", "flick-core", "flick-vm", "flick-model"]);

const DOC_ONLY_TOP_LEVEL = new Set([
  "AGENTS.md",
  "CHANGELOG-0.1.md",
  "CHANGELOG-0.2.md",
  "CHANGELOG-0.3.md",
  "CHANGELOG-0.4.md",
  "CHANGELOG-0.5.md",
  "CHANGELOG-0.6-build.md",
  "CHANGELOG-0.6-machine.md",
  "CHANGELOG-0.6-memory.md",
  "CHANGELOG-0.6-vm.md",
  "CHANGELOG.md",
  "CONTRIBUTING.md",
  "DESIGN.md",
  "LICENSE",
  "PRODUCT.md",
  "README.md",
  ".agents",
  ".cursor",
  ".impeccable",
  "cubical",
  ".omx",
  ".omx-state-locks",
  ".omx-state-locks.identity.json",
  ".DS_Store",
  ".gitignore",
  ".gitattributes",
  "rustfmt.toml",
]);

const BUDGET_AND_PERF_PREFIXES = ["tools/perf/", "tools/bench/", "tools/load/", "tools/bundle-size/"];
const BUDGET_EXACT = new Set(["justfile"]);
const NIX_EXACT = new Set(["flake.nix", "flake.lock", "Cargo.lock", "rust-toolchain.toml", ".github/workflows/ci.yml"]);

const CI_CORE_FILES = new Set([
  ".github/workflows/ci.yml",
  ".github/workflows/ci-lint.yml",
  ".github/workflows/ci-e2e.yml",
  ".github/workflows/ci-unit.yml",
  ".github/scripts/ci-scope.mjs",
  ".github/scripts/ci-scope-paths.mjs",
  ".github/scripts/ci-workspace-graph.mjs",
]);

const WORKSPACE_WIDE_FILES = new Set([
  "Cargo.toml",
  "Cargo.lock",
  "rust-toolchain.toml",
  ".cargo/config.toml",
  ".config/nextest.toml",
  "justfile",
  "just/aeneas.just",
  "just/backends.just",
  ".tool-versions",
]);

const TYPE_LEVEL_EXAMPLES = [
  "examples/type-level-basics/",
  "examples/type-literals/",
  "examples/type-recursion/",
  "examples/type-library/",
  "examples/row-policies/",
  "examples/type-level-sonar/",
  "examples/type-level-records/",
  "examples/advent-of-typescript-2023/",
];

export const BACKEND_CRATES = new Set([
  "flick-backend-js",
  "flick-backend-go",
  "flick-backend-wasm",
  "flick-backend-native",
  "flick-backend",
  "flick-test-backend",
  "flick-test-wasm-peer",
  "flick-component-build",
  "flick-wit",
]);

const PLUGIN_EXTRA_CRATES = new Set([
  "flick-test-pairs",
  "flick-test-meta",
  "flick-example-typed-dsl",
  "flick-test-vm-fixture",
  "flick-test-vm-bytes",
]);

const MEMORY_CRATES = new Set([
  "flick-ir",
  "flick-vm-alloc",
  "flick-vm-heap",
  "flick-vm-core",
  "flick-vm-engine",
  "flick-vm-reference",
  "flick-vm-kernel",
]);

const DOCS_SITE_PREFIXES = [
  "docs/src/",
  "docs/scripts/",
  "docs/test/",
  "docs/e2e/",
  "docs/tour/",
  "docs/course/",
  "docs/exercises/",
  "docs/public/",
  "docs/astro",
  "docs/playwright",
];

const STANDALONE_TOOL_PREFIXES = [
  "tools/perf/",
  "tools/load/",
  "tools/bench/",
  "tools/bundle-size/",
  "tools/fusion-bench/",
  "tools/release/",
  "tools/go-",
  "tools/stress/",
  "tools/tokens/",
  "tools/lsp-bench/",
  "tools/playground-bench/",
  "tools/unicode-case/",
  "tools/unicode-normalize/",
];

export const emptyFlags = () => Object.fromEntries(ALL_FLAGS.map((k) => [k, false]));

function classifyCrateFile(file, crate, state) {
  const { flags, reasons, crateSeeds } = state;
  const isCoreGoOnly = crate === "flick-core" && file.startsWith("flick-core/src/codegen/go/");
  if (crate === "flick-core") {
    state.touchedCore = true;
    if (!isCoreGoOnly) state.coreGoOnly = false;
  }
  crateSeeds.push({ crate, defaultFeatureOnly: isCoreGoOnly });
  reasons.add(`crate ${crate}`);

  if (crate === "flick-ir" || file.startsWith("flick-core/src/ir/identity")) flags.run_semantic_linux = true;
  if (crate === "flick-model") flags.run_model_reference = true;
  if (crate === "flick-wasm") flags.run_docs = true;
  if (crate === "flick-vm-wasm") {
    flags.run_vm_wasm = true;
    flags.run_docs = true;
  }
  if (crate === "flick-vm-host") flags.run_vm_graphics_linux = true;
  if (crate === "flick-vm") {
    if (
      file === "vm/flick-vm/tests/graphics.rs" ||
      file.startsWith("vm/flick-vm/tests/graphics/") ||
      file === "vm/flick-vm/tests/sandbox.rs"
    ) {
      flags.run_vm_graphics_linux = true;
    }
    if (file === "vm/flick-vm/tests/wasm_deps.rs") flags.run_vm_wasm = true;
    if (file === "vm/flick-vm/Cargo.toml" || file === "vm/flick-vm/release.toml") {
      flags.run_vm_release_archives = true;
    }
  }
  if (file === "flick/src/vm/binary.rs") flags.run_vm_release_archives = true;
  if (crate === "flick-plugin-sql" || file === "flick/tests/sql_postgres.rs") flags.run_postgres = true;
  if (file.startsWith("backends/js/package/") || file === "flick/tests/default_backend.rs" || file.startsWith("flick/src/backends/")) {
    flags.run_default_backend_release = true;
  }
  if (crate.startsWith("flick-plugin") || PLUGIN_EXTRA_CRATES.has(crate) || file === "flick/tests/plugins.rs" || file.startsWith("flick/src/plugin")) {
    flags.run_plugins = true;
  }
  if (crate === "flick-wasmtime-host") {
    flags.run_backends = true;
    flags.run_plugins = true;
  }
  if (crate === "flick-wasm-profile") flags.run_memory_contract = true;
  if (crate === "flick-backend-support") {
    flags.run_backends = true;
    flags.run_kernel = true;
    flags.run_memory_contract = true;
  }
  if (MEMORY_CRATES.has(crate) || file.startsWith("flick-core/src/ir/") || file.startsWith("flick-core/src/opt/")) {
    flags.run_memory_contract = true;
  }
}

function classifyNonCrateFile(file, state) {
  const { flags, reasons, crateSeeds } = state;

  if (file.startsWith("editors/")) {
    if (file.startsWith("editors/zed/")) flags.run_zed = true;
    else if (file.startsWith("editors/emacs/")) flags.run_emacs = true;
    else if (file.startsWith("editors/tree-sitter-flick/") || file.startsWith("editors/vscode/")) flags.run_docs = true;
    reasons.add(`editor (${file})`);
    return;
  }

  if (file.startsWith("docs/")) {
    if (
      DOCS_SITE_PREFIXES.some((p) => file.startsWith(p)) ||
      file === "docs/package.json" ||
      file === "docs/tsconfig.json" ||
      file === "docs/error-examples.txt"
    ) {
      flags.run_docs = true;
      flags.run_docs_examples = true;
      reasons.add(`docs site (${file})`);
    } else if (file.endsWith(".md") || file.endsWith(".mdx")) {
      flags.run_docs_examples = true;
      reasons.add(`docs prose (${file})`);
    }
    // a unit test of flick-core reads the tables of this page
    if (file === "docs/formal/rewrite-catalog.md") flags.run_unit_core = true;
    return;
  }

  if (file.startsWith("formal/")) {
    flags.run_lean = true;
    flags.run_model_reference = true;
    reasons.add(`formal (${file})`);
    return;
  }

  if (file.startsWith("runtime/")) {
    flags.run_js_packages = true;
    flags.run_e2e_tests = true;
    flags.run_e2e_cases = true;
    flags.run_kernel = true;
    flags.run_docs = true;
    flags.run_memory_contract = true;
    reasons.add(`js runtime (${file})`);
    return;
  }

  if (file.startsWith("runtime-go/")) {
    flags.run_go_linux = true;
    flags.run_e2e_tests = true;
    flags.run_e2e_cases = true;
    flags.run_kernel = true;
    flags.run_memory_contract = true;
    reasons.add(`go runtime (${file})`);
    return;
  }

  if (file.startsWith("packages/")) {
    if (file.startsWith("packages/effect-ts/")) {
      crateSeeds.push({ crate: "flick-effect-surface", defaultFeatureOnly: false });
      flags.run_js_packages = true;
      flags.run_e2e_tests = true;
      flags.run_e2e_cases = true;
      flags.run_kernel = true;
      flags.run_docs = true;
    } else if (file.startsWith("packages/plugin-sdk/")) {
      flags.run_plugins = true;
    } else {
      crateSeeds.push({ crate: "flick-core", defaultFeatureOnly: false });
      // its tests give every binding of the packages a class
      crateSeeds.push({ crate: "flick-backend-support", defaultFeatureOnly: false });
      flags.run_docs = true;
      flags.run_kernel = true;
      flags.run_go_linux = true;
      flags.run_js_packages = true;
      flags.run_vm_fast = true;
    }
    reasons.add(`package (${file})`);
    return;
  }

  if (file.startsWith("backends/")) {
    flags.run_backends = true;
    if (file.startsWith("backends/js/")) {
      flags.run_js_packages = true;
      flags.run_e2e_cases = true;
      flags.run_docs = true;
      if (file.startsWith("backends/js/package/")) flags.run_default_backend_release = true;
    } else if (file.startsWith("backends/go/")) {
      flags.run_go_linux = true;
      flags.run_e2e_cases = true;
    }
    reasons.add(`backend asset (${file})`);
    return;
  }

  if (file.startsWith("vm/")) {
    flags.run_vm_fast = true;
    flags.run_unit_vm = true;
    if (file.startsWith("vm/tools/wasm/")) flags.run_vm_wasm = true;
    if (file.startsWith("vm/tests/plugin-")) flags.run_plugins = true;
    if (file.startsWith("vm/mobile/")) flags.run_vm_graphics_linux = true;
    if (file.startsWith("vm/bench/sprites")) {
      flags.run_vm_graphics_linux = true;
      flags.run_unit_core = true;
    }
    reasons.add(`vm support (${file})`);
    return;
  }

  if (file.startsWith("tests/")) {
    if (file.startsWith("tests/check/") || file.startsWith("tests/syntax/")) {
      flags.run_unit_core = true;
      flags.run_e2e_tests = true;
    } else if (file.startsWith("tests/run/")) {
      flags.run_e2e_cases = true;
      flags.run_vm_fast = true;
      if (file.startsWith("tests/run/model")) flags.run_model_reference = true;
      if (file.startsWith("tests/run/sql/")) flags.run_postgres = true;
    } else if (file.startsWith("tests/language/")) {
      flags.run_go_linux = true;
      flags.run_vm_fast = true;
      flags.run_kernel = true;
    } else if (file.startsWith("tests/kernel/")) flags.run_kernel = true;
    else if (file.startsWith("tests/postgres/")) flags.run_postgres = true;
    else if (file.startsWith("tests/book/")) flags.run_docs = true;
    else if (file.startsWith("tests/plugins/")) flags.run_plugins = true;
    else if (file.startsWith("tests/backends/")) flags.run_backends = true;
    else if (file.startsWith("tests/revisions/")) {
      flags.run_unit_flick = true;
      flags.run_unit_core = true;
    }
    else if (file.startsWith("tests/index_induction/")) {
      flags.run_unit_core = true;
      flags.run_model_reference = true;
    }
    else {
      flags.run_e2e_tests = true;
      flags.run_unit_core = true;
    }
    reasons.add(`tests (${file})`);
    return;
  }

  if (file.startsWith("examples/")) {
    if (file.startsWith("examples/conduit/")) flags.run_conduit = true;
    else if (TYPE_LEVEL_EXAMPLES.some((p) => file.startsWith(p))) flags.run_type_level_examples = true;
    else if (file.startsWith("examples/typed-dsl/")) flags.run_plugins = true;
    else if (file.startsWith("examples/threshold/")) flags.run_vm_fast = true;
    else if (
      file.startsWith("examples/embed-") ||
      file.startsWith("examples/vm-mobile/") ||
      file.startsWith("examples/vm-triangle/") ||
      file.startsWith("examples/vm-window/")
    ) {
      flags.run_vm_fast = true;
      if (!file.startsWith("examples/embed-")) flags.run_vm_graphics_linux = true;
      if (file.startsWith("examples/vm-triangle/") || file.startsWith("examples/vm-window/")) {
        flags.run_unit_flick = true;
        flags.run_unit_core = true;
      }
    } else {
      flags.run_e2e_tests = true;
      flags.run_unit_flick = true;
    }
    reasons.add(`example (${file})`);
    return;
  }

  if (file.startsWith("tools/")) {
    if (file.startsWith("tools/style/")) flags.run_lint_rust = true;
    else if (file === "tools/rt-exports.mjs" || file.startsWith("tools/dts-importer/") || file.startsWith("tools/content-mapper/")) {
      flags.run_js_packages = true;
      flags.run_e2e_tests = true;
    } else if (["tools/astro-flick/", "tools/browser-llvm/", "tools/repl-rooms/", "tools/wasm-dedup/"].some((p) => file.startsWith(p))) {
      flags.run_docs = true;
    } else if (file.startsWith("tools/backend-") || file.startsWith("tools/wasm-perceus/")) {
      flags.run_backends = true;
      if (file.startsWith("tools/wasm-perceus/")) flags.run_memory_contract = true;
    } else if (file.startsWith("tools/memory-contract/")) flags.run_memory_contract = true;
    else if (file.startsWith("tools/http-compat/")) flags.run_conduit = true;
    else if (file.startsWith("tools/semantic-identity/")) flags.run_semantic_linux = true;
    else if (file.startsWith("tools/language-rt/")) flags.run_go_linux = true;
    else if (file.startsWith("tools/plugin-bench/")) flags.run_plugins = true;
    else if (file.startsWith("tools/agent-bench/")) flags.run_unit_flick = true;
    else if (file.startsWith("tools/release/vm-archives")) {
      flags.run_vm_release_archives = true;
    } else if (!STANDALONE_TOOL_PREFIXES.some((p) => file.startsWith(p))) state.unknownPathHit = true;
    reasons.add(`tools (${file})`);
    return;
  }

  state.unknownPathHit = true;
  reasons.add(`unclassified path (${file})`);
}

/** Classify every changed file into initial flags, crate seeds, and fallback state. */
export function classifyChangedPaths(files, { isPr = false, graph }) {
  const state = {
    flags: emptyFlags(),
    reasons: new Set(),
    crateSeeds: [],
    workspaceWideRust: false,
    unknownPathHit: false,
    coreGoOnly: true,
    touchedCore: false,
  };

  for (const file of files) {
    const top = file.split("/")[0];
    // The Conduit job also drives the installed fullstack starter and the
    // external HTTP consumer. Keep each path's normal compiler checks too.
    if (file.startsWith("backends/js/src/component/templates/fullstack/") ||
        file.startsWith("flick/tests/cli/cli_fullstack") ||
        file === "flick/src/commands/build.rs" || file === "tools/astro-flick/vite.mjs") {
      state.flags.run_conduit = true;
      state.reasons.add(`fullstack consumer (${file})`);
    }
    if (BUDGET_EXACT.has(file) || BUDGET_AND_PERF_PREFIXES.some((p) => file.startsWith(p))) {
      if (isPr) {
        state.flags.run_ratchet = true;
        state.reasons.add(`ratchet (${file})`);
      }
    }
    if (NIX_EXACT.has(file) || file.startsWith("nix/")) {
      state.flags.run_nix = true;
      state.reasons.add(`nix (${file})`);
      if (file === "flake.nix" || file === "flake.lock" || file.startsWith("nix/")) continue;
    }
    if (DOC_ONLY_TOP_LEVEL.has(top) || file.endsWith("/AGENTS.md")) continue;

    if (file === "action.yml" || file.startsWith(".github/")) {
      if (CI_CORE_FILES.has(file)) {
        state.workspaceWideRust = true;
        state.flags.run_docs = true;
        state.flags.run_vm_fast = true;
        state.flags.run_semantic_linux = true;
      } else if (file === ".github/workflows/ci-docs.yml" || file === ".github/workflows/docs.yml") state.flags.run_docs = true;
      else if (file === ".github/workflows/vm.yml") {
        state.flags.run_vm_fast = true;
        state.flags.run_vm_release_archives = true;
      } else if (file === ".github/workflows/release.yml") {
        state.flags.run_vm_release_archives = true;
      } else if (file === ".github/workflows/semantic-identity.yml") state.flags.run_semantic_linux = true;
      else if (file === ".github/workflows/conduit-compat.yml") state.flags.run_conduit = true;
      state.reasons.add(`github (${file})`);
      continue;
    }

    if (WORKSPACE_WIDE_FILES.has(file)) {
      state.workspaceWideRust = true;
      Object.assign(state.flags, {
        run_docs: true,
        run_js_packages: true,
        run_go_linux: true,
        run_vm_fast: true,
        run_backends: true,
        run_plugins: true,
        run_kernel: true,
        run_memory_contract: true,
      });
      state.reasons.add(`workspace config (${file})`);
      continue;
    }

    if (file === "package.json" || file === "pnpm-lock.yaml" || file === "pnpm-workspace.yaml") {
      state.flags.run_js_packages = true;
      state.flags.run_docs = true;
      state.flags.run_e2e_cases = true;
      state.reasons.add(`js workspace manifest (${file})`);
      continue;
    }

    const crate = crateForFile(file, graph);
    if (crate) classifyCrateFile(file, crate, state);
    else classifyNonCrateFile(file, state);
  }

  return state;
}
