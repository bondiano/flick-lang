// Classify changed files against the Cargo workspace graph and repository areas
// so pull requests and pushes to `main` run only affected Linux checks, while
// nightly, release, `ci:full`, and manual full runs exercise the complete suite.
//
//   node .github/scripts/ci-scope.mjs [--mode auto|full] [--area all|...] \
//     [--files a,b | --files-file path | --base ref] \
//     [--github-output path] [--summary path] [--json]
import { execFileSync } from "node:child_process";
import { appendFileSync, existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import {
  ALL_FLAGS,
  BACKEND_CRATES,
  classifyChangedPaths,
  CORE_FEATURE_CRATES,
  DEDICATED_UNIT_CRATES,
  emptyFlags,
  VM_CRATES,
  VM_FEATURE_CRATES,
} from "./ci-scope-paths.mjs";
import {
  affectedCrates,
  crateForFile,
  DEFAULT_ROOT,
  loadWorkspaceGraph,
  normalizePath,
} from "./ci-workspace-graph.mjs";

export { affectedCrates, crateForFile, loadWorkspaceGraph } from "./ci-workspace-graph.mjs";

const LINT_GROUP_FLAGS = [
  "run_lint_rust",
  "run_lint_features_core",
  "run_lint_features_vm",
  "run_lint_wasm32_compiler",
  "run_lint_wasm32_vm",
  "run_zed",
  "run_emacs",
];

const E2E_GROUP_FLAGS = [
  "run_e2e_tests",
  "run_e2e_cases",
  "run_js_packages",
  "run_go_linux",
  "run_kernel",
  "run_memory_contract",
  "run_backends",
  "run_plugins",
  "run_default_backend_release",
  "run_type_level_examples",
  "run_postgres",
];

function withGroupFlags(flags) {
  return {
    ...flags,
    run_lint_group: LINT_GROUP_FLAGS.some((k) => flags[k]),
    run_e2e_group: E2E_GROUP_FLAGS.some((k) => flags[k]),
  };
}

function fullLinuxScope(graph, { isPr = false, ratchet = false, nix = false, docs = true, vm = true, semantic = false } = {}) {
  const flags = emptyFlags();
  Object.assign(flags, {
    run_ratchet: isPr && ratchet,
    run_lint_rust: true,
    run_lint_features_core: true,
    run_lint_features_vm: vm,
    run_lint_wasm32_compiler: true,
    run_lint_wasm32_vm: vm,
    run_unit_core: true,
    run_unit_flick: true,
    run_unit_crates: true,
    run_unit_crates_effect_coverage: true,
    run_unit_vm: vm,
    run_features_core: true,
    run_features_vm: vm,
    run_e2e_tests: true,
    run_e2e_cases: true,
    run_js_packages: true,
    run_go_linux: true,
    run_kernel: true,
    run_memory_contract: true,
    run_backends: true,
    run_plugins: true,
    run_docs: docs,
    run_nix: nix,
    run_vm_fast: vm,
    run_semantic_linux: semantic,
  });

  return {
    mode: "changed",
    is_full: false,
    changed_count: "all",
    lint_rust_scope: "workspace",
    lint_rust_packages: "",
    unit_crates_packages: "ALL",
    affected_crates: [...graph.crateToDir.keys()].sort(),
    reasons: ["workspace-wide or fallback Linux scope"],
    flags: withGroupFlags(flags),
  };
}

function fullModeScope(graph, { isPr = false } = {}) {
  const flags = Object.fromEntries(ALL_FLAGS.map((k) => [k, true]));
  flags.run_docs_examples = false; // covered by run_unit_core
  flags.run_ratchet = isPr;
  return {
    mode: "full",
    is_full: true,
    changed_count: "all",
    lint_rust_scope: "workspace",
    lint_rust_packages: "",
    unit_crates_packages: "ALL",
    affected_crates: [...graph.crateToDir.keys()].sort(),
    reasons: ["full mode requested (nightly / release / ci:full / workflow_dispatch)"],
    flags: withGroupFlags(flags),
  };
}

function areaOverrideScope(area, graph, { isPr = false } = {}) {
  const flags = emptyFlags();
  let lintScope = "none";
  let lintPkgs = "";
  let unitCratesPkgs = "";

  switch (area) {
    case "compiler":
      Object.assign(flags, {
        run_lint_rust: true,
        run_lint_features_core: true,
        run_lint_wasm32_compiler: true,
        run_unit_core: true,
        run_unit_flick: true,
        run_unit_crates: true,
        run_unit_crates_effect_coverage: true,
        run_features_core: true,
        run_e2e_tests: true,
        run_e2e_cases: true,
        run_kernel: true,
        run_memory_contract: true,
        run_semantic_linux: true,
      });
      lintScope = "workspace";
      unitCratesPkgs = "ALL";
      break;
    case "vm":
      Object.assign(flags, {
        run_lint_rust: true,
        run_lint_features_vm: true,
        run_lint_wasm32_vm: true,
        run_unit_vm: true,
        run_features_vm: true,
        run_vm_fast: true,
        run_vm_graphics_linux: true,
        run_vm_release_archives: true,
        run_vm_wasm: true,
        run_vm_heavy: true,
        run_memory_contract: true,
      });
      lintScope = "targeted";
      lintPkgs = [...VM_CRATES].sort().join(" ");
      break;
    case "docs":
      flags.run_docs = true;
      flags.run_docs_examples = true;
      break;
    case "go":
      Object.assign(flags, { run_go_linux: true, run_go_cross_platform: true, run_e2e_cases: true, run_kernel: true, run_backends: true });
      break;
    case "js":
      Object.assign(flags, { run_js_packages: true, run_e2e_cases: true, run_kernel: true, run_docs: true });
      break;
    case "backends":
      Object.assign(flags, { run_backends: true, run_default_backend_release: true, run_memory_contract: true });
      break;
    case "plugins":
      flags.run_plugins = true;
      break;
    case "formal":
      flags.run_lean = true;
      flags.run_model_reference = true;
      break;
    case "conduit":
      flags.run_conduit = true;
      break;
    case "postgres":
      flags.run_postgres = true;
      break;
    default:
      return fullModeScope(graph, { isPr });
  }

  return {
    mode: "area",
    is_full: false,
    changed_count: "area",
    lint_rust_scope: lintScope,
    lint_rust_packages: lintPkgs,
    unit_crates_packages: unitCratesPkgs,
    affected_crates: [],
    reasons: [`explicit area override: ${area}`],
    flags: withGroupFlags(flags),
  };
}

/**
 * Pure classification of `changedFiles` into CI job flags and targeted crate lists.
 * Passing `changedFiles = null` triggers a safe fail-closed Linux scope.
 */
export function computeScope({
  mode = "auto",
  area = "all",
  changedFiles = null,
  isPr = false,
  graph = loadWorkspaceGraph(),
} = {}) {
  if (area && area !== "all") return areaOverrideScope(area, graph, { isPr });
  if (mode === "full") return fullModeScope(graph, { isPr });
  if (changedFiles === null) {
    return fullLinuxScope(graph, { isPr, ratchet: isPr, nix: true, docs: true, vm: true, semantic: true });
  }

  const files = [...new Set(changedFiles.map(normalizePath).filter(Boolean))].sort();
  if (files.length === 0) {
    return {
      mode: "changed",
      is_full: false,
      changed_count: 0,
      lint_rust_scope: "none",
      lint_rust_packages: "",
      unit_crates_packages: "",
      affected_crates: [],
      reasons: ["no changed files detected"],
      flags: withGroupFlags(emptyFlags()),
    };
  }

  const state = classifyChangedPaths(files, { isPr, graph });
  const { flags, reasons, crateSeeds, workspaceWideRust, unknownPathHit } = state;

  if (unknownPathHit) {
    return fullLinuxScope(graph, {
      isPr,
      ratchet: flags.run_ratchet,
      nix: flags.run_nix,
      docs: true,
      vm: true,
      semantic: true,
    });
  }

  const affected = workspaceWideRust
    ? new Set(graph.crateToDir.keys())
    : affectedCrates(crateSeeds, graph);
  const hasAffected = (name) => affected.has(name);
  const anyAffected = (set) => [...set].some((c) => affected.has(c));

  // The pinned components also change when a dependency such as flick-syntax changes.
  if (anyAffected(BACKEND_CRATES)) flags.run_backends = true;

  if (workspaceWideRust) {
    Object.assign(flags, {
      run_lint_rust: true,
      run_lint_features_core: true,
      run_lint_features_vm: true,
      run_lint_wasm32_compiler: true,
      run_lint_wasm32_vm: true,
      run_unit_core: true,
      run_unit_flick: true,
      run_unit_crates: true,
      run_unit_crates_effect_coverage: true,
      run_unit_vm: true,
      run_features_core: true,
      run_features_vm: true,
      run_e2e_tests: true,
      run_e2e_cases: true,
    });
  } else if (affected.size > 0) {
    flags.run_lint_rust = true;
    const directlyChanged = new Set(crateSeeds.map((s) => s.crate));

    if (anyAffected(CORE_FEATURE_CRATES) || directlyChanged.has("flick")) {
      flags.run_lint_features_core = true;
      flags.run_features_core = true;
    }
    if (anyAffected(VM_FEATURE_CRATES)) {
      flags.run_lint_features_vm = true;
      flags.run_features_vm = true;
    }
    if (hasAffected("flick-wasm")) flags.run_lint_wasm32_compiler = true;
    if (anyAffected(VM_CRATES)) flags.run_lint_wasm32_vm = true;
    if (hasAffected("flick-core")) flags.run_unit_core = true;
    if (hasAffected("flick")) flags.run_unit_flick = true;
    if (hasAffected("flick-vm") || anyAffected(VM_FEATURE_CRATES)) {
      flags.run_unit_vm = true;
      flags.run_vm_fast = true;
    }

    const otherCrates = [...affected].filter((c) => !DEDICATED_UNIT_CRATES.has(c)).sort();
    if (otherCrates.length > 0) {
      flags.run_unit_crates = true;
      if (otherCrates.includes("flick-effect-surface")) flags.run_unit_crates_effect_coverage = true;
    }

    const compilerSurfaceChanged = [
      "flick-core",
      "flick-backend-js",
      "flick-backend-go",
      "flick-backend-support",
      "flick-ir",
      "flick-syntax",
      "flick-diagnostics",
      "flick-ffi",
      "flick-pretty",
    ].some(hasAffected);

    const onlyVmSeed = crateSeeds.length > 0 && crateSeeds.every((s) => VM_CRATES.has(s.crate));
    if ((compilerSurfaceChanged || hasAffected("flick")) && !onlyVmSeed) {
      flags.run_e2e_tests = true;
    }

    if (compilerSurfaceChanged) {
      flags.run_e2e_cases = true;
      const onlyGoBackendSeed =
        crateSeeds.length > 0 &&
        crateSeeds.every(
          (s) => s.crate === "flick-backend-go" || (s.crate === "flick-core" && s.defaultFeatureOnly),
        );
      if (!onlyGoBackendSeed) flags.run_js_packages = true;
      flags.run_go_linux = true;
      flags.run_kernel = true;
      if (hasAffected("flick-wasm")) flags.run_docs = true;
    } else if (hasAffected("flick") && !onlyVmSeed) {
      flags.run_e2e_cases = true;
      flags.run_go_linux = true;
      flags.run_vm_fast = true;
    }
  }

  if (flags.run_unit_core) flags.run_docs_examples = false;

  const useWorkspaceLint =
    workspaceWideRust ||
    (flags.run_lint_rust && affected.size === 0) ||
    affected.size >= Math.ceil(graph.crateToDir.size * 0.65);

  const lint_rust_scope = !flags.run_lint_rust ? "none" : useWorkspaceLint ? "workspace" : "targeted";
  const lint_rust_packages = lint_rust_scope === "targeted" ? [...affected].sort().join(" ") : "";

  const otherCrates = [...affected].filter((c) => !DEDICATED_UNIT_CRATES.has(c)).sort();
  const unit_crates_packages = !flags.run_unit_crates
    ? ""
    : workspaceWideRust || otherCrates.length === 0 || otherCrates.length >= 20
      ? "ALL"
      : otherCrates.join(" ");
  if (unit_crates_packages === "ALL") flags.run_unit_crates_effect_coverage = true;

  return {
    mode: "changed",
    is_full: false,
    changed_count: files.length,
    lint_rust_scope,
    lint_rust_packages,
    unit_crates_packages,
    affected_crates: [...affected].sort(),
    reasons: [...reasons].sort(),
    flags: withGroupFlags(flags),
  };
}

/** Detect changed files from GitHub API or git diff. Returns null to fail closed. */
export function detectChangedFiles({ repoRoot = DEFAULT_ROOT, baseRef = "", env = process.env } = {}) {
  const repo = env.GITHUB_REPOSITORY;
  const event = env.GITHUB_EVENT_NAME;

  if (baseRef) {
    for (const args of [["diff", "--name-only", `${baseRef}...HEAD`], ["diff", "--name-only", baseRef, "HEAD"]]) {
      try {
        const out = execFileSync("git", args, { cwd: repoRoot, encoding: "utf8" });
        return out.trim() ? out.trim().split(/\r?\n/) : [];
      } catch {}
    }
    return null;
  }

  if (event === "pull_request" && repo && env.PR_NUMBER) {
    try {
      const out = execFileSync(
        "gh",
        ["api", `repos/${repo}/pulls/${env.PR_NUMBER}/files`, "--paginate", "--jq", ".[].filename"],
        { cwd: repoRoot, encoding: "utf8", env },
      );
      const files = out.trim() ? out.trim().split(/\r?\n/) : [];
      if (files.length >= 3000) return null;
      return files;
    } catch {}
  }

  if (event === "push" && repo && env.BEFORE_SHA && env.HEAD_SHA && !/^0+$/.test(env.BEFORE_SHA)) {
    try {
      const out = execFileSync(
        "gh",
        ["api", `repos/${repo}/compare/${env.BEFORE_SHA}...${env.HEAD_SHA}`, "--jq", ".files[].filename"],
        { cwd: repoRoot, encoding: "utf8", env },
      );
      const files = out.trim() ? out.trim().split(/\r?\n/) : [];
      if (files.length >= 300) return null;
      return files;
    } catch {}
  }

  if (env.GITHUB_BASE_REF) {
    try {
      execFileSync("git", ["fetch", "--no-tags", "--depth=1", "origin", env.GITHUB_BASE_REF], { cwd: repoRoot, stdio: "ignore" });
      const out = execFileSync("git", ["diff", "--name-only", "FETCH_HEAD", "HEAD"], { cwd: repoRoot, encoding: "utf8" });
      return out.trim() ? out.trim().split(/\r?\n/) : [];
    } catch {
      return null;
    }
  }

  return null;
}

/** Render a concise Markdown summary for `$GITHUB_STEP_SUMMARY`. */
export function formatScopeSummary(scope) {
  const skipGroup = new Set(["run_lint_group", "run_e2e_group"]);
  const entries = Object.entries(scope.flags).filter(([k]) => !skipGroup.has(k));
  const enabled = entries.filter(([, v]) => v).map(([k]) => `\`${k.replace(/^run_/, "")}\``);
  const skipped = entries.filter(([, v]) => !v).map(([k]) => `\`${k.replace(/^run_/, "")}\``);

  const lines = [
    "## CI Scope",
    "",
    `- **Mode**: \`${scope.mode}\` (\`is_full=${scope.is_full}\`)`,
    `- **Changed files**: \`${scope.changed_count}\``,
    `- **Rust lint scope**: \`${scope.lint_rust_scope}\`${scope.lint_rust_packages ? ` (${scope.lint_rust_packages})` : ""}`,
  ];
  if (scope.unit_crates_packages) lines.push(`- **Unit crates**: \`${scope.unit_crates_packages}\``);
  if (scope.reasons.length > 0) {
    lines.push(`- **Reasons**: ${scope.reasons.slice(0, 12).join(", ")}${scope.reasons.length > 12 ? ` (+${scope.reasons.length - 12} more)` : ""}`);
  }
  lines.push(
    "",
    `- **Enabled (${enabled.length})**: ${enabled.length ? enabled.join(", ") : "_none_"}`,
    `- **Skipped (${skipped.length})**: ${skipped.length ? skipped.join(", ") : "_none_"}`,
    "",
  );
  return lines.join("\n");
}

function writeGithubOutput(filePath, scope) {
  const entries = [
    ["mode", scope.mode],
    ["is_full", String(scope.is_full)],
    ["changed_count", String(scope.changed_count)],
    ["lint_rust_scope", scope.lint_rust_scope],
    ["lint_rust_packages", scope.lint_rust_packages],
    ["unit_crates_packages", scope.unit_crates_packages],
    ...Object.entries(scope.flags).map(([k, v]) => [k, String(v)]),
  ];
  appendFileSync(filePath, `${entries.map(([k, v]) => `${k}=${v}`).join("\n")}\n`);
}

function parseArgs(argv) {
  const opts = {
    mode: "auto",
    area: "all",
    files: null,
    filesFile: null,
    base: "",
    githubOutput: "",
    summary: "",
    json: false,
    isPr: process.env.GITHUB_EVENT_NAME === "pull_request",
  };
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--mode") opts.mode = argv[++i];
    else if (arg === "--area") opts.area = argv[++i];
    else if (arg === "--files") opts.files = argv[++i].split(",").filter(Boolean);
    else if (arg === "--files-file") opts.filesFile = argv[++i];
    else if (arg === "--base") opts.base = argv[++i];
    else if (arg === "--github-output") opts.githubOutput = argv[++i];
    else if (arg === "--summary") opts.summary = argv[++i];
    else if (arg === "--pr") opts.isPr = true;
    else if (arg === "--json") opts.json = true;
    else throw new Error(`unknown argument: ${arg}`);
  }
  return opts;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const opts = parseArgs(process.argv.slice(2));
  const graph = loadWorkspaceGraph(DEFAULT_ROOT);
  let changedFiles = opts.files;
  if (opts.filesFile) {
    const raw = readFileSync(opts.filesFile, "utf8").trim();
    changedFiles = raw ? raw.split(/\r?\n/) : [];
  } else if (changedFiles === null && opts.mode !== "full" && opts.area === "all") {
    changedFiles = detectChangedFiles({ repoRoot: DEFAULT_ROOT, baseRef: opts.base });
  }
  const scope = computeScope({ mode: opts.mode, area: opts.area, changedFiles, isPr: opts.isPr, graph });
  if (opts.githubOutput && existsSync(path.dirname(opts.githubOutput))) writeGithubOutput(opts.githubOutput, scope);
  if (opts.summary) appendFileSync(opts.summary, formatScopeSummary(scope));
  if (opts.json || !opts.githubOutput) process.stdout.write(`${JSON.stringify(scope, null, 2)}\n`);
}
