import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

const workflow = readFileSync(new URL("../workflows/ci-e2e.yml", import.meta.url), "utf8");
const ci = readFileSync(new URL("../workflows/ci.yml", import.meta.url), "utf8");
const unit = readFileSync(new URL("../workflows/ci-unit.yml", import.meta.url), "utf8");
const justfile = readFileSync(new URL("../../justfile", import.meta.url), "utf8");

test("the unit workflow receives the CLI and VM switches independently", () => {
  const caller = ci.split("\n  unit:\n")[1]?.split("\n  unit-crates:")[0];
  assert.ok(caller);
  assert.match(caller, /if: needs\.changes\.outputs\.run_unit_flick == 'true' \|\| needs\.changes\.outputs\.run_unit_vm == 'true'/);
  assert.match(caller, /uses: \.\/\.github\/workflows\/ci-unit\.yml/);
  assert.ok(caller.includes("run_unit_flick: ${{ needs.changes.outputs.run_unit_flick }}"));
  assert.ok(caller.includes("run_unit_vm: ${{ needs.changes.outputs.run_unit_vm }}"));
});

for (const [job, recipe, timeout] of [["unit-vm", "unit-vm-fast", 30], ["unit-flick", "--no-deps unit-flick", 35]]) {
  test(`the ${job} matrix covers every partition within the ${timeout}-minute limit`, () => {
    const steps = unit.split(`\n  ${job}:\n`)[1]?.split(/\n  [\w-]+:\n/)[0];
    assert.ok(steps);
    assert.ok(steps.includes(`timeout-minutes: ${timeout}\n`));
    const run = steps.split(`run: just ${recipe} `)[1];
    const count = Number(run?.match(/^\$\{\{ matrix\.shard \}\}\/(\d+)/)?.[1]);
    assert.ok(count >= 4, "keep headroom on a cold runner");
    const matrix = JSON.parse(steps.match(/shard: (\[.*\])/)[1]);
    assert.deepEqual(matrix, Array.from({ length: count }, (_, i) => i + 1));
    assert.equal(Number(steps.match(/name: unit-[\w-]+ .+\/(\d+)\)/)?.[1]), count);
  });
}

test("nextest spreads small test binaries across the entire matrix", () => {
  for (const recipe of ["unit-vm-fast", "unit-flick", "e2e-tests"]) {
    const body = justfile.split(`\n${recipe} part=""`)[1]?.split("\n\n")[0];
    assert.ok(body && /--partition "?slice:/.test(body), recipe);
  }
});

test("the CLI partitions reuse the same standalone VM as local tests", () => {
  const build = unit.split("\n  unit-flick-build:\n")[1]?.split("\n  unit-flick:")[0];
  const run = unit.split("\n  unit-flick:\n")[1]?.split(/\n  [\w-]+:\n/)[0];
  assert.ok(build && run);
  assert.match(build, /if: inputs\.run_unit_flick == 'true'/);
  assert.match(build, /run: just e2e-vm\n/);
  assert.match(build, /name: unit-flick-vm\n +path: target\/e2e\/flick-vm\n/);
  assert.match(run, /needs: unit-flick-build\n/);
  assert.match(run, /name: unit-flick-vm\n +path: target\/e2e\n/);
  assert.match(run, /run: chmod \+x target\/e2e\/flick-vm\n/);
  assert.match(justfile, /^unit-flick part="": e2e-vm$/m);
  const recipe = justfile.split('\nunit-flick part="": e2e-vm\n')[1].split("\n\n")[0];
  assert.match(recipe, /export FLICK_TEST_PREBUILT_VM=1\n +if /);
});

test("the compiler and host feature checks share the local recipe's coverage", () => {
  const job = ci.split("\n  features-core:\n")[1]?.split("\n  features-vm:")[0];
  assert.ok(job);
  assert.match(job, /timeout-minutes: 25\n/);
  assert.match(job, /part: \[compiler, hosts\]/);
  assert.ok(job.includes("just feature-test-core-${{ matrix.part }}"));
  assert.match(justfile, /^feature-test-core: feature-test-core-compiler feature-test-core-hosts$/m);
  const compiler = justfile.split("\nfeature-test-core-compiler:\n")[1]?.split("\n\n")[0];
  const hosts = justfile.split("\nfeature-test-core-hosts:\n")[1]?.split("\n\n")[0];
  assert.match(compiler, /--features embedded-std --lib --test features/);
  assert.match(compiler, /for feature in native-js native-project ide contracts;/);
  assert.match(hosts, /flick-backend --no-default-features --lib --tests/);
  assert.match(hosts, /flick-wasmtime-host --no-default-features/);
  assert.match(hosts, /flick-wasmtime-host --all-features/);
  assert.match(hosts, /flick-ffi --no-default-features/);
});

test("Nix builds the release and runs all sandbox checks on separate runners", () => {
  const nix = ci.split("\n  nix:\n")[1]?.split("\n  model-reference:")[0];
  assert.ok(nix);
  assert.match(nix, /timeout-minutes: 60\n/);
  assert.match(nix, /part: \[binaries, tests\]/);
  assert.match(nix, /nix build .*\.#flick\.ci\.\$\{\{ matrix\.part \}\}/);
  assert.match(nix, /nix flake check --all-systems --no-build/);
  assert.match(nix, /"\$out\/bin\/flick" --project examples\/first-slice check/);
  const pkg = readFileSync(new URL("../../nix/package.nix", import.meta.url), "utf8");
  assert.match(pkg, /doCheck = true;/);
  assert.match(pkg, /nativeCheckInputs = \[[^\]]+nodejs_24/);
});

test("the VM tests consume one archive built with the local recipe's features", () => {
  const build = unit.split("\n  unit-vm-build:\n")[1]?.split("\n  unit-vm:")[0];
  const run = unit.split("\n  unit-vm:\n")[1]?.split(/\n  [\w-]+:\n/)[0];
  assert.ok(build && run);
  assert.match(build, /if: inputs\.run_unit_vm == 'true'/);
  assert.match(build, /just unit-vm-archive "\$RUNNER_TEMP\/vm-tests\.tar\.zst"/);
  assert.match(build, /upload-artifact@v\d+\n +with:\n +name: vm-tests\n/);
  assert.match(run, /needs: unit-vm-build\n/);
  assert.match(run, /download-artifact@v\d+\n +with:\n +name: vm-tests\n/);
  assert.match(run, /just unit-vm-fast .* "\$RUNNER_TEMP\/vm-tests\.tar\.zst"/);
  assert.match(justfile, /cargo nextest archive \{\{vm_test_build\}\}/);
  assert.match(justfile, /source=\(\{\{vm_test_build\}\}\)/);
  assert.match(justfile, /--archive-file "\{\{archive\}\}" --extract-to "\$PWD"/);
});

test("JS package tests use the CLI without building the standalone VM", () => {
  const packages = justfile.split("\ne2e-js-packages: ")[1]?.split("\n\n")[0];
  assert.ok(packages);
  assert.match(packages, /^e2e-js-prepare\n/);
  assert.match(packages, /pnpm -C runtime test --test-concurrency=1\n/);
  assert.ok(packages.includes("pnpm -r --filter '!./docs' --filter '!./runtime' --workspace-concurrency=1 test"));
});

test("compiler E2E shards reuse the VM and guests and run all recipe prerequisites", () => {
  const fixtures = workflow.split("  e2e-fixtures:\n")[1]?.split("\n  e2e-tests:")[0];
  const shards = workflow.split("  e2e-tests:\n")[1]?.split("\n  e2e-cases:")[0];
  assert.ok(fixtures && shards);
  assert.match(fixtures, /run: just backend-fixtures\n/);
  assert.match(fixtures, /if: inputs.run_e2e_tests == 'true'\n +run: just e2e-vm\n/);
  assert.match(fixtures, /path: \|\n +target\/e2e\/flick-vm\n/);
  assert.match(shards, /needs: e2e-fixtures\n/);
  assert.match(shards, /run: just e2e-js-prepare\n/);
  assert.match(shards, /name: e2e-backend-fixtures\n +path: target\n +- run: chmod \+x target\/e2e\/flick-vm\n/);
  // --no-deps bypasses these recipes. Keep new dependencies in sync.
  assert.match(justfile, /^e2e-compiler: e2e-cli e2e-vm$/m);
  assert.match(justfile, /^e2e-js-prepare: e2e-cli$/m);
  assert.match(justfile, /^e2e-prepare: e2e-compiler e2e-js-prepare$/m);
  assert.match(justfile, /^e2e-tests part="": e2e-prepare backend-fixtures$/m);
  const count = shards.match(/run: just --no-deps e2e-tests \$\{\{ matrix.shard \}\}\/(\d+)/)?.[1];
  assert.ok(count);
  const matrix = JSON.parse(shards.match(/shard: (\[.*\])/)[1]);
  assert.deepEqual(matrix, Array.from({ length: Number(count) }, (_, i) => i + 1));
});

test("plugin host tests reuse the guests even when compiler E2E is skipped", () => {
  const fixtures = workflow.split("  e2e-fixtures:\n")[1]?.split("\n  e2e-tests:")[0];
  const plugins = workflow.split("  plugins-host:\n")[1]?.split("\n  plugins-sdk-examples:")[0];
  assert.ok(fixtures && plugins);
  assert.match(fixtures, /if: inputs.run_e2e_tests == 'true' \|\| inputs.run_plugins == 'true'/);
  assert.match(plugins, /needs: e2e-fixtures\n/);
  assert.match(plugins, /run: just backend-test-runtimes\n/);
  assert.match(plugins, /name: e2e-backend-fixtures\n +path: target\n/);
  assert.match(plugins, /run: just --no-deps wasm-plugin-host-tests\n/);
  assert.match(justfile, /^wasm-plugin-host-tests: backend-fixtures backend-test-runtimes$/m);
  assert.match(justfile, /^ +cargo build -p flick --profile e2e --features wasm-plugins --test plugins$/m);
});
