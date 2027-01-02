# Every flick run here uses the std of this repository, not the release a
# compiler fetches by its tag.
export FLICK_STD_PATH := justfile_directory() + "/packages/std"

# Share compiled Wasmtime components across tests that isolate XDG_CACHE_HOME,
# so each fresh cache directory does not recompile component.wasm from scratch.
export FLICK_WASMTIME_CACHE_DIR := justfile_directory() + "/target/tmp/wasmtime-cache"

# The compiler the e2e suites run, built in the `e2e` profile
flick := justfile_directory() + "/target/e2e/flick"

# The official backend components
import 'just/backends.just'

# The proofs about flick-scalar
import 'just/aeneas.just'

# Show available recipes
[private]
default:
    @just --list

# Static checks CI runs
lint: lint-workspace feature-check lint-wasm32 lint-style

# Format, full-workspace Clippy and unused dependency check
lint-workspace:
    cargo fmt --all --check
    cargo clippy --workspace --all-targets -- -D warnings
    cargo machete

# Format, targeted-crate Clippy and unused dependency check (used by changed-scope CI)
lint-targeted +crates:
    #!/usr/bin/env bash
    set -euo pipefail
    cargo fmt --all --check
    args=()
    for crate in {{crates}}; do
        if [ "$crate" != "-p" ]; then args+=(-p "$crate"); fi
    done
    cargo clippy "${args[@]}" --all-targets -- -D warnings
    cargo machete

# WebAssembly target Clippy checks (split by compiler vs VM for parallel CI)
lint-wasm32: lint-wasm32-compiler lint-wasm32-vm

lint-wasm32-compiler:
    cargo clippy -p flick-wasm --target wasm32-unknown-unknown -- -D warnings
    cargo clippy -p flick-wasm --no-default-features --features machines --target wasm32-unknown-unknown -- -D warnings
    cargo clippy -p flick-wasmtime-host --target wasm32-unknown-unknown -- -D warnings

lint-wasm32-vm:
    cargo clippy -p flick-vm-alloc --target wasm32-unknown-unknown -- -D warnings
    cargo clippy -p flick-vm-heap --target wasm32-unknown-unknown -- -D warnings
    cargo clippy -p flick-vm-core --target wasm32-unknown-unknown -- -D warnings
    cargo clippy -p flick-vm-stdlib --target wasm32-unknown-unknown -- -D warnings
    cargo clippy -p flick-vm-kernel --target wasm32-unknown-unknown -- -D warnings
    cargo clippy -p flick-vm-reference --target wasm32-unknown-unknown -- -D warnings
    cargo clippy -p flick-vm-engine --target wasm32-unknown-unknown -- -D warnings
    cargo clippy -p flick-vm-engine --features "wasm-region-emit,record-shapes" --target wasm32-unknown-unknown -- -D warnings
    cargo clippy -p flick-vm --no-default-features --target wasm32-unknown-unknown -- -D warnings
    cargo clippy -p flick-vm --target wasm32-unknown-unknown -- -D warnings
    cargo clippy -p flick-vm-wasm --target wasm32-unknown-unknown -- -D warnings
    cargo clippy -p flick-vm-wasm --target wasm32-unknown-unknown --features vm-plugins -- -D warnings

# Repository style checks
lint-style:
    node --test tools/style/*.test.mjs
    node tools/style/no-iife.mjs

# Format everything
fmt:
    cargo fmt --all

# Rewrite the ```flick blocks of the site's pages with the safe fixes of
# `flick check --fix`, as a syntax change rewrites the `.fl` files with it
docs-fix:
    cargo build -p flick
    find docs/src/content/docs \( -name '*.md' -o -name '*.mdx' \) -print0 | xargs -0 target/debug/flick check --fix

# Run the test suites; the reference model has its own recipe, `model`
test: unit feature-test

# The tests of the workspace crates but the model, or of `packages`
unit *packages="--workspace --exclude flick-model":
    cargo test {{packages}}

# CI runs flick-core separately. Without arguments, include it as before.
unit-crates *args:
    rm -f target/tmp/effect-coverage.md
    just unit --workspace --exclude flick-model --exclude flick {{args}}

# Run unit tests only for selected crates (changed-scope CI). When `flick-ir`
# is selected, also exercise the tests of its `json` and `cbor` features.
unit-crates-targeted +crates:
    #!/usr/bin/env bash
    set -euo pipefail
    rm -f target/tmp/effect-coverage.md
    args=()
    has_ir=0
    for crate in {{crates}}; do
        if [ "$crate" = "-p" ]; then continue; fi
        args+=(-p "$crate")
        if [ "$crate" = "flick-ir" ]; then has_ir=1; fi
    done
    cargo test "${args[@]}"
    if [ "$has_ir" = 1 ]; then
        cargo test -p flick-ir --features json,cbor
    fi

# Fast PR/main `flick-core` tests: excludes `scaling` (cron perf) and `fuzz`
# (nightly fuzz). Each test binary runs in one process, so its tests share
# the built-ins `OnceLock` and check std once; nextest's process per test
# checks it again for every test. Part 1 runs the unit tests, part 2 the
# doctests and the other test binaries.
unit-core-fast part="":
    #!/usr/bin/env bash
    set -euo pipefail
    [[ "{{part}}" =~ ^(1/2|2/2)?$ ]] || { echo "unit-core-fast: part is 1/2 or 2/2" >&2; exit 2; }
    features=embedded-std,flick-backend-js/component
    if [ "{{part}}" != 2/2 ]; then
        cargo test -p flick-core --features "$features" --lib
    fi
    if [ "{{part}}" != 1/2 ]; then
        cargo test -p flick-core --features "$features" --doc
        # the test targets cargo finds: tests/*.rs and tests/*/main.rs
        tests=()
        for target in flick-core/tests/*.rs flick-core/tests/*/main.rs; do
            name=${target#flick-core/tests/}
            name=${name%/main.rs}
            name=${name%.rs}
            case "$name" in scaling | fuzz) ;; *) tests+=(--test "$name") ;; esac
        done
        cargo test -p flick-core --features "$features" --no-fail-fast "${tests[@]}"
    fi

vm_test_build := "--cargo-profile e2e -p flick-vm --features flick-core/default"

# Compile the same targets as the local run once for all CI partitions.
unit-vm-archive archive:
    cargo nextest archive {{vm_test_build}} --archive-file "{{archive}}" --zstd-level 1

# Fast PR/main `flick-vm` tests in the `e2e` profile under nextest: excludes
# `fuzz_vm` (nightly fuzz), `queue_perf` and `engine_opt_benches` (cron perf).
# Use slice across binaries. Counting from one in each small binary put
# 152 tests on the first of three runners and only 103 on the last.
unit-vm-fast part="" archive="":
    #!/usr/bin/env bash
    set -euo pipefail
    if [ -n "{{archive}}" ]; then
        # Restore the original target path for tests using env!("CARGO_BIN_EXE_flick-vm").
        source=(--archive-file "{{archive}}" --extract-to "$PWD")
    else
        source=({{vm_test_build}})
    fi
    cargo nextest run --profile ci "${source[@]}" \
        {{ if part != "" { "--partition slice:" + part } else { "" } }} \
        -E 'not (binary_id(flick-vm::fuzz_vm) | binary_id(flick-vm::queue_perf) | binary_id(flick-vm::engine_opt_benches))'

# `flick`'s tests in the `e2e` profile (optimized, with debug assertions and
# overflow checks): all, or the part `k/n` under nextest (`--bin flick` runs
# once in part 1 so its unit tests share the built-ins `OnceLock`)
unit-flick part="": e2e-vm
    #!/usr/bin/env bash
    set -euo pipefail
    # e2e-vm (locally) or the downloaded artifact (CI) prepared the sibling binary.
    export FLICK_TEST_PREBUILT_VM=1
    if [ -z "{{part}}" ]; then
        cargo test --profile e2e -p flick
    else
        if [[ "{{part}}" == 1/* ]]; then
            cargo test --profile e2e -p flick --bin flick
        fi
        cargo nextest run --cargo-profile e2e --profile ci -p flick -E 'not binary_id(flick::bin/flick)' --partition "slice:{{part}}"
    fi

# The reference model of λFlick: its unit tests, the cases of
# tests/run/model.txt checked and run against their `.stdout`, the other
# cases against the reasons of tests/run/model_gaps*.txt, and the
# model properties on generated programs (`PROPTEST_CASES` sets how many)
model: model-vm model-reference

# `part` is empty for everything, or `1/2` and `2/2` for every other test target
model-vm part="":
    #!/usr/bin/env bash
    set -euo pipefail
    [[ "{{part}}" =~ ^(1/2|2/2)?$ ]] || { echo "model-vm: part is 1/2 or 2/2" >&2; exit 2; }
    if [ -z "{{part}}" ]; then exec cargo test -p flick-vm -- --include-ignored; fi
    if [ "{{part}}" = 1/2 ]; then
        cargo test -p flick-vm --lib --bins -- --include-ignored
        cargo test -p flick-vm --doc -- --include-ignored
    fi
    # the test targets cargo finds: tests/*.rs and tests/*/main.rs
    tests=()
    index=0
    for target in vm/flick-vm/tests/*.rs vm/flick-vm/tests/*/main.rs; do
        name=${target#vm/flick-vm/tests/}
        name=${name%/main.rs}
        name=${name%.rs}
        if [ $((index % 2 + 1))/2 = "{{part}}" ]; then tests+=(--test "$name"); fi
        index=$((index + 1))
    done
    cargo test -p flick-vm "${tests[@]}" -- --include-ignored

# The full model corpus can take an hour unoptimized. The e2e profile
# keeps debug assertions and overflow checks enabled.
model-reference:
    cargo test --profile e2e -p flick-model -- --include-ignored

# Regenerate the schemes of the language package and of std (formal/Formal/Elab/{Prelude,Std}Schemes.lean) and their elision (formal/Formal/Live/Elide{,Std}Schemes.lean) from the checker
formal-schemes:
    FLICK_FORMAL_SCHEMES=1 cargo test -p flick-model --lib translate::lean

# Regenerate the Lean replays from the compiler's kernel: core's Option proofs, the arithmetic certificates of contracts, the evidence of index induction, and the bytecode of a function with a contract
formal-proofs:
    FLICK_STD_PATH="$PWD/packages/std" FLICK_FORMAL_PROOFS=1 cargo test -p flick-core --lib ir::lower::proofs::replay
    FLICK_FORMAL_PROOFS=1 cargo test -p flick-core --lib logic::contract::tests::replay
    FLICK_STD_PATH="$PWD/packages/std" FLICK_FORMAL_PROOFS=1 cargo test -p flick-core --lib ir::lower::contracts::replay_tests
    FLICK_FORMAL_PROOFS=1 cargo test -p flick-core --lib induction::tests::the_evidence_is_kept
    FLICK_FORMAL_PROOFS=1 cargo test -p flick-core --lib comparison::replay
    FLICK_FORMAL_PROOFS=1 cargo test -p flick-core --lib machine_induction::tests::replay
    FLICK_FORMAL_PROOFS=1 cargo test -p flick-model --test bytecode_certs the_gate_is_kept

# Regenerate formal/FormalCert/GenSig.lean and the golden certificates from the model
formal-certs:
    FLICK_FORMAL_CERTS=1 cargo test -p flick-model --test certs the_certificates_are_fresh

# Certify a run of generated programs, memory-IR traces of Reference and the Engine's base translation, and check them with Lean
model-certs: lean
    cargo test -p flick-model --test certs -- --ignored
    cd formal && ls ../target/certs/Batch/*.lean | xargs -n 1 -P 4 lake env lean
    cargo test -p flick-model --test memory_certs -- --ignored
    cd formal && ls ../target/certs/Memory/*.lean | xargs -n 1 -P 4 lake env lean
    cd formal && for bad in ../target/certs/MemoryBad/*.lean; do if lake env lean "$bad" >/dev/null 2>&1; then echo "FAIL: corrupted trace $bad was accepted by Lean!" >&2; exit 1; fi; done
    cargo test -p flick-model --test bytecode_certs -- --include-ignored
    cd formal && ls ../target/certs/Bytecode/*.lean | xargs -n 1 -P 4 lake env lean
    cd formal && for bad in ../target/certs/BytecodeBad/*.lean; do if lake env lean "$bad" >/dev/null 2>&1; then echo "FAIL: corrupted bytecode $bad was accepted by Lean!" >&2; exit 1; fi; done

# Build the Lean 4 mechanization of λFlick in formal/ as CI does; --wfail fails on a `sorry`
lean:
    cd formal && lake build --wfail

# Check each capability independently, without workspace feature unification
feature-check: feature-check-core feature-check-vm

feature-check-core:
    cargo clippy -p flick-core --all-targets --no-default-features -- -D warnings
    for feature in native-js native-project ide contracts; do cargo clippy -p flick-core --all-targets --no-default-features --features "$feature" -- -D warnings || exit $?; done
    cargo clippy -p flick-backend --all-targets --no-default-features -- -D warnings
    cargo clippy -p flick-wasmtime-host --all-targets --no-default-features -- -D warnings
    for feature in component-model cache; do cargo clippy -p flick-wasmtime-host --all-targets --no-default-features --features "$feature" -- -D warnings || exit $?; done
    cargo clippy -p flick-wasmtime-host --all-targets --all-features -- -D warnings
    cargo clippy -p flick-wasmtime-host --target wasm32-unknown-unknown -- -D warnings
    cargo clippy -p flick-ffi --all-targets --no-default-features -- -D warnings
    cargo clippy -p flick --no-default-features -- -D warnings

feature-check-vm:
    cargo clippy -p flick-vm-alloc --all-targets -- -D warnings
    cargo clippy -p flick-vm-heap --all-targets --no-default-features -- -D warnings
    cargo clippy -p flick-vm-heap --all-targets -- -D warnings
    cargo clippy -p flick-vm-heap --all-targets --features wasmtime -- -D warnings
    cargo clippy -p flick-vm-core --all-targets --no-default-features -- -D warnings
    for feature in record-shapes vm-plugins pinned-heap native-heap wasmtime-heap; do cargo clippy -p flick-vm-core --all-targets --no-default-features --features "$feature" -- -D warnings || exit $?; done
    cargo clippy -p flick-vm-stdlib --all-targets --no-default-features -- -D warnings
    for feature in native-host record-shapes ffi; do cargo clippy -p flick-vm-stdlib --all-targets --no-default-features --features "$feature" -- -D warnings || exit $?; done
    cargo clippy -p flick-vm-kernel --all-targets --no-default-features -- -D warnings
    for feature in native-host record-shapes ffi vm-plugins; do cargo clippy -p flick-vm-kernel --all-targets --no-default-features --features "$feature" -- -D warnings || exit $?; done
    cargo clippy -p flick-vm-reference --all-targets --no-default-features -- -D warnings
    for feature in native-host record-shapes ffi vm-plugins; do cargo clippy -p flick-vm-reference --all-targets --no-default-features --features "$feature" -- -D warnings || exit $?; done
    cargo clippy -p flick-vm-engine --all-targets --no-default-features -- -D warnings
    for feature in native-host record-shapes wasm-region-emit native-regions vm-plugins; do cargo clippy -p flick-vm-engine --all-targets --no-default-features --features "$feature" -- -D warnings || exit $?; done
    cargo clippy -p flick-vm-host --all-targets --no-default-features -- -D warnings
    for feature in native-host http sqlite ffi graphics window; do cargo clippy -p flick-vm-host --all-targets --no-default-features --features "$feature" -- -D warnings || exit $?; done
    cargo clippy -p flick-vm --all-targets --no-default-features -- -D warnings
    cargo clippy -p flick-vm --all-targets --no-default-features --features "native-host,record-shapes" -- -D warnings
    for feature in native-host record-shapes http sqlite ffi graphics window wasm-region-emit native-regions vm-plugins; do cargo clippy -p flick-vm --all-targets --no-default-features --features "$feature" -- -D warnings || exit $?; done

# Exercise minimal and independently enabled compiler capabilities
feature-test: feature-test-core feature-test-vm

feature-test-core: feature-test-core-compiler feature-test-core-hosts

feature-test-core-compiler:
    cargo test -p flick-core --no-default-features --features embedded-std --lib --test features
    for feature in native-js native-project ide contracts; do cargo test -p flick-core --no-default-features --test features --features "embedded-std,$feature" || exit $?; done

feature-test-core-hosts:
    cargo test -p flick-backend --no-default-features --lib --tests
    cargo test -p flick-wasmtime-host --no-default-features
    cargo test -p flick-wasmtime-host --all-features
    cargo test -p flick-ffi --no-default-features

feature-test-vm:
    cargo test -p flick-vm --no-default-features --features "native-host,record-shapes" --lib --test native_loops --test native_regions --test wasm_deps

# The Go runtime of the go target: vet and its unit tests.
go-test:
    cd runtime-go && go vet ./... && go test ./...

# Run the Go runtime's tests of arenas and pools under the race detector, which needs a C compiler
go-race:
    cd runtime-go && CGO_ENABLED=1 go test -race ./flickrt -run 'Arena|BufferPool'

# Regenerate the Go runtime's tables and test data from Node and Effect
# (tools/go-*); `just go-oracles check` also fails when one differs from git
go-oracles mode="":
    #!/usr/bin/env bash
    set -euo pipefail
    # the tables name their Node: only the pinned one keeps them
    grep -qxF "nodejs $(node --version | cut -c2-)" .tool-versions \
        || { echo "tools/go-* need the Node of .tool-versions" >&2; exit 1; }
    for s in go-arbitrary/gen go-cli/complete go-cli/parity go-collate/gen go-dates/gen go-encoding/gen \
        go-glob/gen go-intl/gen go-mime/gen go-path/gen go-rpc/envelopes go-unicode/gen go-unicode/graphemes; do
        node "tools/$s.mjs"
    done
    if [ "{{mode}}" = check ] && [ -n "$(git status --porcelain -- runtime-go/flickrt)" ]; then
        git status --short -- runtime-go/flickrt
        echo "tools/go-* generate other files than runtime-go/flickrt has: commit what they wrote" >&2
        exit 1
    fi

# The e2e set: the JS packages, the e2e suites, the cases of tests/run, the
# Go runtime and the language tests; CI runs the parts as jobs side by side
e2e: e2e-js e2e-tests e2e-cases go-test language

# Go target without Node (CI go jobs)
e2e-go: e2e-go-cases e2e-go-platform

# FLICK_E2E_SHARD selects a partition of the sorted fixture paths.
e2e-go-cases:
    FLICK_E2E_GO_ONLY=1 cargo test --profile e2e -p flick --test e2e -- --ignored --exact run_cases

# The same cases using the compiler and test binary from a nextest archive.
e2e-go-archived-cases archive:
    FLICK_E2E_GO_ONLY=1 cargo nextest run --archive-file "{{archive}}" --extract-to . --run-ignored only -E 'binary_id(flick::e2e) & test(=run_cases)'

# Go checks that apply once to the whole platform.
e2e-go-platform:
    FLICK_E2E_GO_ONLY=1 cargo test --profile e2e -p flick --test go_main --test unicode_path -- --ignored exit_codes_follow_the_outcome_and_signals run_and_test_use_the_go_executable a_project_builds_runs_and_tests_under_a_non_ascii_path
    cargo test --profile e2e -p flick --test go_byte_loans --test go_direct_ffi --test go_ffi_command -- --ignored

# The compiler in the `e2e` profile, built as a dependency of its own tests:
# their dev-dependencies turn on features of the compiler's crates, so a plain
# `cargo build -p flick` is another build, which the suites would then redo
e2e-cli:
    cargo build -p flick --profile e2e --test e2e

e2e-compiler: e2e-cli e2e-vm

e2e-vm:
    cargo build -p flick-vm --profile e2e --bin flick-vm

# What the e2e suites run against: the compiler in the `e2e` profile, the JS
# packages, the runtime and the `.d.ts` importer
e2e-prepare: e2e-compiler e2e-js-prepare

# The JS packages and docs need the CLI but do not package a standalone VM.
e2e-js-prepare: e2e-cli
    pnpm install --frozen-lockfile
    pnpm -C runtime build
    pnpm -C packages/effect-ts build
    FLICK_BIN={{flick}} pnpm -C tools/dts-importer build

# The JS packages, with the playground's compiler: typecheck, lint, tests, the
# site's translations, and the built site, its links and in a browser
# (`CHROMIUM=$(which chromium)`, or `pnpm -C docs exec playwright install chromium` once)
e2e-js: e2e-js-packages e2e-docs

# Test every workspace package outside docs, whose tests need the browser WASM builds.
e2e-js-packages: e2e-js-prepare
    node --test vm/host/tests/wire.test.mjs
    # Avoid competing test files during the runtime's wall-clock scheduler checks.
    FLICK_BIN={{flick}} pnpm -C runtime test --test-concurrency=1
    FLICK_BIN={{flick}} pnpm -r --filter '!./docs' --filter '!./runtime' --workspace-concurrency=1 test

# Check the full JS workspace, then test the docs package and built site.
e2e-docs: e2e-docs-build
    pnpm -C docs e2e

# CI passes the checked site to the browser job.
e2e-docs-build: docs-wasm e2e-docs-site

# Check the JS workspace and build the docs site assuming playground WASM is already populated.
e2e-docs-site: e2e-js-prepare
    node docs/scripts/parity.mjs
    FLICK_BIN={{flick}} pnpm -r typecheck
    FLICK_BIN={{flick}} pnpm -r lint
    FLICK_BIN={{flick}} pnpm -r --filter ./docs --workspace-concurrency=1 test
    FLICK_BIN={{flick}} pnpm -C docs build
    node --test editors/vscode/scripts/statechart.test.mjs editors/vscode/scripts/open-result.test.mjs
    FLICK_BIN={{flick}} node --test editors/vscode/scripts/result-integration.test.mjs
    FLICK_BIN={{flick}} node editors/vscode/scripts/bundle.mjs --page
    node docs/scripts/links.mjs
    node docs/scripts/chunks.mjs

# The e2e suites of the compiler but the cases of tests/run, on the Effect
# runtime and on Flick's own, under nextest. Optional `part` (`k/n`) shards across runners.
# Every ignored test of `flick` and `flick-core` runs here: the selection is
# "all their test targets, minus the exceptions", so a new suite is covered
# without touching this recipe. Each exception belongs to the recipe named
# beside it, and `flick/tests/ignored_tests.rs` holds this recipe to that.
e2e-tests part="": e2e-prepare backend-fixtures
    cargo nextest run --cargo-profile e2e --profile ci --run-ignored only -p flick -p flick-core \
      {{ if part != "" { "--partition slice:" + part } else { "" } }} \
      -E 'not (test(=run_cases) | test(~rt_cases) | binary_id(flick::sql_postgres) | binary_id(flick::conduit) | binary_id(flick::plugins) | test(~tlc_) | test(~dump) | test(~write_fixes_of_built_in_signatures) | test(~measure_large_adts) | test(~measure_typed_dsl_plugins) | test(~runtime_archive_builds_with_host_clang_and_llvm_ar))'

# The documented commands of the type-level examples, run in the checkout
# as the index page (docs handbook/type-level-examples) gives them: `check`,
# `prove` where there is a `proofs` directory, `test` where there is a
# `test` directory, and `run` against `expected.stdout`. A matrix of the
# results goes to the job summary in CI.
type-level-examples: e2e-prepare
    #!/usr/bin/env bash
    set -uo pipefail
    export FLICK_STD_PATH="$PWD/packages/std" FLICK_BACKENDS_PATH="$PWD/backends"
    failed=0
    matrix="| Project | check | prove | test | run |"$'\n'"| - | - | - | - | - |"
    for project in type-level-basics type-literals type-recursion type-library row-policies \
      type-level-sonar type-level-records advent-of-typescript-2023; do
      dir="examples/$project"
      row="| \`$project\` |"
      for command in check prove test run; do
        if [ "$command" = prove ] && [ ! -d "$dir/proofs" ]; then row="$row — |"; continue; fi
        if [ "$command" = test ] && [ ! -d "$dir/test" ]; then row="$row — |"; continue; fi
        log=$(mktemp)
        case "$command" in
          test) {{flick}} test --project "$dir" --seed 7 > "$log" 2>&1 ;;
          run) {{flick}} run --project "$dir" 2> "$log" | diff - "$dir/expected.stdout" >> "$log" ;;
          *) {{flick}} "$command" --project "$dir" > "$log" 2>&1 ;;
        esac
        if [ $? -eq 0 ]; then
          row="$row pass |"
        else
          row="$row **fail** |"; failed=1
          echo "::group::$project $command"; cat "$log"; echo "::endgroup::"
        fi
        rm -f "$log"
      done
      matrix="$matrix"$'\n'"$row"
    done
    echo "$matrix"
    if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
      printf '## Type-level examples\n\n%s\n' "$matrix" >> "$GITHUB_STEP_SUMMARY"
    fi
    exit $failed

# The cases of tests/run, and the same cases on Flick's own runtime: all of
# them, or the shard `k/n` of them
e2e-cases shard="": e2e-prepare
    FLICK_E2E_SHARD={{shard}} cargo nextest run --cargo-profile e2e --profile ci --run-ignored only -p flick --test e2e -E 'test(=run_cases) | test(=rt::rt_cases)'

# The language tests of tests/language on Node and as a Go executable, with
# one seed: both must pass and write the same report; on Flick's own runtime
# too, but for the tests tests/language/rt-gaps.txt lists
language seed="42": e2e-compiler
    pnpm -C runtime build
    pnpm -C packages/effect-ts build
    cd tests/language && {{flick}} test --target js --seed {{seed}} --reporter json > ../../target/language-js.txt || { cat ../../target/language-js.txt; exit 1; }
    cd tests/language && {{flick}} test --target go --seed {{seed}} --reporter json > ../../target/language-go.txt || { cat ../../target/language-go.txt; exit 1; }
    diff -u target/language-js.txt target/language-go.txt
    cat target/language-go.txt
    node tools/language-rt/index.mjs {{flick}} {{seed}} target/language-js.txt

# A relative path: on Windows the shell would drop the backslashes of {{flick}}.
# The language tests as a Go executable alone, without Node, after `e2e-go` built the compiler
language-go seed="42":
    cd tests/language && ../../target/e2e/flick test --target go --seed {{seed}}

# The language tests of tests/language on the in-process VM compared against JS:
# every language test that passes on js must pass on vm with zero gaps or skips
language-vm seed="42": e2e-cli
    pnpm -C runtime build
    pnpm -C packages/effect-ts build
    cd tests/language && {{flick}} test --target js --seed {{seed}} --reporter json > ../../target/language-js.txt || { cat ../../target/language-js.txt; exit 1; }
    cd tests/language && {{flick}} test --target vm --seed {{seed}} --reporter json > ../../target/language-vm.txt || { cat ../../target/language-vm.txt; exit 1; }
    diff -u target/language-js.txt target/language-vm.txt
    cat target/language-vm.txt

# Stage isolated native VM distributions and exercise shared images on both tiers
vm-runtime-matrix:
    pnpm -C runtime build
    pnpm -C packages/effect-ts build
    cargo test --locked -p flick-vm --test wasm_deps
    node vm/tools/runtime-matrix.mjs

# Build, stage, and verify separate server/client/dev VM release archives locally (no publishing)
vm-release-verify profile="dev" extra="":
    cargo build --locked -p flick {{ if profile == "release" { "--release --features wasm-plugins" } else { "" } }}
    node tools/release/vm-archives.mjs stage --profile {{profile}} --host-target-dir --with-cli --out target/vm-release-archives
    node tools/release/vm-archives-verify.mjs --archives target/vm-release-archives --report target/vm-release-archives/verify-report.json {{extra}}

# The tests/run/model.txt corpus executed in process via `flick run --target vm`
# in debug and release profiles with empty PATH (no node or go spawned), then
# as prepared images via `flick-vm run`
vm-cases: e2e-compiler
    node vm/tools/cases/index.mjs {{flick}} target/e2e/flick-vm

# Build and run the Rust and C VM embedding examples (#993, #1335) and C99 ABI tests
# Both hosts load .fvm images directly, without the standalone VM.
vm-embed: e2e-cli
    mkdir -p target/embed-examples/rust target/embed-examples/c
    {{flick}} build --project examples/embed-rust --target vm --out-dir target/embed-examples/rust
    cargo run -p flick-vm --example embed_rust -- target/embed-examples/rust/Game.Rules.fvm
    {{flick}} build --project examples/embed-c --target vm --out-dir target/embed-examples/c
    cargo build -p flick-vm-c --lib
    cc -std=c99 -Wall -Wextra -Werror -I vm/c/include examples/embed-c/main.c "${CARGO_TARGET_DIR:-target}/debug/libflick_vm_c.a" -lpthread -ldl -lm -o target/embed-examples/c/embed-c-host
    ./target/embed-examples/c/embed-c-host target/embed-examples/c/Game.Score.fvm
    cargo test -p flick-vm-c
    cargo test --locked -p flick-vm-c --features dist-mobile --test ui
    FLICK_BIN="{{flick}}" vm/mobile/build.sh test examples/vm-mobile Starloom

# Run the device scenarios on a board made of software, offline and without board tools
embedded-test:
    cargo test --locked -p flick-embedded-test

# Build any Flick mobile library with the common iOS and Android hosts.
vm-mobile platform="both" project="examples/vm-mobile" name="Starloom":
    cargo build --locked -p flick --bin flick
    vm/mobile/build.sh {{quote(platform)}} {{quote(project)}} {{quote(name)}}

# Verify `flick-vm-wasm` in Node: `tests/language` corpus parity against Reference,
# cooperative stepping / abandon() (AC 3), JS host callbacks, and .fvm round-trip
vm-wasm: e2e-compiler wasm
    node vm/tools/wasm/index.mjs

# The fixture VM plugin in the wasm32 VM through jco, on Reference and the Engine
vm-wasm-plugins wasm-bindgen="wasm-bindgen": e2e-compiler
    pnpm install --frozen-lockfile
    node --test vm/tools/wasm/plugin_bridge.test.mjs
    cargo build -p flick-vm-wasm --target wasm32-unknown-unknown --features vm-plugins
    node vm/tools/wasm/plugins_check.mjs {{flick}} "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/debug/flick_vm_wasm.wasm" {{wasm-bindgen}}

# Bundle the tracked programs (release) with rolldown and hold them to their gzip budgets
bundle-size: e2e-compiler
    node tools/bundle-size/index.mjs "{{flick}}"

# Count the tokens of the Conduit example's source against the RealWorld Go backend and React client:
# o200k_base, and Claude's tokenizer when ANTHROPIC_API_KEY or OPENROUTER_API_KEY is set
tokens:
    node tools/tokens/index.mjs

# Compare what an agent spends on the same edits with more and more help from Flick, without a model
agent-bench:
    cargo build --release -p flick
    FLICK_STD_PATH="$PWD/packages/std" node tools/agent-bench/index.mjs target/release/flick

# Time the language server on a file: opens, hovers and a hover after an edit
lsp-bench file="examples/mtl/src/Mtl/StateT.fl" +positions="22:5":
    cargo build --release -p flick
    node tools/lsp-bench/index.mjs target/release/flick {{file}} {{positions}}

# Measure proof editing over stdio and soak repeated proof-project edits
lsp-proof-bench samples="30" cycles="100":
    cargo build --release -p flick
    node tools/lsp-bench/proofs.mjs --samples {{samples}} --cycles {{cycles}} target/release/flick

# The performance baseline: corpus check time, hover latency, load-server throughput and Go binary size,
# written to target/perf.json and held to tools/perf/budgets.json
perf:
    cargo build --release -p flick
    # the runtime is measured as release.yml ships it, from a build of its own:
    # built beside `flick` it would also get the features `flick` turns on
    cargo build-vm-release
    node tools/perf/index.mjs target/release/flick

# Run one performance suite (`compiler`, `vm`, `load`, `flick-bench`) for parallel cron perf jobs
perf-suite suite *args:
    cargo build --release -p flick
    cargo build-vm-release
    node tools/perf/index.mjs target/release/flick --suite {{suite}} {{args}}

# Compiler and VM scaling / optimization counter regression suites (run on cron perf, not PRs)
perf-scaling:
    cargo test --profile e2e -p flick-core --test scaling
    cargo test --profile e2e -p flick-vm --test queue_perf --test engine_opt_benches

# A sampling CPU profile of the standalone VM running a `.fvm` image, with symbols and frame
# pointers (`perf` on Linux): `just profile-vm app.fvm engine off -- args` (tier, then native code
# `on` or `off`). Writes target/profile-vm.data.
profile-vm image tier="engine" native="off" *args:
    RUSTFLAGS="-C force-frame-pointers=yes" cargo build --profile profiling -p flick-vm --bin flick-vm
    perf record -e cpu-clock:u -g -o target/profile-vm.data target/profiling/flick-vm run --vm-tier {{tier}} --native {{native}} {{image}} {{args}}
    perf report -i target/profile-vm.data --stdio --no-children --sort symbol -g none | grep -v "^#" | head -40

# The first function call of a fresh REPL, on a warm and on an empty cache; fails past 500 ms warm
repl-bench:
    cargo build --release -p flick
    node tools/perf/repl.mjs target/release/flick

# Save-to-value latency of project watches in `flick repl --watch` through a real terminal, CSV in target/watch-latency (vm/bench/watch-latency.md)
repl-watch-bench samples="20":
    cargo build --release -p flick
    python3 -B vm/bench/watch-latency.py target/release/flick --samples {{samples}}

# Measure the offscreen 10,000-sprite VM batch benchmark (64 vs 10,000 sprites)
bench-sprites *args:
    cargo build --release -p flick --bin flick
    cargo build --release -p flick-vm --bin flick-vm
    node vm/bench/sprites.mjs --flick target/release/flick --vm target/release/flick-vm --profile release {{args}}

# Budgets go down: those of justfile (`wasm`), tools/perf, tools/bench and tools/bundle-size against a base ref; a looser one needs a `reason` beside it
ratchet base="origin/main":
    node tools/perf/ratchet.mjs {{base}}

# Hold the language server to a long open/edit/close session and print its resident memory (Linux)
lsp-soak file="examples/mtl/src/Mtl/StateT.fl" cycles="400":
    cargo build --release -p flick
    node tools/lsp-bench/soak.mjs target/release/flick {{file}} {{cycles}}

# Build the SSR load server of tools/load/ssr (release) and bundle its client
load-ssr-build:
    cargo build -p flick
    cd tools/load/ssr && ../../../target/debug/flick build
    node tools/load/bundle.mjs tools/load/ssr/dist/flick-client.js tools/load/ssr/dist/client.js

# Closed-loop HTTP load on the MVU server: path is render, stream, collect, suspended or html
load-ssr path="render" soak="60" port="3918": load-ssr-build
    NODE_ENV=production PORT={{port}} CLIENT_JS=tools/load/ssr/dist/client.js node tools/load/ssr/dist/flick-server.js & pid=$!; sleep 2; \
      node tools/load/index.mjs --url "http://127.0.0.1:{{port}}/{{path}}/{id}" \
        --expect 'request {id}{{ if path == "suspended" { "|\"item of {id}\"|>item of {id}<" } else { "" } }}' \
        --soak {{soak}} --pid $pid; \
      status=$?; kill $pid; exit $status

# Hydrate streamed pages of the SSR server in Chromium, optionally while `load-ssr suspended` runs on the same port
load-ssr-browser pages="500" tabs="8" port="3919": load-ssr-build
    NODE_ENV=production PORT={{port}} CLIENT_JS=tools/load/ssr/dist/client.js node tools/load/ssr/dist/flick-server.js & pid=$!; sleep 2; \
      node tools/load/browser.mjs --url "http://127.0.0.1:{{port}}/suspended/{id}" --pages {{pages}} --tabs {{tabs}}; \
      status=$?; kill $pid; exit $status

# Build the HTTP + JSON load server of tools/load/json for the JS and the go target
load-json-build:
    cargo build -p flick
    cd tools/load/json && ../../../target/debug/flick build --out-dir dist/js && ../../../target/debug/flick build --target go --out-dir dist/go && ../../../target/debug/flick build --target vm --out-dir dist/vm

# Closed-loop HTTP load on the JSON server built for `target` (js, go or vm: the image on a release `flick`), once it answers, then its startup time and size;
# the server and the client run on separate CPUs (`taskset` lists), so the client does not take the server's
load-json target="go" soak="30" port="3920" workers="8" server_cpus="0-7" client_cpus="8-31": load-json-build
    if [ "{{target}}" = vm ]; then cargo build --release -p flick; fi
    if [ "{{target}}" = go ]; then server="taskset -c {{server_cpus}} tools/load/json/dist/go/flick-server"; elif [ "{{target}}" = vm ]; then server="taskset -c {{server_cpus}} target/release/flick run --target vm tools/load/json/dist/vm/server.fvm"; else server="taskset -c {{server_cpus}} node tools/load/json/dist/js/flick-server.js"; fi; \
      PORT={{port}} $server & pid=$!; \
      node --input-type=module -e 'const end = Date.now() + 30000; while (Date.now() < end) { try { if ((await fetch("http://127.0.0.1:{{port}}/item/x")).ok) process.exit(0); } catch {} await new Promise((r) => setTimeout(r, 50)); } process.exit(1);' || { kill $pid; exit 1; }; \
      taskset -c {{client_cpus}} node tools/load/index.mjs --url "http://127.0.0.1:{{port}}/item/{id}" --expect '"item {id}"' --soak {{soak}} --workers {{workers}} --pid $pid; \
      status=$?; kill $pid; wait $pid 2>/dev/null; \
      node tools/load/startup.mjs --url "http://127.0.0.1:{{port}}/item/x" -- $server; \
      if [ "{{target}}" = go ]; then du -b tools/load/json/dist/go/flick-server; elif [ "{{target}}" = vm ]; then du -b tools/load/json/dist/vm/server.fvm; else du -sb tools/load/json/dist/js; fi; \
      exit $status

# Time the programs of tools/bench, built in release, on Node and as Go executables: the least CPU time of alternated runs
bench runs="5": e2e-compiler
    pnpm -C runtime build
    pnpm -C packages/effect-ts build
    node tools/bench/index.mjs {{flick}} {{runs}}

# Microbenchmarks of single operations of the JS rt kernel (`runtime/dist`), written to target/bench-kernel.json
bench-kernel:
    pnpm -C runtime build
    node tools/bench/kernel.mjs

# Quantified constraint benchmark suite (#1982): compile-time, solver, IR/codegen proxies, and VM/JS/Go/Wasm runtime (opt-in; pass `--smoke` for quick check)
bench-quantified *args:
    cargo build --release -p flick
    cargo build --release -p flick-vm --bin flick-vm
    pnpm -C runtime build
    pnpm -C packages/effect-ts build
    node tools/perf/quantified/run.mjs target/release/flick {{args}}

# `base`, the last compiler before sections, is built in release in target/perf/sections/baseline
# once. Writes tools/perf/sections/results/sections.json; `--rounds 3 --lsp-rounds 1 --out FILE` looks quickly.
# Sections' cost and the change since `base`: check, fmt, LSP and run cases in section and explicit form
perf-sections base="f718e14b41a39bf79b721a3d293eacc460278ebe" *args:
    #!/usr/bin/env bash
    set -euo pipefail
    cargo build --release -p flick
    dir=target/perf/sections/baseline
    if [ "$(cat "$dir/REVISION" 2>/dev/null)" != "{{base}}" ]; then
        rm -rf "$dir" && mkdir -p "$dir"
        git archive "{{base}}" | tar -x -C "$dir"
        echo "{{base}}" > "$dir/REVISION"
    fi
    (cd "$dir" && cargo build --release -p flick)
    node tools/perf/sections/run.mjs target/release/flick --base "$dir" --base-revision "{{base}}" {{args}}

# Run the runtime cases `runs` times each on both targets with random interleavings
# (FLICK_STRESS) and check every trace against λRT; prefixes pick other portable cases. Not in CI
stress runs="20" +prefixes="runtime/":
    cargo build -p flick
    cargo build -p flick-model --example rt_trace
    pnpm -C runtime build
    node tools/stress/index.mjs target/debug/flick target/debug/examples/rt_trace {{runs}} {{prefixes}}

# The runtime contract, once on each target and on the model: the cases of
# docs/formal/runtime.md §6.2
conformance: e2e-prepare
    FLICK_E2E_ONLY=tests/run/runtime/,effect/shared_layer_merged cargo test --profile e2e -p flick --test e2e -- --ignored run_cases
    FLICK_MODEL_ONLY=runtime/ cargo test --profile e2e -p flick-model --test run -- --include-ignored model_prints

# The cases of tests/run/rt.txt on Flick's own runtime, in both profiles
conformance-rt: e2e-prepare
    cargo test --profile e2e -p flick --test e2e -- --ignored rt_cases

# Run SQL queries against PostgreSQL in Docker
e2e-postgres: e2e-prepare
    cargo test --profile e2e -p flick --test sql_postgres -- --ignored

# What TLC finds of the exported specs, beside what Flick finds: needs Java and
# the `tla2tools.jar` of TLC 1.8.0 in `FLICK_TLC`. The nightly run has both.
e2e-tlc:
    cargo test -p flick --test cli tlc_ -- --ignored
    cargo test -p flick-core --test compiler tlc_ -- --ignored

# The Conduit example's Go server against the official RealWorld API suite:
# needs Docker, Go and hurl (`nix shell nixpkgs#hurl -c just conduit-api`)
conduit-api:
    cargo test -p flick --test conduit -- --ignored

# Build and run Conduit, the client and the server, with PostgreSQL through
# Docker Compose; it answers at http://127.0.0.1:8000
conduit-run:
    CARGO_TARGET_DIR=target/own cargo build -p flick
    cd examples/conduit && ../../target/own/debug/flick build --package server
    cd examples/conduit/client && FLICK_BIN=../../../target/own/debug/flick pnpm build
    cd examples/conduit/server && docker compose up --build

# The Conduit client against the official RealWorld Playwright suite, served
# by the Go server over a fresh PostgreSQL: needs Docker, Go and Chromium
# (`CHROMIUM=$(which chromium) just conduit-e2e`, or `pnpm --dir
# examples/conduit/client exec playwright install chromium`)
conduit-e2e:
    CARGO_TARGET_DIR=target/own cargo build -p flick
    cd examples/conduit && PATH="$PWD/../../target/own/debug:$PATH" ../../target/own/debug/flick run e2e

# External HTTP consumer and fresh fullstack starter. Requires Chromium
# from examples/conduit/client and the pinned JS runtime dependencies.
fullstack-starter: e2e-js-prepare
    FLICK_BIN={{flick}} node --test --test-concurrency=1 flick/tests/cli/cli_fullstack/*.test.mjs

# Check released and candidate HTTP contracts in both deployment directions
# (`old_client -> new_server` and `new_client -> old_server`) against pinned
# fixtures, real JS/Go Flick decoders, and `examples/conduit/server` (`oasdiff 1.38.0`)
http-compat:
    cargo build -p flick --profile e2e --bin flick
    pnpm -C runtime build
    pnpm -C packages/effect-ts build
    FLICK_BIN={{flick}} node --test tools/http-compat/*.test.mjs

# Build isolated Conduit browser clients and Go servers and run the 4-pair
# compatibility matrix plus compatible control over real Chromium, Go HTTP,
# and PostgreSQL (`CHROMIUM=$(which chromium) just conduit-compat-matrix`)
conduit-compat-matrix:
    cargo build -p flick --profile e2e --bin flick
    pnpm -C runtime build
    pnpm -C packages/effect-ts build
    node --test examples/conduit/compat/verify-manifest.test.mjs
    FLICK_BIN={{flick}} node examples/conduit/compat/run-matrix.mjs

# Run the full independent-release compatibility suite in one invocation:
# #1630 bidirectional HTTP contract checks, #1631 4-pair browser/Go matrix,
# and #1632 live migration, rollback floor, and redacted evidence bundle
# (`CHROMIUM=$(which chromium) just conduit-compat`)
conduit-compat: http-compat
    node --test examples/conduit/compat/*.test.mjs
    FLICK_BIN={{flick}} node examples/conduit/compat/run-matrix.mjs
    FLICK_BIN={{flick}} node examples/conduit/compat/run-migration.mjs --skip-build

# Mutation-fuzz the parser and VM verifiers (the nightly CI job runs 1 000 000 inputs)
fuzz iterations="1000000":
    FLICK_FUZZ_ITERATIONS={{iterations}} cargo test --release -p flick-core --test fuzz
    FLICK_FUZZ_ITERATIONS={{iterations}} cargo test --release -p flick-vm --test fuzz_vm

# The test plugin built as a WebAssembly component, and the plugin tests of
# the compiler with wasmtime, which release builds include, with the unit
# tests that only a build with wasmtime has; the tests run in the `e2e`
# profile, as an unoptimized wasmtime compiles a component slowly
wasm-plugins: wasm-plugin-tests wasm-default-backend

wasm-plugin-tests: wasm-backend-tests wasm-plugin-host-tests wasm-plugin-sdk-examples

# The host and pairs plugin half of wasm-plugin-tests, run in parallel with wasm-plugin-sdk-examples
wasm-plugin-host-tests: backend-fixtures backend-test-runtimes
    cargo build -p flick-test-pairs -p flick-test-meta --features guest --target wasm32-wasip2 --release
    cargo clippy -p flick-test-pairs -p flick-test-meta --features guest --target wasm32-wasip2 -- -D warnings
    cargo clippy -p flick --features wasm-plugins --all-targets -- -D warnings
    # Build the CLI with the same dev-dependency features as the tests.
    cargo build -p flick --profile e2e --features wasm-plugins --test plugins
    FLICK_BIN="{{flick}}" cargo test -p flick --profile e2e --features wasm-plugins --bin flick --test plugins -- --include-ignored --skip plugins::wasm::benchmark::measure_typed_dsl_plugins --skip builtins::runtime_archive::tests::runtime_archive_builds_with_host_clang_and_llvm_ar
    cargo test -p flick --profile e2e --features wasm-plugins --test cli fetched_source_plugin_rebuilds
    {{flick}} --offline --project tests/plugins/pairs/flick build
    FLICK_PAIRS_COMPONENT="$PWD/tests/plugins/pairs/flick/dist/component.wasm" cargo test -p flick --profile e2e --features wasm-plugins --test plugins -- --include-ignored

# The VM fixture components, plugin SDK and typed-dsl examples half of wasm-plugin-tests
wasm-plugin-sdk-examples: backend-fixtures backend-test-runtimes
    just check-component vm-fixture
    just check-component vm-bytes
    cargo build -p flick-example-typed-dsl --features guest --target wasm32-wasip2 --release
    cargo clippy -p flick-example-typed-dsl --features guest --target wasm32-wasip2 -- -D warnings
    cargo build -p flick --profile e2e --features wasm-plugins
    {{flick}} --offline --project packages/plugin-sdk test --target vm
    {{flick}} --offline --project packages/plugin-sdk/examples/hello build
    {{flick}} --offline --project examples/typed-dsl/plugin/flick build --profile release
    FLICK_BIN="{{flick}}" node examples/typed-dsl/check.mjs
    node --test tools/plugin-bench/summary.test.mjs

# Measure the release Rust and Flick components against the same validation workload.
plugin-bench:
    node tools/plugin-bench/run.mjs

# Build the compiler and VM wasm32 modules the playground and web REPL load,
# print raw and gzipped sizes for both, and hold both to raw and gzipped byte
# budgets. The compiler budget includes `ReplSession` and editor queries
# (hover, completion, fixes and `.d.ts`). Size optimization uses LLVM Oz,
# whole-program LTO and stripped debuginfo; Binaryen deduplicates across Rust
# crates and optimizes instruction size while preserving imports/exports and
# wasm-bindgen metadata. The built compiler then saves the interfaces of its
# built-in modules beside it, for the workers to start from.
wasm:
    node --test tools/wasm-dedup/index.test.mjs
    CARGO_PROFILE_RELEASE_OPT_LEVEL=z CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_STRIP=none cargo build -p flick-wasm --target wasm32-unknown-unknown --release
    CARGO_PROFILE_RELEASE_OPT_LEVEL=z CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_STRIP=none cargo build -p flick-vm-wasm --target wasm32-unknown-unknown --release
    if [ ! -x target/tools/bin/wasm-bindgen ]; then cargo install wasm-bindgen-cli --version 0.2.130 --locked --root target/tools; fi
    target/tools/bin/wasm-bindgen --keep-debug --no-demangle --target web --out-dir docs/src/playground/wasm "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/release/flick_wasm.wasm"
    target/tools/bin/wasm-bindgen --keep-debug --no-demangle --target web --out-dir docs/src/playground/wasm "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/release/flick_vm_wasm.wasm"
    node tools/wasm-dedup/index.mjs docs/src/playground/wasm/flick_wasm_bg.wasm
    node tools/wasm-dedup/index.mjs docs/src/playground/wasm/flick_vm_wasm_bg.wasm --vm
    node docs/scripts/save-builtin-interfaces.mjs
    just wasm-machines
    @wasm="docs/src/playground/wasm/flick_wasm_bg.wasm"; \
    vm_wasm="docs/src/playground/wasm/flick_vm_wasm_bg.wasm"; \
    echo "flick_wasm_bg.wasm: $(wc -c < "$wasm") bytes, $(gzip -6c "$wasm" | wc -c) gzipped"; \
    echo "flick_vm_wasm_bg.wasm: $(wc -c < "$vm_wasm") bytes, $(gzip -6c "$vm_wasm" | wc -c) gzipped"
    @saved="docs/src/playground/wasm/builtin-interfaces.json"; saved_gz=$(gzip -6c "$saved" | wc -c); \
    echo "builtin-interfaces.json: $(wc -c < "$saved") bytes, $saved_gz gzipped"; \
    test "$saved_gz" -le 300000 # reason: the checked interfaces of the built-in modules, which a worker reads instead of checking them (#2552): 274,025 bytes gzipped, 5,034,256 bytes raw
    @wasm="docs/src/playground/wasm/flick_wasm_bg.wasm"; test $(wc -c < $wasm) -le 10000000 # reason: the browser compiler and web REPL share a 10 MB raw module budget. Binaryen 133 produced 7,417,396 bytes before #1338 and 7,417,371 bytes with Tier 1 record slots. Earlier measurements cover field accessors (#788): accessor parsing, typing, diagnostics and IDE queries in the playground (4.766 MB with them); ordered guarded matches over known shapes in the release optimizer the playground runs (4.806 MB with them, 4.798 MB before); optional field steps (#789): path typing and lowering, the nested-Option codec rule, completion, hover and rewrites (+16 KB: 4.824 MB with them, 4.808 MB before); reused modules sharing their IR with the editor's module cache (#966, +4 KB); the std module PriorityQueue (#736), whose source the playground embeds (about 4.2 KB: 4,831,578 bytes with it); the std modules OrderedMap and OrderedSet (#735), whose sources the playground embeds (about 9.7 KB: 4,841,667 bytes with them); the `@native` clauses of the built-in modules selected for each build (#1095) and the Flick bodies of the list and string hooks the Lua target runs (#831), whose sources the playground embeds (about 3.6 KB: 4,848,036 bytes with them); the Flick bodies of the String functions and the Unicode case tables of `String.CaseData` the Lua target runs (#831), whose sources the playground embeds (about 34 KB: 4,868,670 bytes with them, 4,834,554 before); the Flick representation and bodies of `EqHash`, `HashSet` and `HashMap` and their private trie (#831, about 19 KB: 4,887,622 bytes with them); provider-lifetime soundness through partially applied `Layer.run` aliases (#1178, +8.3 KB: 4,895,897 bytes with it, 4,887,622 before); extensible plugin-declared `@attributes` (#1179): namespaced and record-field attribute parsing, target validation, formatting, hover and `PluginMetadata.attributes` (+8.5 KB: 4,904,427 bytes with them, 4,895,897 before); the pure-Flick std modules Fln/Fln.Lex/Fln.Parse plus fixed-width Schema/Codec/FileSystem/ConfigProvider FLN support (#1176), whose sources the playground embeds (+55.5 KB: 4,959,963 bytes with it, 4,904,427 bytes before); refinement purity, GADT/record exhaustiveness, and arbitrary-precision BigInt reachability (#1205/#1215/#1204/#1206, +4.2 KB: 4,964,179 bytes); Eq-instance dispatch for == and != (#1186, +3.0 KB: 4,967,149 bytes); Schema-driven FLN codec and runtime entity serialization std modules Fln.Number/Fln.Path/Fln.Codec/Fln.Entity{,.Core,.Codec} embedded in the playground (#1177, +57.6 KB: 5,024,765 bytes); REPL let! S019 diagnostic, generalization, and capture-row display (#1004/#1005/#1010, +2.8 KB: 5,027,564 bytes); typed const-eval, totality/purity guards, and operand parenthesization for T040/T045/T047/T051 safe fixes (#1207/#1208/#1222/#1223, +5.4 KB: 5,032,922 bytes); contextual accessor labels, delimiter-aware pack lookahead, and effect/lexical-scope guards for IDE refactorings (#1211/#1212/#1213/#1214, +15.6 KB: 5,048,557 bytes); lazy interface-only builtin checking, per-module lowering, and reachability-driven WASM emit for playground check speedup (#1201/#1067, +4.1 KB: 5,052,641 bytes); browser ReplSession API (#1027) plus shared TypeDescriptor/ValueShape projection and `format_repl_value` flick-pretty WireValue formatter for VM/JS web REPL parity (#1028/#1029) (+2,297,074 bytes: 7,349,715 bytes raw / 2,698,475 bytes gzipped after wasm-opt -Oz, 5,052,641 bytes before); Lua `@native` List/Bytes Flick fallbacks (#831), live-session REPL IDE completion command/argument catalogs and doc summaries (#1007), and REPL project scope, phrase log, and lost-binding tracking (#1011/#1016) (+48,494 bytes: 7,398,209 bytes raw / 2,715,929 bytes gzipped after wasm-opt -Oz, 7,349,715 bytes before); portable Flick bodies of all remaining List.Core/Slice/Search/Transform functions for non-JS/Go/VM targets (#1195), whose stripped sources the playground embeds (+13 KB)
    @wasm="docs/src/playground/wasm/flick_wasm_bg.wasm"; test $(gzip -6c "$wasm" | wc -c) -le 3150000 # reason: gzipped browser compiler and web REPL ReplSession module budget (#1033): embedded stdlib, playground Session, ReplSession incremental compilation/IDE/image metadata (#1027/#1030/#1031), and WireValue pretty-printer measured 2,800,767 bytes gzipped (7,624,509 bytes raw) after wasm-opt -Oz; web REPL `:alloc`/`:time` `compile_measure`, `:ls` `list_scope`, `:search`, and `:ir [--opt]` `view_ir` (#1578) (+37,562 bytes gzipped: 2,870,724 bytes gzipped / 7,819,378 bytes raw after wasm-opt -Oz, 2,833,162 bytes gzipped / 7,714,450 bytes raw before); canonical functions in the browser compiler: typed `Session.format` (#1582), rewrite evidence on fixes (#1593), section expansion, alternatives and repairs (#1595, #1616, #1621, #1628), placeholder hover, references and inlay hints (#1596, #1617) and section completion (#1597), #1595–#1597 measured at +4,651 bytes gzipped, with the checker work merged alongside (+32,170 bytes gzipped: 2,902,894 bytes gzipped / 7,892,553 bytes raw after wasm-opt -Oz, 2,870,724 bytes gzipped / 7,819,378 bytes raw before); the type-level evaluator (#1358) on one representation with the record operations of #1667: `Row.*` as built-in functions of the evaluator and checked `type let` bodies in interfaces, written as types so that they add no serialization code (+16,485 bytes gzipped: 2,921,652 bytes gzipped / 8,108,481 bytes raw after wasm-opt -Oz, 2,905,167 bytes gzipped / 8,067,456 bytes raw before); one conversion judgment for type-level calls (#1359): applicable arrows and T102, equalities that wait for their unknowns and T101, the GADT and class arms, and the hidden type parameters of values whose types wait (+4,284 bytes gzipped: 2,925,936 bytes gzipped / 8,120,969 bytes raw after wasm-opt -Oz, 2,921,652 bytes gzipped / 8,108,481 bytes raw before); exact 128-bit type-level numbers with the Euclidean `/` and `%` and the `Nat` subtraction domain, `Symbol.Uncons` and `Symbol.Cons`, index tuples and the validated escapes of char literals (#1360) (+2,221 bytes gzipped: 2,931,241 bytes gzipped / 8,135,791 bytes raw after wasm-opt -Oz, 2,929,020 bytes gzipped / 8,128,597 bytes raw before); four merges each measured against an older main crossed the limit together, measured on main: shorter forms of `fun x -> x` under T097 (#1697, +1,236 bytes gzipped), VM plugin calls in global lowering (#1700, +78), phrase modules and class phrases in the REPL (#1698, +979), VM HTTP lowering (#1701, +2,048), and REPL errors inside a phrase's own modules (+390) (2,937,133 bytes gzipped / 8,152,962 bytes raw after wasm-opt -Oz, 2,932,402 bytes gzipped / 8,138,355 bytes raw before); source names of parameters, binders, captures and generated helpers that memory lowering keeps for the VM debugger (#996) (+7,582 bytes gzipped: 2,945,374 bytes gzipped / 8,178,241 bytes raw after wasm-opt -Oz, 2,937,792 bytes gzipped / 8,159,145 bytes raw before) ; the type-level epic: the structural recursion check of `type let rec` with T103/T104 and their explanations (#1362, +2,537 bytes gzipped against its own base: 2,934,939 bytes gzipped / 8,144,538 bytes raw after wasm-opt -Oz, 2,932,402 / 8,138,355 before), merged beside the crossing above; hidden type parameters of declared types whose fields wait on a type-level call (#1368, +1,186 bytes raw, within gzip noise); raised to 2,965,000 for the rest of the epic, approved by the owner: the equation checks of interfaces and T105 (#1369) and the type-level library of core, whose sources the playground embeds (#1366); the conversion evidence of `same_type` over computed types, checked by a reducer of the proof kernel's own (#1373, +11,592 bytes gzipped: 2,971,855 bytes gzipped / 8,243,886 bytes raw, 2,960,263 / 8,215,974 on main after #1715), raised to 2,990,000 for it and its record operations, approved by the owner; with the record operations in the kernel 2,977,990 bytes gzipped / 8,256,603 bytes raw (+6,135 gzipped); raised to 3,060,000 for the remaining core-language workstreams (#1272–#1274, #565, #1286), approved by the owner: record storage qualifiers (`Local`, `Owned`, confined), checked field writes, and `Record.HasMutableField`/`HasAtomicField` (#1272–#1274, +2,012 bytes gzipped: 2,991,879 bytes gzipped / 8,314,985 bytes raw after wasm-opt -Oz, 2,989,867 / 8,309,454 before); ownership syntax (`linear`/`affine`), sealed `Dup`/`Discard`, `Once`, and `.iface` v47 (#565 PR 5a, +10,512 bytes gzipped: 3,002,391 bytes gzipped / 8,339,838 bytes raw after wasm-opt -Oz, 2,991,879 / 8,314,985 before); path-sensitive ownership checker, `Once` capture/partial-application inference, storage read/write checks, effect continuation checks, and `FLICK-T106`..`T110` (#565 PR 5b, +12,343 bytes gzipped: 3,014,734 bytes gzipped / 8,372,453 bytes raw after wasm-opt -Oz, 3,002,391 / 8,339,838 before); tasks/lazy ownership, typestate & `defer`/`errdefer` cleanup handoff, bounded synchronous callback borrows (`StorageOp::Borrow`), owned channels & `Fiber.spawn_once`, FFI ownership contracts, and optimizer guards (#565 PR 5c, +5,456 bytes gzipped: 3,020,190 bytes gzipped / 8,389,210 bytes raw after wasm-opt -Oz, 3,014,734 / 8,372,453 before); ownership model, Lean proofs, stdlib signature migrations, and EN/RU docs (#565 PR 5d, -48 bytes gzipped: 3,020,142 bytes gzipped / 8,391,410 bytes raw after wasm-opt -Oz, 3,020,190 / 8,389,210 before); fresh shallow updates of mutable and atomic records via per-slot `AtomicAccess::Load(SeqCst)` + `StorageOp::Alloc` (#1286, +4,138 bytes gzipped: 3,024,280 bytes gzipped / 8,401,452 bytes raw after wasm-opt -Oz, 3,020,142 / 8,391,410 before); raised to 3,080,000 for cyclic refined and unboxed types and package-qualified modules, approved by the owner: `FLICK-R007` for a refined or unboxed type over itself and a refined type's members above its declaration (+2,046 bytes gzipped: 3,061,490 bytes gzipped / 9,545,667 bytes raw after wasm-opt -Oz, 3,059,444 / 9,543,479 before); modules of one path in two packages (+5,561 bytes gzipped: 3,067,051 bytes gzipped / 9,563,617 bytes raw after wasm-opt -Oz, 3,061,490 / 9,545,667 before); raised to 3,100,000 for proven collection bounds in loops (#2472, #2759–#2765) on top of inferred function recursion (#2768, 3,073,493 bytes gzipped / 9,549,832 bytes raw on main), approved by the owner: fallthrough facts, mutable SSA versioning, relational Int arithmetic / midpoint solver, Houdini loop-invariant inference, and updated T142 explanation (+11,240 bytes gzipped: 3,084,733 bytes gzipped / 9,575,296 bytes raw after wasm-opt -Oz); raised to 3,150,000 for the query graph that keeps the checks of modules (#1410), which replaces the module cache in the browser too: 18 kinds of queries and the digests of interfaces they compare (+29,096 bytes gzipped: 3,114,283 bytes gzipped / 9,587,535 bytes raw after wasm-opt -Oz, 3,085,187 / 9,496,565 before)
    @vm_wasm="docs/src/playground/wasm/flick_vm_wasm_bg.wasm"; test $(wc -c < "$vm_wasm") -le 8300000 # reason: raw wasm32 VM runtime module budget (#1033): flick-vm-wasm Tier 0/1 VM, ReplVmSession cooperative stepping, `:bc` Tier-1 bytecode inspector, CBOR `.fvm` image codec, and embedded stdlib/Unicode tables measured 6,769,570 bytes raw (2,061,034 bytes gzipped) after wasm-opt -Oz; `HostServiceIntrinsic` HTTP variants (#994), `VmSession` `RegionInvalidator` hot-swap tracking (#983), kind/type-let core interface types (#1547), and cooperative safe-point idle yielding (#995) (+33,130 bytes raw: 6,802,700 bytes raw / 2,071,936 bytes gzipped after wasm-opt -Oz, 6,769,570 bytes raw / 2,061,034 bytes gzipped before); web REPL `:alloc` ephemeral tier-0 heap measurement `ReplVmSession::measure_alloc` (#1578) (+16,268 bytes raw: 6,819,728 bytes raw / 2,079,368 bytes gzipped after wasm-opt -Oz, 6,803,460 bytes raw / 2,072,502 bytes gzipped before); kinds with parameters, the index kinds, kind checking of `type let` bodies, strict positivity and type-level match coverage (#1357), which the REPL's checker runs (+19,605 bytes raw: 6,845,289 bytes raw / 2,031,258 bytes gzipped after wasm-opt -Oz, 6,825,684 bytes raw / 2,027,252 bytes gzipped before); the type-level evaluator (#1358): closures, partial application, arguments computed on demand, ordered matches that wait for unknowns, and the reduction budget, with closures kept out of interfaces (+44,669 bytes raw: 6,890,773 bytes raw / 2,042,701 bytes gzipped after wasm-opt -Oz, 6,846,104 bytes raw / 2,031,533 bytes gzipped before); the same evaluator on one representation with #1667 (+24,146 bytes raw: 6,878,260 bytes raw / 2,042,328 bytes gzipped after wasm-opt -Oz, 6,854,114 bytes raw / 2,034,954 bytes gzipped before); the VM debugger core (#996): breakpoints, stepping and frame snapshots on tiers 0 and 1, the stop check of both step loops, and the codec of the debug-name table in memory-IR phrases (+79,069 bytes raw: 6,966,366 bytes raw / 2,071,811 bytes gzipped after wasm-opt -Oz, 6,887,297 bytes raw / 2,045,120 bytes gzipped before); the type-level library of core, whose sources the VM REPL embeds too (#1366: 6,973,734 bytes raw with its logic, lists, grids and sets, 6,975,342 with its parsers of text, measured with binaryen 133 after wasm-opt -Oz), raised with the epic budget the owner approved; the browser REPL's debugger (#1021): breakpoints, stops, stack and frame reports of a paused phrase, and phrases run in its frame (+66,488 bytes raw: 7,041,830 bytes raw / 2,100,110 bytes gzipped after wasm-opt -Oz, 6,975,342 bytes raw / 2,073,665 bytes gzipped before); tier 1's six bytecode preparation optimizations, guard-fallback dispatch, bytecode verifier and `:bc` disassembler (#981) (+185,954 bytes raw: 7,227,784 bytes raw / 2,170,264 bytes gzipped after wasm-opt -Oz, 7,041,830 bytes raw / 2,100,110 bytes gzipped before), raised to 7,260,000 raw with owner approval to preserve native/browser Tier 1 parity; browser WebAssembly Tier-2 loop/region instantiation (`wasm-region-emit` + pure-Rust `wasm-encoder`, cooperative Tier-1/2 register machine stepping, shared `ArenaHost` runtime, `record-shapes`, `RegionPrimBridge`, and `swap_definitions_ir` invalidation, #1032) (+709,524 bytes raw: 7,937,308 bytes raw / 2,406,472 bytes gzipped after wasm-opt -Oz, 7,227,784 bytes raw / 2,170,264 bytes gzipped before), raised to 7,970,000 raw with owner approval; plain-data `@c` structs in the memory IR and the Reference (#2296, 7,963,398 bytes raw / 2,288,410 bytes gzipped after wasm-opt -Oz); `MatchBranch`, `UnpackOwned` and `SwitchTag` in the fast batch loop with precompiled switch tables (#2304, +20,967 bytes raw: 7,984,365 bytes raw / 2,295,702 bytes gzipped after wasm-opt -Oz, 7,963,398 bytes raw / 2,288,410 bytes gzipped before), raised to 8,050,000 raw with owner approval, the rest being headroom for plain-data `@c` structs stored in C layout on the Engine heap and lent to C in place (#2178 PR 2 and PR 3); plain-data `@c` structs stored in C layout on the Engine heap (#2178 PR 2): encode, decode and construct in `vm/core/src/flat/c_struct.rs` plus the C struct arms of projection, matching, record reads and updates, equality and export (+13,953 bytes raw over #2296: 7,977,351 bytes raw / 2,292,995 bytes gzipped after wasm-opt -Oz, 7,963,398 bytes raw / 2,288,410 bytes gzipped before; 8,000,889 bytes raw / 2,300,756 bytes gzipped after wasm-opt -Oz merged with #2304 and #2326); 2-tag sum `ReturnMulti` (#2117: 8,012,790 bytes raw / 2,305,103 bytes gzipped) and `Option` combinator chain fusion `opt_adt_fuse` (#2115: +39,879 bytes raw to 8,052,669 bytes raw / 2,320,439 bytes gzipped after wasm-opt -Oz), raised to 8,300,000 raw with owner approval (gzipped budget unchanged at 2,435,000) with headroom for the remaining VM fusion passes (#2119, #2116, #2114, #2120); Send/Share/DeepImmutable derivation (#1280 PR1): +14,114 bytes raw: 8,085,261 bytes raw / 2,327,348 bytes gzipped after wasm-opt -Oz, 8,071,147 bytes raw / 2,325,591 bytes gzipped before; 8,119,389 bytes raw / 2,339,288 bytes gzipped after wasm-opt -Oz merged with #2334
    @vm_wasm="docs/src/playground/wasm/flick_vm_wasm_bg.wasm"; vm_gz=$(gzip -6c "$vm_wasm" | wc -c); test "$vm_gz" -le 2435000 # reason: initial wasm32 VM runtime budget (#997): flick-vm-wasm with Tier 0/1 VM, stdlib/CLI primitives, sandbox verifier, cooperative stepping, and CBOR image codec (1,731,798 bytes gzipped, 5,595,984 bytes raw after wasm-opt -Oz); live web REPL VM host ReplVmSession (#1028): CBOR memory-IR phrase decoding, cooperative expression/let! stepping with explicit Show override, :handle/:provide installation, and TypeDescriptor/WireValue JSON encoding (+153,587 bytes gzipped: 2,001,332 bytes gzipped / 6,638,078 bytes raw after wasm-opt -Oz, 1,847,745 bytes gzipped / 5,867,178 bytes raw before); web REPL `:bc` Tier-1 bytecode disassembly and structured inspector (`disassemble_bytecode` + `Prepared::inspect`) (+17,721 bytes gzipped: 2,019,053 bytes gzipped / 6,691,349 bytes raw after wasm-opt -Oz, 2,001,332 bytes gzipped / 6,638,078 bytes raw before); portable Flick bodies of List/* (#1195) and remaining String functions plus compact Unicode 17.0 String.NormalizeData tables (bondiano/flick-lua#23) embedded in core (+35,593 bytes gzipped: 2,054,646 bytes gzipped / 6,751,734 bytes raw after wasm-opt -Oz, 2,019,053 bytes gzipped / 6,691,349 bytes raw before); `HostServiceIntrinsic` HTTP variants (#994) plus `VmSession` `RegionInvalidator` hot-swap/rollback/unload tracking and Tier-2 pure region counters (#983) (+6,446 bytes gzipped: 2,067,480 bytes gzipped / 6,787,243 bytes raw after wasm-opt -Oz, 2,061,034 bytes gzipped / 6,769,570 bytes raw before); web REPL `:alloc` ephemeral tier-0 heap measurement `ReplVmSession::measure_alloc` (#1578) (+6,866 bytes gzipped: 2,079,368 bytes gzipped / 6,819,728 bytes raw after wasm-opt -Oz, 2,072,502 bytes gzipped / 6,803,460 bytes raw before); the browser REPL's debugger (#1021): breakpoints, stops, stack and frame reports of a paused phrase, and phrases run in its frame (+26,445 bytes gzipped: 2,100,110 bytes gzipped / 7,041,830 bytes raw after wasm-opt -Oz, 2,073,665 bytes gzipped / 6,975,342 bytes raw before); tier 1's six bytecode preparation optimizations, guard-fallback dispatch, bytecode verifier and `:bc` disassembler (#981) (+70,154 bytes gzipped: 2,170,264 bytes gzipped / 7,227,784 bytes raw after wasm-opt -Oz, 2,100,110 bytes gzipped / 7,041,830 bytes raw before), raised to 2,200,000 gzipped with owner approval to preserve native/browser Tier 1 parity; browser WebAssembly Tier-2 loop/region instantiation (`wasm-region-emit` + pure-Rust `wasm-encoder`, cooperative Tier-1/2 register machine stepping, shared `ArenaHost` runtime, `record-shapes`, `RegionPrimBridge`, and `swap_definitions_ir` invalidation, #1032) (+236,208 bytes gzipped: 2,406,472 bytes gzipped / 7,937,308 bytes raw after wasm-opt -Oz, 2,170,264 bytes gzipped / 7,227,784 bytes raw before), raised to 2,435,000 gzipped with owner approval

# The reader of state machines for the statechart view of the playground: the
# compiler with the types of its IR and without its editor, backends and REPL.
# A page loads it when the view opens.
wasm-machines:
    CARGO_PROFILE_RELEASE_OPT_LEVEL=z CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_STRIP=none cargo build -p flick-wasm --no-default-features --features machines --target wasm32-unknown-unknown --release
    target/tools/bin/wasm-bindgen --keep-debug --no-demangle --target web --out-name flick_machines --out-dir docs/src/playground/wasm "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/release/flick_wasm.wasm"
    node tools/wasm-dedup/index.mjs docs/src/playground/wasm/flick_machines_bg.wasm
    @wasm="docs/src/playground/wasm/flick_machines_bg.wasm"; gz=$(gzip -6c "$wasm" | wc -c); \
    echo "flick_machines_bg.wasm: $(wc -c < "$wasm") bytes, $gz gzipped"; \
    test "$gz" -le 2600000 # reason: only the statechart view loads it; 2,346,896 bytes gzipped and 7,342,930 raw at first, 2,509,832 and 7,885,118 since it reads evidence and recorded runs and checks them against the machine, 2,551,701 and 8,023,042 since it reads handlers, services and errors

# Build the latest tagged release's browser compiler + JS backend component into
# `docs/public/compiler/release/` for the playground/tour compiler selector
docs-wasm-release:
    node docs/scripts/build-release-wasm.mjs

# Build the standalone `packages/<name>/plugin/component.wasm` zero-WASI plugin
# component from `plugins/<name>` (`flick:plugin@0.7.0`) and print its SHA-256,
# which the package's `flick.toml` pins.
package-plugin name:
    cargo build -p flick-plugin-{{name}} --features guest --target wasm32-unknown-unknown --release
    mkdir -p packages/{{name}}/plugin
    cargo run -p flick-component-build -- "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/release/flick_plugin_{{name}}.wasm" packages/{{name}}/plugin/component.wasm
    @sha256sum packages/{{name}}/plugin/component.wasm

ui-plugin: (package-plugin "ui")

# Build the playground's compiler and web REPL VM: wasm modules, JS bindings,
# the pinned official JS backend component assets loaded by backend.worker.ts,
# and the standalone `ui` package sources + Wasm plugin loaded by compiler.worker.ts
docs-wasm: wasm
    cp backends/js/package/component.wasm backends/js/package/backend.json docs/src/playground/wasm/
    node docs/scripts/bundle-packages.mjs
    just docs-wasm-release

# Serve the documentation site; its playground is a Flick program
docs-dev: docs-wasm
    cargo build -p flick
    pnpm -C docs dev

# Build the documentation site into docs/dist
docs: docs-wasm
    cargo build -p flick --profile e2e --bin flick
    FLICK_BIN="$PWD/target/e2e/flick" pnpm -C docs build

# CI's lint, test and features jobs; the e2e, model and Lean jobs have recipes of their own
check: lint test

# Check that the Zed extension (and its language server launcher) compiles
zed:
    cd editors/zed && CARGO_TARGET_DIR=../../target/zed cargo build --release --target wasm32-wasip2

# Byte-compile the Emacs REPL package with warnings as errors into target/emacs and run ERT tests
emacs:
    mkdir -p target/emacs
    emacs --batch -Q --eval '(setq byte-compile-error-on-warn t byte-compile-dest-file-function (lambda (f) (expand-file-name (concat (file-name-base f) ".elc") "target/emacs")))' -L target/emacs -L editors/emacs -f batch-byte-compile editors/emacs/flick-repl-protocol.el editors/emacs/flick-repl-lex.el editors/emacs/flick-repl-phrase.el editors/emacs/flick-repl-overlays.el editors/emacs/flick-repl-transport.el editors/emacs/flick-repl.el editors/emacs/flick-repl-test.el
    emacs --batch -Q -L target/emacs -L editors/emacs -l flick-repl-test -f ert-run-tests-batch-and-exit

# Regenerate the tree-sitter grammar Zed uses and run its corpus tests
tree-sitter:
    cd editors/tree-sitter-flick && tree-sitter generate && tree-sitter test

# Move to another Effect release: new surface snapshot, report, pins; the coverage linter stays red until review
effect-bump version:
    pnpm -C tools/dts-importer build
    node tools/dts-importer/index.mjs bump {{version}}

# Print the Effect coverage counters by status and module (`from-run` prints
# the report written by `unit-crates` without recompiling)
effect-coverage mode="":
    @if [ "{{mode}}" != "from-run" ]; then cargo test -q -p flick-effect-surface --test coverage the_manifest_classifies > /dev/null; elif [ ! -s target/tmp/effect-coverage.md ]; then echo "target/tmp/effect-coverage.md missing or empty" >&2; exit 1; fi
    @cat target/tmp/effect-coverage.md
