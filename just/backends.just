# The official backend components, built reproducibly and pinned.

# No WASI adapter: an official backend imports only the compiler input interface.
backend-component name:
    node --test tools/backend-package/*.test.mjs
    node tools/backend-package/build.mjs {{name}}
    mkdir -p target/backends
    cargo run -p flick-component-build -- target/backend-guest/{{name}}.core.wasm target/backends/{{name}}.wasm

js-component: (backend-component "js")

go-component: (backend-component "go")

wasm-component: (backend-component "wasm")

native-component: (backend-component "native")

# Update the component `name` distributed with every compiler binary;
# CI only checks that a rebuild reproduces it.
update-component name: (backend-component name)
    node tools/backend-package/index.mjs update {{name}}

check-component name: (backend-component name)
    node tools/backend-package/index.mjs check {{name}}

# Ignored backend tests also run in e2e-tests now that their host is enabled
# by default. Both runners need these images in a fresh checkout.
backend-fixtures: js-component go-component
    cargo build -p flick-test-backend --features guest --target wasm32-wasip2 --release
    cargo build -p flick-test-backend --example interfaces --target wasm32-wasip2 --release
    cargo build -p flick-test-wasm-peer --example peer --target wasm32-wasip2 --release

backend-test-runtimes:
    pnpm install --frozen-lockfile
    pnpm -C runtime build
    pnpm -C packages/effect-ts build

# Test third-party components and the CLI's shipped default backend.
wasm-backends: wasm-backend-tests wasm-default-backend

wasm-backend-tests: wasm-backend-host-tests wasm-backend-cli-tests

# The components themselves and the host that runs them.
wasm-backend-host-tests: backend-fixtures backend-test-runtimes
    cargo clippy -p flick-test-backend --features guest --target wasm32-wasip2 -- -D warnings
    cargo clippy -p flick-test-backend --example interfaces --target wasm32-wasip2 -- -D warnings
    just check-component js
    just check-component go
    just check-component wasm
    just check-component native
    cargo clippy -p flick-backend --features host --all-targets -- -D warnings
    cargo test -p flick-backend --profile e2e --features host --test component_host -- --include-ignored
    cargo clippy -p flick --features wasm-backends --all-targets -- -D warnings

# The CLI with components, then the conformance of the JS one.
wasm-backend-cli-tests: backend-fixtures backend-test-runtimes
    cargo test -p flick --profile e2e --features wasm-backends --bin flick --test backends -- --include-ignored --skip plugins::wasm::benchmark::measure_typed_dsl_plugins --skip builtins::runtime_archive::tests::runtime_archive_builds_with_host_clang_and_llvm_ar
    node --test tools/backend-conformance/report.test.mjs
    node tools/backend-conformance/index.mjs {{flick}} target/backends/js.wasm

# Test the release CLI with the component in the checked-in backend package.
wasm-default-backend: backend-test-runtimes
    cargo test -p flick --release --features wasm-plugins --test default_backend -- --include-ignored

# Independent byte-range oracle on core Wasm, WIT, Go, both JS adapters and VM tiers.
memory-contract mode="full": e2e-compiler
    pnpm -C runtime build
    pnpm -C packages/effect-ts build
    cargo build --profile e2e -p flick-wasm-profile --example memory_contract
    node --test tools/memory-contract/*.test.mjs
    node tools/memory-contract/index.mjs {{mode}}

# tests/kernel on both JS runtimes, as a Go executable, and on flick-vm's shared
# primitive library, in debug and release, then the tests/language modules
# tests/kernel/language.txt lists (`just language` runs them in debug).
# The primitive kernel's conformance suite on JS, Go, and flick-vm, in debug and release
kernel: e2e-compiler
    #!/usr/bin/env bash
    set -euo pipefail
    pnpm -C runtime build
    pnpm -C packages/effect-ts build
    for profile in debug release; do
        for target in "js --runtime rt" "js --runtime effect" go; do
            (cd tests/kernel && {{flick}} test --target $target --profile $profile)
        done
    done
    # File arguments select suites to run, but release generation optimizes
    # the whole project. Keep its input bounded to the listed kernel suites.
    project=$(mktemp -d "$PWD/target/kernel-language.XXXXXX")
    trap 'rm -rf "$project"' EXIT
    cp -R tests/language/{flick.toml,src} "$project/"
    mkdir -p "$project/test/Language"
    while IFS= read -r module || [[ -n "$module" ]]; do
        [[ -z "$module" || "$module" == '#'* ]] && continue
        cp "tests/language/test/Language/$module.fl" "$project/test/Language/"
    done < tests/kernel/language.txt
    for target in js go; do
        (cd "$project" && {{flick}} test --target "$target" --profile release)
    done
    cargo test -p flick-vm --test kernel_primitives
    cargo test -p flick-model --test model memory_kernel -- --nocapture

# Run the native codegen timing probes serially on x86-64 Linux with AVX2 in `nix develop .#llvm`.
bench-native-codegen:
    cargo test -p flick-backend-native --lib -- --ignored --nocapture --test-threads=1 measure_

# Opt-in Go vs LLVM vs VM benchmark lane (#2527); run inside `nix develop .#llvm` for native LLVM rows.
bench-llvm runs="5" *args:
    cargo build --release -p flick
    node --test tools/bench/llvm_lane.test.mjs
    node tools/bench/llvm_lane.mjs target/release/flick --runs {{runs}} {{args}}

# Compile the same nested gather with the JS components before and after index composition.
bench-gather base="a6f1877baf59363fde0adfa679d41ba8c69937b2":
    cargo build --locked -p flick --no-default-features --features wasm-backends
    node tools/bench/gather.mjs target/debug/flick {{quote(base)}}

# Idiomatic functional programming & explicit effects benchmark suite (#2548).
bench-fp runs="3" *args:
    cargo build --release -p flick
    node --test tools/bench/fp/index.test.mjs
    node tools/bench/fp/run.mjs --flick target/release/flick --runs {{runs}} {{args}}

# Paired source-to-executable build-speed benchmark: `flick build --target native` vs `go build` (#2547).
bench-build-pairs rounds="3" *args:
    cargo build --release -p flick
    node --test tools/perf/build-pairs/index.test.mjs
    node tools/perf/build-pairs/run.mjs --flick target/release/flick --rounds {{rounds}} {{args}}

# Cross-engine independent semantic oracles and fault-injection checks (#2528);
# run inside `nix develop .#llvm` to exercise native ELF and freestanding wasm32 rows.
conformance-cross-engine *args:
    cargo build -p flick
    node --test tools/backend-conformance/cross_engine.test.mjs
    node tools/backend-conformance/cross_engine.mjs target/debug/flick {{args}}

# Shared native backend conformance harness (#494 / N5): cross-engine suite,
# foreign C99 ABI/boundary consumers, debug/release/offline/cache parity, T2
# profiles, toolchain error diagnostics, and AArch64 cross-codegen check.
conformance-native *args:
    cargo test -p flick --bin flick -- --ignored builtins::runtime_archive::tests::runtime_archive_builds_with_host_clang_and_llvm_ar
    cargo build -p flick
    node --test tools/backend-conformance/native.test.mjs
    node tools/backend-conformance/native.mjs target/debug/flick {{args}}

# LLVM wasm32 WIT, WASI, Node loader, canonical ABI, and Perceus ownership checks (#2537).
conformance-llvm-wasm:
    cargo test -p flick-backend-native llvm_wasm
    cargo build -p flick
    FLICK_BACKENDS_PATH="$PWD/backends" node tools/backend-conformance/llvm_wasm_abi.mjs target/debug/flick
