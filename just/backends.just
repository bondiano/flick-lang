# The official backend components, built reproducibly and pinned.

# No WASI adapter: an official backend imports only the compiler input interface.
backend-component name:
    node --test tools/backend-package/*.test.mjs
    node tools/backend-package/build.mjs {{name}}
    mkdir -p target/backends
    cargo run -p flick-component-build -- target/backend-guest/wasm32-unknown-unknown/release/flick_backend_{{name}}.wasm target/backends/{{name}}.wasm

js-component: (backend-component "js")

go-component: (backend-component "go")

lua-component: (backend-component "lua")

# The Lua profile probes on the pinned hosts `nix develop` puts on PATH (or
# LUA51, LUAC, LUAJIT, LOVE): Lua 5.1.5, LuaJIT 2.1 with the JIT on and
# off, and LÖVE 11.5 headless; then the API snapshots of those hosts and
# the generated WoW addons, which no host here runs.
lua-probes:
    node backends/lua/probes/run.mjs

# The Lua fixtures, built through the committed component with the e2e
# compiler and run on the same pinned hosts; an error is checked at the
# Flick line its chunk's source map gives.
lua-run: e2e-compiler
    node backends/lua/fixtures/run.mjs {{flick}}

# LÖVE 11.5 host package, deterministic .love export, playable acceptance game
# (directory + .love, JIT-on and JIT-off), source-mapped init/update/draw errors,
# and compile-time Contact non-escape checks.
lua-love: e2e-compiler
    node backends/lua/fixtures/love_acceptance.mjs {{flick}}

# The kernel's conformance suite on Lua: the modules tests/kernel/lua.txt
# lists, with `flick test --target lua` on Lua 5.1.5 and LuaJIT with the JIT
# on and off, each report the same as on JS; and the globals the kernel
# chunks read, which every profile must define.
kernel-lua: e2e-compiler
    pnpm -C runtime build
    node backends/lua/fixtures/kernel.mjs {{flick}}

# Live Lua REPL conformance tests on both Lua 5.1.5 and LuaJIT 2.1.
lua-repl:
    cargo clippy -p flick --features lua-repl-tests --all-targets -- -D warnings
    cargo test -p flick --profile e2e --features lua-repl-tests --bin flick lua_conformance_tests -- --ignored

# Independent Lua semantic conformance suite (debug & release, dynamic inputs,
# negative/declined cases) on Lua 5.1.5, LuaJIT (JIT on/off), LÖVE 11.5, and WoW luac/sim.
lua-conformance: e2e-compiler
    node --test backends/lua/conformance/lib.test.mjs
    node backends/lua/conformance/run.mjs {{flick}}

# Reproducible WoW/LÖVE Lua performance benchmark harness (Flick debug, Flick release,
# handwritten Lua; JIT on/off, cold/warm, allocation counters, LÖVE stats, ratcheted budgets).
lua-bench *args="": e2e-compiler
    node --test tools/perf/lua/stats.test.mjs
    node tools/perf/lua/run.mjs {{flick}} {{args}}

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

# A real third-party backend fixture through the separate component world.
wasm-backends: backend-fixtures
    pnpm install --frozen-lockfile
    pnpm -C runtime build
    pnpm -C packages/effect-ts build
    cargo clippy -p flick-test-backend --features guest --target wasm32-wasip2 -- -D warnings
    just check-component js
    just check-component go
    just check-component lua
    cargo clippy -p flick-backend --features host --all-targets -- -D warnings
    cargo test -p flick-backend --profile e2e --features host --test component_host -- --include-ignored
    cargo clippy -p flick --features wasm-backends --all-targets -- -D warnings
    cargo test -p flick --profile e2e --features wasm-backends --bin flick --test backends -- --include-ignored
    cargo test -p flick --release --features wasm-plugins --test default_backend -- --include-ignored
    node --test tools/backend-conformance/report.test.mjs
    node tools/backend-conformance/index.mjs {{flick}} target/backends/js.wasm

# tests/kernel on both JS runtimes, as a Go executable, and on flick-vm's shared
# primitive library, in debug and release, then the tests/language modules
# tests/kernel/language.txt lists (`just language` runs them in debug).
# The primitive kernel's conformance suite on JS, Go, and flick-vm, in debug and release
kernel: e2e-compiler
    #!/usr/bin/env bash
    set -euo pipefail
    pnpm -C runtime build
    pnpm -C packages/effect-ts build
    modules=$(grep -v '^#' tests/kernel/language.txt | sed 's|.*|test/Language/&.fl|')
    for profile in debug release; do
        for target in "js --runtime rt" "js --runtime effect" go; do
            (cd tests/kernel && {{flick}} test --target $target --profile $profile)
        done
    done
    for target in js go; do
        (cd tests/language && {{flick}} test --target $target --profile release $modules)
    done
    cargo test -p flick-vm --test kernel_primitives
    cargo test -p flick-model --test model memory_kernel -- --nocapture
