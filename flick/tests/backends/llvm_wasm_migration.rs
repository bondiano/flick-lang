//! End-to-end `#2542` LLVM `wasm32` migration parity, WIT/WASI component
//! packaging, `@no_alloc` / `storage.local` verification, synchronous plugin
//! compilation, and rollback-to-pinned-seed tests.

#[path = "llvm_wasm_migration/bytes.rs"]
mod bytes;
#[path = "llvm_wasm_migration/component.rs"]
mod component;
#[path = "llvm_wasm_migration/local_no_alloc.rs"]
mod local_no_alloc;
#[path = "llvm_wasm_migration/storage.rs"]
mod storage;
#[path = "llvm_wasm_migration/storage_no_alloc.rs"]
mod storage_no_alloc;

use std::env;
use std::fs;
use std::path::Path;
use std::process::Command;

use wasmtime::component::{Component, Linker};
use wasmtime::{Engine, Store};

use super::common::{flick_in, project};

pub(super) const NATIVE_TOOLS: &str =
    "[tools]\n\"flick/native\" = [\"opt\", \"llc\", \"clang\", \"wasm-ld\"]\n";

fn has_llvm_wasm_tools() -> bool {
    ["opt", "llc", "clang", "wasm-ld"]
        .iter()
        .all(|t| Command::new(t).arg("--version").output().is_ok())
}

pub(super) fn require_llvm_tools() -> bool {
    if has_llvm_wasm_tools() {
        return true;
    }
    assert!(
        env::var_os("FLICK_REQUIRE_LLVM_TESTS").is_none(),
        "FLICK_REQUIRE_LLVM_TESTS is set but LLVM wasm32 tools (opt, llc, clang, wasm-ld) are missing"
    );
    false
}

pub(super) fn copy_tree(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("mkdir");
    for entry in fs::read_dir(from).expect("readdir") {
        let entry = entry.expect("entry");
        let name = entry.file_name();
        if matches!(name.to_str(), Some(".flick" | "dist")) {
            continue;
        }
        let src = entry.path();
        let dst = to.join(&name);
        if src.is_dir() {
            copy_tree(&src, &dst);
        } else {
            fs::copy(&src, &dst).expect("copy");
        }
    }
}

#[test]
fn native_wasm32_component_counter_matches_typed_wit_contract() {
    if !require_llvm_tools() {
        return;
    }
    let root = project(
        "llvm_wasm_component_counter",
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n[project]\nkind = \"lib\"\n\
                     [build]\nenvironment = \"native/wasm32-component\"\n\
                     [target.native]\nwit = \"counter.wit\"\n{NATIVE_TOOLS}"
                ),
            ),
            (
                "counter.wit",
                "package example:counter; world counter { export increment: func(value: s32) -> s32; }",
            ),
            (
                "src/Counter.fl",
                "module Counter exposing (increment)\n\n@export \"increment\"\nincrement : Int -> Int\nlet increment value = value + 1\n",
            ),
        ],
    );
    let check = flick_in(&root, &["check", "--offline"]);
    assert!(
        check.status.success(),
        "check failed: {}",
        String::from_utf8_lossy(&check.stderr)
    );
    let engine = Engine::default();
    for profile in ["debug", "release"] {
        let build = flick_in(&root, &["build", "--offline", "--profile", profile]);
        assert!(
            build.status.success(),
            "{profile} build failed: {}",
            String::from_utf8_lossy(&build.stderr)
        );
        let component = Component::from_file(&engine, root.join("dist/component.wasm"))
            .expect("native/wasm32-component emits a validated WIT component");
        let mut store = Store::new(&engine, ());
        let instance = Linker::new(&engine)
            .instantiate(&mut store, &component)
            .expect("instantiate native counter component");
        let increment = instance
            .get_typed_func::<(i32,), (i32,)>(&mut store, "increment")
            .expect("typed WIT export");
        for (input, expected) in [(0, 1), (-15, -14), (i32::MAX, i32::MIN)] {
            assert_eq!(
                increment.call(&mut store, (input,)).expect("call"),
                (expected,),
                "{profile} input {input}"
            );
        }
    }
}

#[test]
fn native_wasm32_wasi_delivers_working_command_component() {
    if !require_llvm_tools() {
        return;
    }
    let root = project(
        "llvm_wasm_wasi_command",
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"Echo\"\n\
                     [build]\nenvironment = \"native/wasm32-wasi\"\n{NATIVE_TOOLS}"
                ),
            ),
            (
                "src/Echo.fl",
                "module Echo exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n",
            ),
        ],
    );
    let engine = Engine::default();
    for profile in ["debug", "release"] {
        let build = flick_in(&root, &["build", "--offline", "--profile", profile]);
        assert!(
            build.status.success(),
            "{profile}: {}",
            String::from_utf8_lossy(&build.stderr)
        );
        let component = Component::from_file(&engine, root.join("dist/main.wasm"))
            .expect("native/wasm32-wasi emits a validated WASI command component");
        let mut store = Store::new(&engine, ());
        let guest = Linker::new(&engine)
            .instantiate(&mut store, &component)
            .expect("instantiate native WASI command");
        let iface = guest
            .get_export_index(&mut store, None, "wasi:cli/run@0.2.0")
            .expect("WASI run interface");
        let run = guest
            .get_export_index(&mut store, Some(&iface), "run")
            .expect("WASI run export");
        assert_eq!(
            guest
                .get_typed_func::<(), (Result<(), ()>,)>(&mut store, run)
                .expect("typed WASI run")
                .call(&mut store, ())
                .expect("execute WASI run"),
            (Ok(()),),
            "{profile}"
        );
    }
}

#[test]
fn native_wasm32_migration_and_rollback_against_pinned_wasm_seed() {
    if !require_llvm_tools() {
        return;
    }
    let wasm_seed =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../backends/wasm/package/component.wasm");
    let seed_bytes = fs::read(&wasm_seed).expect("pinned official wasm seed component");
    let seed_sha = flick_backend::sha256(&seed_bytes);
    let root = project(
        "llvm_wasm_rollback_drill",
        &[
            (
                "flick.toml",
                "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\nenvironment = \"wasm/component\"\n[target.wasm]\nwit = \"counter.wit\"\n",
            ),
            (
                "counter.wit",
                "package example:counter; world counter { export increment: func(value: s32) -> s32; }",
            ),
            (
                "src/Counter.fl",
                "module Counter exposing (increment)\n\n@export \"increment\"\nincrement : Int -> Int\nlet increment value = value + 1\n",
            ),
        ],
    );
    fs::write(root.join("seed-wasm.wasm"), &seed_bytes).expect("write pinned seed");

    let run_counter = |path: &Path| -> i32 {
        let engine = Engine::default();
        let component = Component::from_file(&engine, path).expect("load component");
        let mut store = Store::new(&engine, ());
        let instance = Linker::new(&engine)
            .instantiate(&mut store, &component)
            .expect("instantiate");
        instance
            .get_typed_func::<(i32,), (i32,)>(&mut store, "increment")
            .expect("increment")
            .call(&mut store, (41,))
            .expect("call")
            .0
    };

    // 1. Baseline: official `wasm/component`.
    let base = flick_in(&root, &["build", "--offline", "--profile", "release"]);
    assert!(
        base.status.success(),
        "{}",
        String::from_utf8_lossy(&base.stderr)
    );
    assert_eq!(run_counter(&root.join("dist/component.wasm")), 42);

    // 2. Migrate to `native/wasm32-component`.
    fs::write(
        root.join("flick.toml"),
        format!(
            "schema-version = 1\n[project]\nkind = \"lib\"\n\
             [build]\nenvironment = \"native/wasm32-component\"\n\
             [target.native]\nwit = \"counter.wit\"\n{NATIVE_TOOLS}"
        ),
    )
    .expect("migrate manifest");
    let migrated = flick_in(&root, &["build", "--offline", "--profile", "release"]);
    assert!(
        migrated.status.success(),
        "{}",
        String::from_utf8_lossy(&migrated.stderr)
    );
    assert_eq!(run_counter(&root.join("dist/component.wasm")), 42);

    // 3. Rollback cleanly to the pinned offline `flick/wasm` seed component.
    fs::write(
        root.join("flick.toml"),
        format!(
            "schema-version = 1\n[project]\nkind = \"lib\"\n\
             [build]\nenvironment = \"wasm/component\"\n\
             [build.backend]\nid = \"flick/wasm\"\nversion = \"{}\"\n\
             component = \"seed-wasm.wasm\"\nsha256 = \"{seed_sha}\"\n\
             [target.wasm]\nwit = \"counter.wit\"\n",
            env!("CARGO_PKG_VERSION")
        ),
    )
    .expect("rollback manifest");
    let rolled_back = flick_in(&root, &["build", "--offline", "--profile", "release"]);
    assert!(
        rolled_back.status.success(),
        "{}",
        String::from_utf8_lossy(&rolled_back.stderr)
    );
    assert_eq!(run_counter(&root.join("dist/component.wasm")), 42);
}
