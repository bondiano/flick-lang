use std::path::Path;
use wasmtime::component::{Component, Linker};
use wasmtime::{Engine, Store};

use super::super::common::{flick_in, project};

const LOCAL: &str = include_str!("LocalTest.fl");

// Shared record handles, checked writes via aliases with snapshots, then
// empty and nonempty initialized arrays. The invalid writes leave 3 in slot 0.
const PROBES: [(i32, i32); 34] = [
    (-1, 43),
    (0, 9),
    (1, 9),
    (2, 46),
    (10, 1334),
    (11, 338),
    (12, 333),
    (13, 1337),
    (19, -2),
    (20, -1),
    (23, 20),
    // A snapshot keeps old handles alive when both managed slots change.
    (30, 91),
    (31, 191),
    // The inner catch can succeed or raise to the enclosing handler.
    (40, 17),
    (41, 0),
    (43, 5),
    // Both arguments run once in order, even for an empty array.
    (49, -8),
    (50, 2),
    (53, 332),
    // A managed string is replaced by a literal and by a handled error message.
    (60, 8),
    (61, 7),
    (62, 9),
    // The local record owns a closure that captures that same handle.
    (73, 3),
    // Raise an error from each packed element, the bounds check, and a constructor.
    (80, 11),
    (81, 14),
    (82, 4),
    (83, 16),
    (91, 18),
    // A nested field owns a packed error with a managed string.
    (107, 42),
    (108, 2),
    // Both branches of from_result carry concrete error values.
    (110, 48),
    (111, 21),
    // A region-polymorphic writer runs at both immediate and managed layouts.
    (120, 1),
    (124, 45),
];

fn build_local(root: &Path, profile: &str) {
    let output = flick_in(root, &["build", "--offline", "--profile", profile]);
    assert!(
        output.status.success(),
        "{profile}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn local_storage_releases_values_after_success_and_handled_errors() -> wasmtime::Result<()> {
    let root = project(
        "wasm_local_array",
        &[
            (
                "flick.toml",
                "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"LocalTest\"\n[build]\nenvironment = \"wasm/node\"\n",
            ),
            ("src/LocalTest.fl", LOCAL),
        ],
    );
    let engine = Engine::default();
    for profile in ["debug", "release"] {
        build_local(&root, profile);
        let module = wasmtime::Module::from_file(&engine, root.join("dist/program.wasm"))?;
        let mut store = Store::new(&engine, ());
        let instance = wasmtime::Instance::new(&mut store, &module, &[])?;
        let probe = instance.get_typed_func::<i32, i32>(&mut store, "LocalTest.probe")?;
        let objects = instance.get_typed_func::<(), i32>(&mut store, "flick_heap_live_objects")?;
        let bytes = instance.get_typed_func::<(), i32>(&mut store, "flick_heap_live_bytes")?;
        let snapshot = instance.get_typed_func::<i32, u32>(&mut store, "LocalTest.snapshot")?;
        let unique = instance.get_typed_func::<u32, u32>(&mut store, "flick_rc_unique")?;
        let release = instance.get_typed_func::<u32, ()>(&mut store, "flick_release")?;
        for index in [-1, 0, 2] {
            let result = snapshot.call(&mut store, index)?;
            assert_eq!(unique.call(&mut store, result)?, 1);
            release.call(&mut store, result)?;
            assert_eq!(objects.call(&mut store, ())?, 0);
            assert_eq!(bytes.call(&mut store, ())?, 0);
            for (input, expected) in PROBES {
                assert_eq!(
                    probe.call(&mut store, input)?,
                    expected,
                    "{profile} input {input}"
                );
                assert_eq!(objects.call(&mut store, ())?, 0, "{profile} input {input}");
                assert_eq!(bytes.call(&mut store, ())?, 0, "{profile} input {input}");
            }
        }
    }
    Ok(())
}

#[test]
fn local_storage_runs_behind_a_wit_boundary() -> wasmtime::Result<()> {
    let root = project(
        "wasm_local_array_wit",
        &[
            (
                "flick.toml",
                "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\nenvironment = \"wasm/component\"\n[target.wasm]\nwit = \"test.wit\"\n",
            ),
            (
                "test.wit",
                "package example:local; world test { export probe: func(input: s32) -> s32; export snapshot: func(index: s32) -> list<s32>; }",
            ),
            ("src/LocalTest.fl", LOCAL),
        ],
    );
    let engine = Engine::default();
    for profile in ["debug", "release"] {
        build_local(&root, profile);
        let component = Component::from_file(&engine, root.join("dist/component.wasm"))?;
        let mut store = Store::new(&engine, ());
        let instance = Linker::new(&engine).instantiate(&mut store, &component)?;
        let probe = instance.get_typed_func::<(i32,), (i32,)>(&mut store, "probe")?;
        let snapshot = instance.get_typed_func::<(i32,), (Vec<i32>,)>(&mut store, "snapshot")?;
        for (i, expected) in [(-1, [1, 2]), (0, [7, 2]), (1, [1, 7]), (2, [1, 2])] {
            let (values,) = snapshot.call(&mut store, (i,))?;
            assert_eq!(values, [1, 2, expected[0], expected[1], 1, 2]);
        }
        for (input, expected) in PROBES {
            assert_eq!(
                probe.call(&mut store, (input,))?,
                (expected,),
                "{profile} input {input}"
            );
        }
    }
    Ok(())
}

#[test]
fn wasm_refuses_nonlocal_storage_before_writing_an_artifact() {
    let root = project(
        "wasm_confined_storage",
        &[
            (
                "flick.toml",
                "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"Main\"\n[build]\nenvironment = \"wasm/node\"\n",
            ),
            (
                "src/Main.fl",
                "module Main exposing (main)\n\ntype alias Counter = { mut value : Int }\n\nmain : Unit ->{State} Unit\nlet main () =\n  let c : Counter = { value = 0 }\n  c.value = 42\n",
            ),
        ],
    );
    let build = flick_in(&root, &["--offline", "build"]);
    let stderr = String::from_utf8_lossy(&build.stderr);
    assert!(!build.status.success(), "{stderr}");
    assert!(stderr.contains("FLICK-P013"), "{stderr}");
    assert!(stderr.contains("storage.confined"), "{stderr}");
    assert!(!root.join("dist/program.wasm").exists());
}
