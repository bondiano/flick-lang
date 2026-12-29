//! `storage.local` reclamation behind WIT, confined/arena/async/`@no_alloc` refusals, and confirmed `@no_alloc` loops.

use wasmtime::component::{Component, Linker};
use wasmtime::{Engine, Instance, Module, Store};

use super::super::common::{flick_in, project};
use super::{NATIVE_TOOLS, require_llvm_tools};

const LOCAL_SRC: &str = include_str!("../wasm/LocalTest.fl");

const LOCAL_PROBES: [(i32, i32); 34] = [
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
    (30, 91),
    (31, 191),
    (40, 17),
    (41, 0),
    (43, 5),
    (49, -8),
    (50, 2),
    (53, 332),
    (60, 8),
    (61, 7),
    (62, 9),
    (73, 3),
    (80, 11),
    (81, 14),
    (82, 4),
    (83, 16),
    (91, 18),
    (107, 42),
    (108, 2),
    (110, 48),
    (111, 21),
    (120, 1),
    (124, 45),
];

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end debug and release check for both core module and WIT component local storage"
)]
fn native_wasm32_local_storage_releases_values_and_runs_behind_wit() -> wasmtime::Result<()> {
    if !require_llvm_tools() {
        return Ok(());
    }
    let core_root = project(
        "llvm_wasm_local_core",
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"LocalTest\"\n\
                     [build]\nenvironment = \"native/wasm32-node\"\n\
                     [target.native]\nwasm-cabi = true\n{NATIVE_TOOLS}"
                ),
            ),
            ("src/LocalTest.fl", LOCAL_SRC),
        ],
    );
    let engine = Engine::default();
    for profile in ["debug", "release"] {
        let build = flick_in(&core_root, &["build", "--offline", "--profile", profile]);
        assert!(
            build.status.success(),
            "core {profile}: {}",
            String::from_utf8_lossy(&build.stderr)
        );
        let module = Module::from_file(&engine, core_root.join("dist/module.wasm"))?;
        let mut store = Store::new(&engine, ());
        let instance = Instance::new(&mut store, &module, &[])?;
        let probe = instance.get_typed_func::<i32, i32>(&mut store, "LocalTest.probe")?;
        let objects = instance.get_typed_func::<(), i32>(&mut store, "flick_heap_live_objects")?;
        let bytes = instance.get_typed_func::<(), i32>(&mut store, "flick_heap_live_bytes")?;
        let snapshot = instance.get_typed_func::<i32, u32>(&mut store, "LocalTest.snapshot")?;
        let unique = instance.get_typed_func::<u32, u32>(&mut store, "flick_rc_unique")?;
        let release = instance.get_typed_func::<u32, ()>(&mut store, "flick_release")?;
        for index in [-1, 0, 2] {
            let result = snapshot.call(&mut store, index)?;
            assert_eq!(unique.call(&mut store, result)?, 1, "{profile} idx {index}");
            release.call(&mut store, result)?;
            assert_eq!(objects.call(&mut store, ())?, 0, "{profile} idx {index}");
            assert_eq!(bytes.call(&mut store, ())?, 0, "{profile} idx {index}");
            for (input, expected) in LOCAL_PROBES {
                assert_eq!(
                    probe.call(&mut store, input)?,
                    expected,
                    "core {profile} input {input}"
                );
                assert_eq!(
                    objects.call(&mut store, ())?,
                    0,
                    "core {profile} leaked objects on input {input}"
                );
                assert_eq!(
                    bytes.call(&mut store, ())?,
                    0,
                    "core {profile} leaked bytes on input {input}"
                );
            }
        }
    }

    let wit_root = project(
        "llvm_wasm_local_wit",
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n[project]\nkind = \"lib\"\n\
                     [build]\nenvironment = \"native/wasm32-component\"\n\
                     [target.native]\nwit = \"test.wit\"\n{NATIVE_TOOLS}"
                ),
            ),
            (
                "test.wit",
                "package example:local; world test { export probe: func(input: s32) -> s32; export snapshot: func(index: s32) -> list<s32>; }",
            ),
            ("src/LocalTest.fl", LOCAL_SRC),
        ],
    );
    for profile in ["debug", "release"] {
        let build = flick_in(&wit_root, &["build", "--offline", "--profile", profile]);
        assert!(
            build.status.success(),
            "wit {profile}: {}",
            String::from_utf8_lossy(&build.stderr)
        );
        let component = Component::from_file(&engine, wit_root.join("dist/component.wasm"))?;
        let mut store = Store::new(&engine, ());
        let instance = Linker::new(&engine).instantiate(&mut store, &component)?;
        let probe = instance.get_typed_func::<(i32,), (i32,)>(&mut store, "probe")?;
        let snapshot = instance.get_typed_func::<(i32,), (Vec<i32>,)>(&mut store, "snapshot")?;
        for (i, expected) in [(-1, [1, 2]), (0, [7, 2]), (1, [1, 7]), (2, [1, 2])] {
            let (values,) = snapshot.call(&mut store, (i,))?;
            assert_eq!(values, [1, 2, expected[0], expected[1], 1, 2]);
        }
        for (input, expected) in LOCAL_PROBES {
            assert_eq!(
                probe.call(&mut store, (input,))?,
                (expected,),
                "wit {profile} input {input}"
            );
        }
    }
    Ok(())
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "table-driven negative preflight assertions for confined storage, @no_alloc violations, arenas, and async WIT"
)]
fn native_wasm32_refuses_confined_storage_async_wit_and_no_alloc_violations() {
    let confined = project(
        "llvm_wasm_confined_refusal",
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"Main\"\n\
                     [build]\nenvironment = \"native/wasm32-node\"\n{NATIVE_TOOLS}"
                ),
            ),
            (
                "src/Main.fl",
                "module Main exposing (main)\n\ntype alias Counter = { mut value : Int }\n\nmain : Unit ->{State} Unit\nlet main () =\n  let c : Counter = { value = 0 }\n  c.value = 42\n",
            ),
        ],
    );
    let check = flick_in(&confined, &["check", "--offline"]);
    let stderr = String::from_utf8_lossy(&check.stderr);
    assert!(!check.status.success(), "{stderr}");
    assert!(
        stderr.contains("FLICK-P012") || stderr.contains("FLICK-P013"),
        "{stderr}"
    );
    assert!(stderr.contains("storage.confined"), "{stderr}");
    let build = flick_in(&confined, &["build", "--offline"]);
    let bstderr = String::from_utf8_lossy(&build.stderr);
    assert!(!build.status.success(), "{bstderr}");
    assert!(bstderr.contains("storage.confined"), "{bstderr}");
    assert!(!confined.join("dist/module.wasm").exists());

    let std_path = concat!(env!("CARGO_MANIFEST_DIR"), "/../packages/std");
    let no_alloc_bad = project(
        "llvm_wasm_no_alloc_refusal",
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"Entry\"\n\
                     [dependencies]\nstd = {{ path = \"{std_path}\" }}\n\
                     [build]\nenvironment = \"native/wasm32-node\"\n{NATIVE_TOOLS}"
                ),
            ),
            (
                "src/Entry.fl",
                "module Entry exposing (main, probe)\nimport List\n\n@no_alloc\n@export \"probe\"\nprobe : Int -> Int\nlet probe x = List.length [x, x]\n\nmain : Unit -> Unit\nlet main () = ()\n",
            ),
        ],
    );
    let check_na = flick_in(&no_alloc_bad, &["check", "--offline"]);
    let na_stderr = String::from_utf8_lossy(&check_na.stderr);
    assert!(!check_na.status.success(), "{na_stderr}");
    assert!(na_stderr.contains("FLICK-T145"), "{na_stderr}");
    assert!(
        na_stderr.contains("`probe` allocates memory"),
        "{na_stderr}"
    );

    for (name, decls, expected_msg) in [
        (
            "growing_collection",
            "@no_alloc\ngrow : Int -> List Int -> List Int\nlet rec grow n xs = if n == 0 then xs else grow (n - 1) (List.append [n] xs)\n\nprobe : Int -> Int\nlet probe x = List.length (grow x [])\n",
            "`grow` allocates memory",
        ),
        (
            "unknown_callback",
            "@no_alloc\ntwice : (Int -> Int) -> Int -> Int\nlet twice f x = f (f x)\n\nprobe : Int -> Int\nlet probe x = twice (if x > 0 then (+ x) else (* x)) x\n",
            "`twice` applies a function value, whose code may allocate",
        ),
        (
            "error_path",
            "type error Low = Low Int\n\nneed : Int -> Int ->{; Low} Int\nlet need least x = if x > least then x + x else Fail.fail (Low x)\n\n@no_alloc\nboth : Int ->{; Low} Int\nlet both x = need 0 x + need 1 x\n\nprobe : Int -> Int\nlet probe x =\n  try both x with\n  | Low n -> n\n",
            "`both` calls `need`, which allocates memory",
        ),
        (
            "partial_application",
            "add : Int -> Int -> Int\nlet add x y = x * y + 1\n\n@no_alloc\nprobe : Int -> Int\nlet probe x =\n  let more = add x\n  more 1 + more 2\n",
            "`probe` applies a function value, whose code may allocate",
        ),
    ] {
        let case_root = project(
            &format!("llvm_wasm_no_alloc_{name}"),
            &[
                (
                    "flick.toml",
                    &format!(
                        "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"Entry\"\n\
                         [dependencies]\nstd = {{ path = \"{std_path}\" }}\n\
                         [build]\nenvironment = \"native/wasm32-node\"\n{NATIVE_TOOLS}"
                    ),
                ),
                (
                    "src/Entry.fl",
                    &format!(
                        "module Entry exposing (main, probe)\nimport List\n\n{}\nmain : Unit -> Unit\nlet main () = ()\n",
                        decls.replace("probe : Int", "@export \"probe\"\nprobe : Int")
                    ),
                ),
            ],
        );
        let out = flick_in(&case_root, &["check", "--offline"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{name}: {err}");
        assert!(err.contains("FLICK-T145"), "{name}: {err}");
        assert!(err.contains(expected_msg), "{name}: {err}");
    }

    let arena_bad = project(
        "llvm_wasm_arena_refusal",
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n\
                     [dependencies]\nstd = {{ path = \"{std_path}\" }}\n\
                     [build]\nenvironment = \"native/wasm32-node\"\n{NATIVE_TOOLS}"
                ),
            ),
            (
                "src/App/Main.fl",
                "module App.Main exposing (main)\nimport Arena\nmain : Unit ->{State} Unit\nlet main () = scope {\n  let slots = Arena.make ()\n  let _ = Arena.alloc slots 1\n  ()\n}\n",
            ),
        ],
    );
    let check_arena = flick_in(&arena_bad, &["check", "--offline"]);
    let arena_err = String::from_utf8_lossy(&check_arena.stderr);
    assert!(!check_arena.status.success(), "{arena_err}");
    assert!(
        arena_err.contains("FLICK-P012")
            && arena_err.contains("direct Wasm does not support arenas"),
        "{arena_err}"
    );

    let async_wit = project(
        "llvm_wasm_async_refusal",
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n[project]\nkind = \"lib\"\n\
                     [build]\nenvironment = \"native/wasm32-component\"\n\
                     [target.native]\nwit = \"async.wit\"\n{NATIVE_TOOLS}"
                ),
            ),
            (
                "async.wit",
                "package example:clock;\nworld w {\n  export tick: async func() -> s32;\n}\n",
            ),
            (
                "src/Tick.fl",
                "module Tick exposing (tick)\n@export \"tick\"\ntick : Unit -> Int\nlet tick () = 1\n",
            ),
        ],
    );
    let check_async = flick_in(&async_wit, &["check", "--offline"]);
    let async_stderr = String::from_utf8_lossy(&check_async.stderr);
    assert!(!check_async.status.success(), "{async_stderr}");
    assert!(
        async_stderr.contains("FLICK-P012")
            && async_stderr.contains("refused in synchronous profile"),
        "{async_stderr}"
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "verifies constant allocation counts across 10x round scaling for LocalBuffer and Bytes loops in debug and release"
)]
fn native_wasm32_no_alloc_confirmed_loops_keep_constant_allocations() -> wasmtime::Result<()> {
    if !require_llvm_tools() {
        return Ok(());
    }
    let std_path = concat!(env!("CARGO_MANIFEST_DIR"), "/../packages/std");
    let loops_src = r#"module Entry exposing (main, writes, reads, matches)

import Buffer exposing (Size)
import Buffer.Local as LocalBuffer
import Bytes
import List

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

@no_alloc
rounds : LocalBuffer.Mutable s Buffer.Managed 4 Int -> Int ->{mut s} Int
let rec rounds b n =
  if n == 0 then
    0
  else if LocalBuffer.set b (n % 4) n && not (LocalBuffer.set b 9 n) then
    rounds b (n - 1)
  else
    n

@export "writes"
writes : Int -> Int
let writes n = mut {
  match LocalBuffer.make four 4 0 with
  | None -> -1
  | Some buffer ->
    let left = rounds buffer n
    left + Option.with_default 0 (LocalBuffer.get buffer 1)
}

@no_alloc
high : Bytes.Bytes -> Int -> Int -> Int -> Int
let rec high bytes n i total =
  if n == 0 then
    total
  else if i >= 0 && i < Bytes.length bytes then
    high bytes (n - 1) (i + 1) (if Bytes.get_proven i bytes >= 128 then total + 1 else total)
  else
    high bytes n 0 total

@export "reads"
reads : Int -> Int
let reads n =
  match Bytes.from_list (List.initialize 64 (fun i -> (73 * i + 19) % 256)) with
  | Err _ -> -1
  | Ok bytes -> high bytes n 0 0

@no_alloc
matched : Bytes.Bytes -> Int -> Int -> Int -> Int
let rec matched bytes n i total =
  if n == 0 then
    total
  else
    match Bytes.get i bytes with
    | Some byte -> matched bytes (n - 1) (i + 1) (if byte >= 128 then total + 1 else total)
    | None -> matched bytes n 0 total

@export "matches"
matches : Int -> Int
let matches n =
  match Bytes.from_list (List.initialize 64 (fun i -> (73 * i + 19) % 256)) with
  | Err _ -> -1
  | Ok bytes -> matched bytes n 0 0

main : Unit -> Unit
let main () = ()
"#;
    let root = project(
        "llvm_wasm_no_alloc_loops",
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"Entry\"\n\
                     [dependencies]\nstd = {{ path = \"{std_path}\" }}\n\
                     [build]\nenvironment = \"native/wasm32-node\"\n\
                     [target.native]\nwasm-cabi = true\n{NATIVE_TOOLS}"
                ),
            ),
            ("src/Entry.fl", loops_src),
        ],
    );
    let engine = Engine::default();
    for profile in ["debug", "release"] {
        let build = flick_in(&root, &["build", "--offline", "--profile", profile]);
        let stderr = String::from_utf8_lossy(&build.stderr);
        assert!(build.status.success(), "{profile}: {stderr}");
        let module = Module::from_file(&engine, root.join("dist/module.wasm"))?;
        let mut store = Store::new(&engine, ());
        let instance = Instance::new(&mut store, &module, &[])?;
        let count = instance.get_typed_func::<(), i32>(&mut store, "flick_heap_allocations")?;
        for (name, few, many) in [
            ("Entry.writes", (40, 1), (400, 1)),
            ("Entry.reads", (64, 28), (640, 280)),
            ("Entry.matches", (64, 28), (640, 280)),
        ] {
            let run = instance.get_typed_func::<i32, i32>(&mut store, name)?;
            let mut cost = |(rounds, expected)| -> wasmtime::Result<i32> {
                let before = count.call(&mut store, ())?;
                assert_eq!(run.call(&mut store, rounds)?, expected, "{profile} {name}");
                Ok(count.call(&mut store, ())? - before)
            };
            let (few_c, many_c) = (cost(few)?, cost(many)?);
            assert!(few_c > 0, "{profile} {name}: setup allocation counted");
            assert_eq!(few_c, many_c, "{profile} {name}: @no_alloc loop allocated");
        }
    }
    Ok(())
}
