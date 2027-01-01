//! `@no_alloc` around the storage of `native/wasm32`: what a loop over a
//! reserved buffer may not do, and what the memory report says beside it.

use std::path::{Path, PathBuf};

use serde_json::Value;
use wasmtime::{Engine, Module};

use super::super::common::{flick_in, project};
use super::storage::{Guest, PAGE, build, storage_project};
use super::{NATIVE_TOOLS, require_llvm_tools};

const LOOPS: &str = include_str!("storage/Loops.fl");

/// What each turn of `Loops.typed` computes from the element it reads.
const TURN: &str = "Option.with_default 0 (Range.get (Range.view writer) i) + 1";

/// The loop of the storage tests with another turn.
fn loops(turn: &str) -> String {
    assert!(LOOPS.contains(TURN));
    LOOPS
        .replace(TURN, turn)
        .replace("import BufferPool\n", "import BufferPool\nimport List\n")
}

fn library(name: &str, source: &str) -> PathBuf {
    let std_path = concat!(env!("CARGO_MANIFEST_DIR"), "/../packages/std");
    let manifest = format!(
        "schema-version = 1\n[project]\nkind = \"lib\"\n\
         [dependencies]\nstd = {{ path = \"{std_path}\" }}\n\
         [build]\nenvironment = \"native/wasm32-node\"\n\
         [target.native]\nwasm-cabi = true\n{NATIVE_TOOLS}"
    );
    project(name, &[("flick.toml", &manifest), ("src/Loops.fl", source)])
}

fn refused(root: &Path) -> String {
    let out = flick_in(root, &["check", "--offline"]);
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(!out.status.success(), "{stderr}");
    assert!(stderr.contains("FLICK-T145"), "{stderr}");
    stderr
}

#[test]
fn a_loop_over_a_reserved_buffer_may_not_ask_for_memory() {
    for (name, turn, why) in [
        (
            "descriptor",
            "(match Range.slice i 1 (Range.view writer) with | Ok one -> Range.length one | Err _ -> 0)",
            "allocates memory",
        ),
        // no call takes that branch
        (
            "branch",
            "(if n == -5 then List.length (List.append [n] [last]) else n)",
            "allocates memory",
        ),
    ] {
        let root = library(&format!("wasm32_no_alloc_{name}"), &loops(turn));
        let told = refused(&root);
        assert!(told.contains("`turns`"), "{name}: {told}");
        assert!(told.contains(why), "{name}: {told}");
    }
}

#[test]
fn a_function_of_the_host_may_allocate() {
    let manifest = format!(
        "schema-version = 1\n[project]\nkind = \"lib\"\n\
         [build]\nenvironment = \"native/wasm32-component\"\n\
         [target.native]\nwit = \"clock.wit\"\n{NATIVE_TOOLS}"
    );
    let root = project(
        "wasm32_no_alloc_import",
        &[
            ("flick.toml", &manifest),
            (
                "clock.wit",
                "package example:clock;\ninterface ticks {\n  next: func(n: s32) -> s32;\n}\n\
                 world w {\n  import ticks;\n  export later: func(n: s32) -> s32;\n}\n",
            ),
            (
                "src/Later.fl",
                "module Later exposing (later)\n\nnext : Int -> Int\n\
                 foreign pure next from \"wit:example:clock/ticks\" \"next\"\n\n\
                 @no_alloc\n@export \"later\"\nlater : Int -> Int\nlet later n = next n + 1\n",
            ),
        ],
    );
    let told = refused(&root);
    assert!(
        told.contains("`later` calls a host function, which may allocate"),
        "{told}"
    );
}

/// A block the heap gives out again needs no page, and is an allocation.
#[test]
fn memory_that_does_not_grow_proves_no_absence_of_allocations() -> wasmtime::Result<()> {
    if !require_llvm_tools() {
        return Ok(());
    }
    let source = loops("List.length (List.append [n] [last])");
    refused(&library("wasm32_no_alloc_reuse", &source));

    let root = library(
        "wasm32_alloc_reuse",
        &source.replace("@no_alloc\nturns", "turns"),
    );
    let engine = Engine::default();
    for profile in ["debug", "release"] {
        build(&root, profile);
        let module = Module::from_file(&engine, root.join("dist/module.wasm"))?;
        let mut guest = Guest::new(&engine, &module, 4 * PAGE)?;
        guest.call("Loops.typed", 16)?;
        let before = ["flick_heap_allocations", "flick_heap_reuses"].map(|it| guest.counter(it));
        let pages = guest.pages();
        guest.call("Loops.typed", 100_000)?;
        assert_eq!(guest.pages(), pages, "{profile}");
        for (name, before) in ["flick_heap_allocations", "flick_heap_reuses"]
            .into_iter()
            .zip(before)
        {
            let more = guest.counter(name) - before;
            assert!(more >= 100_000, "{profile} {name}: {more}");
        }
    }
    Ok(())
}

/// The figures of `--memory-report`, by name.
fn report(root: &Path) -> impl Fn(&str) -> Value {
    let out = flick_in(root, &["build", "--offline", "--memory-report=json"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stderr}");
    let report: Value = serde_json::from_slice(&out.stdout).expect("a report");
    let figures = report["programs"][0]["figures"].clone();
    move |name| {
        let all = figures.as_array().expect("figures").iter();
        let found = all.filter(|it| it["name"] == name).collect::<Vec<_>>();
        assert_eq!(found.len(), 1, "{name}: {figures}");
        found[0]["bytes"].clone()
    }
}

#[test]
fn the_report_keeps_the_module_apart_from_its_adapters() {
    if !require_llvm_tools() {
        return;
    }
    let core = storage_project("wasm32_report", "wasm32-node", "wasm-cabi = true", &[]);
    let figure = report(&core);
    assert_eq!(figure("stack"), 65536);
    assert_eq!(figure("linear memory at the start"), 131_072);
    assert_eq!(figure("static"), 38);
    for unknown in ["linear memory at most", "call stack", "process"] {
        assert_eq!(figure(unknown), Value::Null, "{unknown}");
    }

    let component = storage_project(
        "wasm32_report_wit",
        "wasm32-component",
        "wit = \"storage.wit\"",
        &["src/Frames.fl", "storage.wit"],
    );
    let figure = report(&component);
    assert_eq!(figure("stack"), 65536);
    assert_eq!(figure("static"), 38);
    // a number travels in a register, a list through the memory
    assert_eq!(figure("adapter of `fits`"), 0);
    assert_eq!(figure("adapter of `doubled`"), Value::Null);
}
