//! Shared fixture helpers, differential runners, and Wasm validator checks for
//! `native_regions` integration tests.
#![allow(dead_code)]

use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine;
use flick_vm::engine::native::{self, ExecutionCounters, RegionBailoutHook};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::session::render_value;

struct MemHost<'a> {
    src: &'a str,
    has_std: bool,
}

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/Main.fl") {
            Ok(self.src.as_bytes().to_vec())
        } else if self.has_std {
            fs::read(p)
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        self.has_std.then_some(&["std"])
    }
}

pub fn lower_source(src: &str, entries: &[Name]) -> Program {
    let has_std = false;
    lower(&MemHost { src, has_std }, entries)
}

pub fn lower_source_with_std(src: &str, entries: &[Name]) -> Program {
    let has_std = true;
    lower(&MemHost { src, has_std }, entries)
}

fn lower(host: &MemHost<'_>, entries: &[Name]) -> Program {
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(host, &mut sources, None, &[PathBuf::from("/Main.fl")]);
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    let modules: Vec<_> = comp
        .modules
        .iter()
        .map(|m| (*m.ir).clone())
        .chain(build::builtin_modules().iter().cloned())
        .collect();
    let decls: Vec<_> = comp
        .modules
        .iter()
        .map(|m| m.declarations.as_ref())
        .chain(build::builtin_declarations().iter().map(AsRef::as_ref))
        .collect();
    let entry_refs: Vec<&Name> = entries.iter().collect();
    perceus::lower_roots_with_declarations(modules.iter(), decls, &entry_refs)
        .expect("perceus lower")
}

pub fn run_reference_rendered(
    program: &Program,
    entry: &Name,
    args: Vec<Value>,
    fuel: u64,
) -> (String, String) {
    let mut heap = Heap::new();
    let report = reference::execute_program_outcome(&mut heap, program, entry, args, fuel);
    let stdout = report.stdout;
    let rendered = match report.outcome {
        ProgramOutcome::Returned(val) => {
            let s = render_value(&heap, &val).expect("render reference");
            heap.drop_value(val).expect("drop reference value");
            s
        }
        other => {
            let desc = format!("{other:?}");
            let _ = other.release(&mut heap);
            desc
        }
    };
    heap.finish().expect("reference leaked");
    (rendered, stdout)
}

pub fn run_engine_rendered(
    program: &Program,
    entry: &Name,
    args: Vec<Value>,
    fuel: u64,
) -> (String, String) {
    let mut heap = Heap::new();
    let report = engine::execute_program_outcome(&mut heap, program, entry, args, fuel)
        .expect("engine prep");
    let stdout = report.stdout;
    let rendered = match report.outcome {
        ProgramOutcome::Returned(val) => {
            let s = render_value(&heap, &val).expect("render engine");
            heap.drop_value(val).expect("drop engine value");
            s
        }
        other => {
            let desc = format!("{other:?}");
            let _ = other.release(&mut heap);
            desc
        }
    };
    heap.finish().expect("engine zero leaks");
    (rendered, stdout)
}

pub fn run_native_prepared_rendered(
    prepared: &native::Prepared,
    args: Vec<Value>,
    fuel: u64,
    hook: RegionBailoutHook,
) -> (String, String, ExecutionCounters) {
    run_native_prepared_rendered_in(HostMode::Deterministic, prepared, args, fuel, hook)
}

pub fn run_native_prepared_rendered_in(
    mode: HostMode,
    prepared: &native::Prepared,
    args: Vec<Value>,
    fuel: u64,
    hook: RegionBailoutHook,
) -> (String, String, ExecutionCounters) {
    let mut heap = Heap::new();
    let res =
        native::execute_prepared_with_region_hook(&mut heap, prepared, args, fuel, mode, hook);
    let stdout = res.report.stdout;
    let rendered = match res.report.outcome {
        ProgramOutcome::Returned(val) => {
            let s = render_value(&heap, &val).expect("render native");
            heap.drop_value(val).expect("drop native value");
            s
        }
        other => {
            let desc = format!("{other:?}");
            let _ = other.release(&mut heap);
            desc
        }
    };
    heap.finish().expect("native zero leaks");
    assert_eq!(res.counters.left_objects, 0, "{:?}", res.counters);
    (rendered, stdout, res.counters)
}

pub fn assert_diff_rendered<F: Fn() -> Vec<Value>>(
    program: &Program,
    entry: &Name,
    cases: &[F],
    expect_region_calls: bool,
) {
    let prepared = native::prepare(program, entry).expect("native prepare");
    for make_args in cases {
        let (t0, out0) = run_reference_rendered(program, entry, make_args(), 20_000_000);
        let (t1, out1) = run_engine_rendered(program, entry, make_args(), 20_000_000);
        let (t2, out2, counters) = run_native_prepared_rendered(
            &prepared,
            make_args(),
            20_000_000,
            RegionBailoutHook::None,
        );
        assert_eq!(
            t1, t0,
            "engine vs reference mismatch on {}.{}",
            entry.module, entry.name
        );
        assert_eq!(out1, out0, "engine vs reference stdout mismatch");
        assert_eq!(
            t2, t0,
            "native vs reference mismatch on {}.{}",
            entry.module, entry.name
        );
        assert_eq!(out2, out0, "native vs reference stdout mismatch");
        if expect_region_calls && native::is_native_regions_enabled() {
            assert!(
                counters.region_calls >= 1,
                "expected region_calls >= 1 on {}.{}, got {counters:?}",
                entry.module,
                entry.name
            );
            assert_eq!(
                counters.region_bailouts, 0,
                "unexpected region bailout on {}.{}: {counters:?}",
                entry.module, entry.name
            );
        }
    }
}

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
pub fn assert_valid_standalone_wasm(prepared: &native::Prepared) {
    use wasmparser::{Parser, Payload, Validator};

    let bytes = prepared.region_wasm_bytes();
    assert!(
        !bytes.is_empty(),
        "expected non-empty standalone region wasm"
    );
    Validator::new()
        .validate_all(bytes)
        .expect("standalone region wasm must validate cleanly");
    let mut mem_count = 0;
    for payload in Parser::new(0).parse_all(bytes) {
        match payload.expect("parse wasm payload") {
            Payload::ImportSection(reader) => {
                for import in reader.into_imports() {
                    let import = import.expect("import item");
                    assert_eq!(
                        import.module, "flick_vm",
                        "forbidden external import namespace: {}.{}",
                        import.module, import.name
                    );
                }
            }
            Payload::MemorySection(reader) => {
                mem_count += reader.count();
            }
            _ => {}
        }
    }
    assert_eq!(mem_count, 1, "expected exactly one linear memory");
}
