//! Shared fixture helpers, differential runners, and Wasm validator checks for
//! `tier2_regions` integration tests.
#![allow(dead_code)]

use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::session::render_value;
use flick_vm::tier0::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::tier1;
use flick_vm::tier2::{self, ExecutionCounters, RegionBailoutHook};

struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/Main.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }
}

pub fn lower_source(src: &str, entries: &[Name]) -> Program {
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(
        &MemHost(src),
        &mut sources,
        None,
        &[PathBuf::from("/Main.fl")],
    );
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

pub fn run_tier0_rendered(
    program: &Program,
    entry: &Name,
    args: Vec<Value>,
    fuel: u64,
) -> (String, String) {
    let mut heap = Heap::new();
    let report = tier0::execute_program_outcome(&mut heap, program, entry, args, fuel);
    let stdout = report.stdout;
    let rendered = match report.outcome {
        ProgramOutcome::Returned(val) => {
            let s = render_value(&heap, &val).expect("render tier0");
            heap.drop_value(val).expect("drop tier0 value");
            s
        }
        other => {
            let desc = format!("{other:?}");
            let _ = other.release(&mut heap);
            desc
        }
    };
    heap.finish().expect("tier0 zero leaks");
    (rendered, stdout)
}

pub fn run_tier1_rendered(
    program: &Program,
    entry: &Name,
    args: Vec<Value>,
    fuel: u64,
) -> (String, String) {
    let mut heap = Heap::new();
    let report =
        tier1::execute_program_outcome(&mut heap, program, entry, args, fuel).expect("tier1 prep");
    let stdout = report.stdout;
    let rendered = match report.outcome {
        ProgramOutcome::Returned(val) => {
            let s = render_value(&heap, &val).expect("render tier1");
            heap.drop_value(val).expect("drop tier1 value");
            s
        }
        other => {
            let desc = format!("{other:?}");
            let _ = other.release(&mut heap);
            desc
        }
    };
    heap.finish().expect("tier1 zero leaks");
    (rendered, stdout)
}

pub fn run_tier2_prepared_rendered(
    prepared: &tier2::Prepared,
    args: Vec<Value>,
    fuel: u64,
    hook: RegionBailoutHook,
) -> (String, String, ExecutionCounters) {
    let mut heap = Heap::new();
    let res = tier2::execute_prepared_with_region_hook(
        &mut heap,
        prepared,
        args,
        fuel,
        HostMode::Deterministic,
        hook,
    );
    let stdout = res.report.stdout;
    let rendered = match res.report.outcome {
        ProgramOutcome::Returned(val) => {
            let s = render_value(&heap, &val).expect("render tier2");
            heap.drop_value(val).expect("drop tier2 value");
            s
        }
        other => {
            let desc = format!("{other:?}");
            let _ = other.release(&mut heap);
            desc
        }
    };
    heap.finish().expect("tier2 zero leaks");
    (rendered, stdout, res.counters)
}

pub fn assert_diff_rendered<F: Fn() -> Vec<Value>>(
    program: &Program,
    entry: &Name,
    cases: &[F],
    expect_region_calls: bool,
) {
    let prepared = tier2::prepare(program, entry).expect("tier2 prepare");
    for make_args in cases {
        let (t0, out0) = run_tier0_rendered(program, entry, make_args(), 20_000_000);
        let (t1, out1) = run_tier1_rendered(program, entry, make_args(), 20_000_000);
        let (t2, out2, counters) = run_tier2_prepared_rendered(
            &prepared,
            make_args(),
            20_000_000,
            RegionBailoutHook::None,
        );
        assert_eq!(
            t1, t0,
            "tier1 vs tier0 mismatch on {}.{}",
            entry.module, entry.name
        );
        assert_eq!(out1, out0, "tier1 vs tier0 stdout mismatch");
        assert_eq!(
            t2, t0,
            "tier2 vs tier0 mismatch on {}.{}",
            entry.module, entry.name
        );
        assert_eq!(out2, out0, "tier2 vs tier0 stdout mismatch");
        if expect_region_calls && tier2::is_native_regions_enabled() {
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
pub fn assert_valid_standalone_wasm(prepared: &tier2::Prepared) {
    use wasmparser::{Parser, Payload, Validator};

    let bytes = prepared.region_wasm_bytes();
    assert!(
        !bytes.is_empty(),
        "expected non-empty standalone region wasm"
    );
    Validator::new()
        .validate_all(bytes)
        .expect("standalone region wasm must validate cleanly");
    let mut mem_count = 0usize;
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
                for mem in reader {
                    let mem = mem.expect("memory item");
                    mem_count += 1;
                    assert!(
                        mem.maximum.is_some_and(|m| m <= 1024),
                        "region arena memory cap must be <= 1024 pages (64 MiB), got {:?}",
                        mem.maximum
                    );
                }
            }
            _ => {}
        }
    }
    assert_eq!(mem_count, 1, "expected exactly one linear memory");
}
