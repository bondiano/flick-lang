//! Shared compilation, execution, and counter-comparison helpers for `#981`
//! Tier-1 preparation optimization benchmarks and guard fallback tests.

pub mod commit2;
pub mod commit3;
pub mod commit4;
pub mod commit5;
pub mod commit6;

use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::session::render_value;
use flick_vm::tier0::{self, Heap, HostMode, ProgramOutcome, Stats, Value};
use flick_vm::tier1::{
    self, PrepareOpts, Prepared, Tier1Metrics, execute_prepared_outcome_measured,
    execute_prepared_outcome_with_guard_fail,
};

struct VirtualProjectHost {
    extra: Vec<(PathBuf, Vec<u8>)>,
}

impl project::Host for VirtualProjectHost {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if let Some((_, bytes)) = self.extra.iter().find(|(ep, _)| ep == p) {
            return Ok(bytes.clone());
        }
        fs::read(p)
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(&["std", "cli"])
    }
}

fn collect_fl_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<_> = fs::read_dir(dir)
        .expect("read dir")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_fl_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("fl") {
            out.push(path);
        }
    }
}

/// Compiles `examples/mtl/src` together with an optional synthetic benchmark
/// module `bench_src` and lowers `roots` through Perceus to memory IR.
pub fn lower_mtl_with_bench(bench_src: Option<(&str, &str)>, roots: &[&Name]) -> Program {
    let workspace = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root");
    let mtl_dir = workspace.join("examples/mtl");
    let mut files = Vec::new();
    collect_fl_files(&mtl_dir.join("src"), &mut files);
    let mut extra = Vec::new();
    if let Some((filename, src)) = bench_src {
        let virtual_path = mtl_dir.join("src").join(filename);
        extra.push((virtual_path.clone(), src.as_bytes().to_vec()));
        files.push(virtual_path);
    }
    let host = VirtualProjectHost { extra };
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(&host, &mut sources, None, &files);
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "examples/mtl compile failed: {diags:?}"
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
    perceus::lower_roots_with_declarations(modules.iter(), decls, roots).expect("perceus lower")
}

/// Compiles standalone Flick source `src` with stdlib builtins and lowers `roots`.
pub fn lower_standalone(src: &str, roots: &[&Name]) -> Program {
    let virtual_path = PathBuf::from("/virtual/Bench.fl");
    let host = VirtualProjectHost {
        extra: vec![(virtual_path.clone(), src.as_bytes().to_vec())],
    };
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(&host, &mut sources, None, &[virtual_path]);
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "standalone compile failed: {diags:?}"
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
    perceus::lower_roots_with_declarations(modules.iter(), decls, roots).expect("perceus lower")
}

/// Runs `program` on Tier 0 and returns the rendered return value, asserting zero leaks.
pub fn run_tier0_rendered(program: &Program, entry: &Name, args: Vec<Value>, fuel: u64) -> String {
    let mut heap = Heap::new();
    let report = tier0::execute_program_outcome(&mut heap, program, entry, args, fuel);
    let ProgramOutcome::Returned(val) = report.outcome else {
        panic!("expected Tier 0 Returned, got {:?}", report.outcome);
    };
    let rendered = render_value(&heap, &val).expect("render Tier 0 value");
    heap.drop_value(val).expect("drop Tier 0 return");
    heap.finish().expect("Tier 0 zero heap leaks");
    rendered
}

/// Runs a prepared Tier-1 image with counters and returns `(rendered, heap_stats, tier1_metrics)`,
/// asserting zero heap leaks.
pub fn run_tier1_measured(
    prepared: &Prepared,
    make_args: impl FnOnce(&mut Heap) -> Vec<Value>,
    fuel: u64,
) -> (String, Stats, Tier1Metrics) {
    let mut heap = Heap::new();
    let args = make_args(&mut heap);
    let (report, metrics) =
        execute_prepared_outcome_measured(&mut heap, prepared, args, fuel, HostMode::Deterministic);
    let ProgramOutcome::Returned(val) = report.outcome else {
        panic!("expected Tier 1 Returned, got {:?}", report.outcome);
    };
    let rendered = render_value(&heap, &val).expect("render Tier 1 value");
    heap.drop_value(val).expect("drop Tier 1 return");
    let stats = heap.stats();
    heap.finish().expect("Tier 1 zero heap leaks");
    (rendered, stats, metrics)
}

/// Runs a prepared Tier-1 image with all fast-path guards forced to miss,
/// returning `(rendered, heap_stats, tier1_metrics)` and asserting zero leaks.
pub fn run_tier1_guard_fail(
    prepared: &Prepared,
    make_args: impl FnOnce(&mut Heap) -> Vec<Value>,
    fuel: u64,
) -> (String, Stats, Tier1Metrics) {
    let mut heap = Heap::new();
    let args = make_args(&mut heap);
    let (report, metrics) = execute_prepared_outcome_with_guard_fail(
        &mut heap,
        prepared,
        args,
        fuel,
        HostMode::Deterministic,
    );
    let ProgramOutcome::Returned(val) = report.outcome else {
        panic!(
            "expected Tier 1 guard-fail Returned, got {:?}",
            report.outcome
        );
    };
    let rendered = render_value(&heap, &val).expect("render Tier 1 fallback value");
    heap.drop_value(val).expect("drop Tier 1 fallback return");
    let stats = heap.stats();
    heap.finish().expect("Tier 1 guard-fail zero heap leaks");
    (rendered, stats, metrics)
}

pub fn prepare_ab(
    program: &Program,
    entry: &Name,
    before: PrepareOpts,
    after: PrepareOpts,
) -> (Prepared, Prepared) {
    let p_before = tier1::prepare_with_opts(program, entry, None, before).expect("prepare before");
    let p_after = tier1::prepare_with_opts(program, entry, None, after).expect("prepare after");
    (p_before, p_after)
}
