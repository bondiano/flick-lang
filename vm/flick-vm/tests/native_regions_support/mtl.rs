//! Real `examples/mtl` planner (`App.PlanTest`), capability demo (`App.Capabilities`),
//! and MTL laws parity checks on native pure regions vs Reference.

use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::Lit;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::native::{self, BailoutHook};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::session::render_value;

struct FsProjectHost;

impl project::Host for FsProjectHost {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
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

fn lower_mtl_entry(entry: &Name, include_tests: bool) -> Program {
    let workspace = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root");
    let mtl_dir = workspace.join("examples/mtl");
    let mut files = Vec::new();
    collect_fl_files(&mtl_dir.join("src"), &mut files);
    if include_tests {
        collect_fl_files(&mtl_dir.join("test"), &mut files);
    }
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(&FsProjectHost, &mut sources, None, &files);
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
    let live_root = Name::new("Host", "live");
    if include_tests {
        perceus::lower_roots_with_declarations(modules.iter(), decls, &[entry])
            .expect("perceus lower")
    } else {
        perceus::lower_roots_with_declarations(modules.iter(), decls, &[entry, &live_root])
            .expect("perceus lower")
    }
}

#[test]
fn examples_mtl_planner_all_8_cases_execute_in_pure_regions_and_match_reference() {
    let entry = Name::new("App.PlanTest", "tests");
    let program = lower_mtl_entry(&entry, true);

    let mut t0_heap = Heap::new();
    let t0_results = reference::execute_tests_program(
        &mut t0_heap,
        &program,
        &entry,
        None,
        12345,
        20_000_000,
        &[],
    )
    .expect("reference run");
    t0_heap.finish().expect("reference leaked");

    let mut t2_heap = Heap::new();
    let t2_results = native::execute_tests_program_with_host(
        &mut t2_heap,
        &program,
        &entry,
        None,
        12345,
        20_000_000,
        &[],
        HostMode::Deterministic,
    )
    .expect("native prepare")
    .expect("native run");
    t2_heap.finish().expect("native zero leaks");

    assert_eq!(t0_results.len(), 8, "expected all 8 App.PlanTest cases");
    assert_eq!(t2_results.len(), 8);
    for (r0, r2) in t0_results.iter().zip(&t2_results) {
        assert_eq!(r0.name, r2.name);
        assert!(r0.passed, "reference failed on {}", r0.name);
        assert!(r2.passed, "native failed on {}", r2.name);
    }

    let plan_entry = Name::new("App.Plan", "plan");
    let plan_prog = lower_mtl_entry(&plan_entry, false);
    let plan_prep = native::prepare(&plan_prog, &plan_entry).expect("prepare App.Plan.plan");
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    super::native_regions_support::assert_valid_standalone_wasm(&plan_prep);

    let make_plan_args = |heap: &mut Heap| {
        let cfg = heap
            .record(vec![
                ("budget".to_owned(), Value::Float(60.0)),
                ("overhead".to_owned(), Value::Float(0.0)),
            ])
            .expect("alloc config");
        let elems = ["docs", "tests", "lint"]
            .into_iter()
            .map(|item| {
                heap.literal(&Lit::String(item.to_owned()))
                    .expect("alloc str")
            })
            .collect();
        let list = heap.construct("$list", elems).expect("alloc list");
        vec![cfg, list]
    };

    let mut h0 = Heap::new();
    let args0 = make_plan_args(&mut h0);
    let t0_report =
        reference::execute_program_outcome(&mut h0, &plan_prog, &plan_entry, args0, 20_000_000);
    let ProgramOutcome::Returned(val0) = t0_report.outcome else {
        panic!("expected Returned from reference App.Plan.plan");
    };
    let rendered0 = render_value(&h0, &val0).expect("render reference plan");
    h0.drop_value(val0).expect("drop reference plan");
    h0.finish().expect("reference plan zero leaks");

    let mut h2 = Heap::new();
    let args2 = make_plan_args(&mut h2);
    let t2_result = native::execute_prepared_with_counters(
        &mut h2,
        &plan_prep,
        args2,
        20_000_000,
        HostMode::Deterministic,
    );
    let ProgramOutcome::Returned(val2) = t2_result.report.outcome else {
        panic!("expected Returned from native App.Plan.plan");
    };
    let rendered2 = render_value(&h2, &val2).expect("render native plan");
    h2.drop_value(val2).expect("drop native plan");
    h2.finish().expect("native plan zero leaks");
    assert_eq!(rendered2, rendered0);

    if native::is_native_regions_enabled() {
        assert!(
            plan_prep.compiled_regions() > 0,
            "expected App.Plan.plan to compile pure regions"
        );
        assert!(
            t2_result.counters.region_calls > 0,
            "expected App.Plan.plan to run natively, got {:?}",
            t2_result.counters
        );
        assert_eq!(
            t2_result.counters.region_bailouts, 0,
            "App.Plan.plan must complete with 0 bailouts: {:?}",
            t2_result.counters
        );
    }
}

#[test]
fn examples_mtl_capabilities_demo_matches_reference_with_region_calls() {
    let entry = Name::new("App.Capabilities", "main");
    let root = Name::new("Host", "live");
    let program = lower_mtl_entry(&entry, false);

    let mut t0_heap = Heap::new();
    let t0 = reference::execute_rooted_main_program_outcome(
        &mut t0_heap,
        &program,
        &entry,
        &root,
        20_000_000,
    );
    assert!(matches!(t0.outcome, ProgramOutcome::Returned(_)));
    let _ = t0.outcome.release(&mut t0_heap);
    t0_heap.finish().expect("reference leaked");

    let prepared =
        native::prepare_rooted(&program, &entry, &root).expect("prepare App.Capabilities");
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    super::native_regions_support::assert_valid_standalone_wasm(&prepared);

    let mut t2_heap = Heap::new();
    let res = native::execute_prepared_main_with_hook(
        &mut t2_heap,
        &prepared,
        20_000_000,
        HostMode::Deterministic,
        BailoutHook::None,
    );
    assert!(matches!(res.report.outcome, ProgramOutcome::Returned(_)));
    let _ = res.report.outcome.release(&mut t2_heap);
    t2_heap.finish().expect("native zero leaks");

    assert_eq!(res.report.stdout, t0.stdout);
    assert_eq!(
        res.report.stdout,
        "identity ok=5 state=15 log=begin,done\n\
         identity error=negative state=10 log=begin\n\
         eff ok=5 state=15 log=begin,done\n\
         eff error=negative state=10 log=begin\n"
    );
    if native::is_native_regions_enabled() {
        assert!(
            res.counters.region_calls > 0,
            "expected App.Capabilities to run compiled pure regions, got {:?}",
            res.counters
        );
    }

    // Pure `App.Capabilities.identity_run` alone executes strictly in pure regions with 0 bailouts.
    let id_entry = Name::new("App.Capabilities", "identity_run");
    let id_prog = lower_mtl_entry(&id_entry, false);
    let id_prep = native::prepare(&id_prog, &id_entry).expect("prepare identity_run");
    let mut id_heap = Heap::new();
    let id_res = native::execute_prepared_with_counters(
        &mut id_heap,
        &id_prep,
        vec![Value::Float(2.0)],
        20_000_000,
        HostMode::Deterministic,
    );
    assert!(matches!(id_res.report.outcome, ProgramOutcome::Returned(_)));
    let _ = id_res.report.outcome.release(&mut id_heap);
    id_heap.finish().expect("identity_run zero leaks");
    if native::is_native_regions_enabled() {
        assert!(id_res.counters.region_calls > 0);
        assert_eq!(
            id_res.counters.region_bailouts, 0,
            "pure identity_run must have 0 bailouts: {:?}",
            id_res.counters
        );
    }
}
