//! Regression, stability, parity, and unwinding tests for native VM
//! `List.sort`, `List.sort_by`, and `List.sort_with` (#1837).

#![cfg(not(target_arch = "wasm32"))]

use std::io;
use std::path::{Path, PathBuf};
use std::time::Instant;

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::project::TargetOverride;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::native;
use flick_vm::engine::{self, RunStats};
use flick_vm::reference::{
    Error, Heap, HostMode, LimitKind, ProgramOutcome, execute_rooted_main_program_outcome,
};
use flick_vm::sandbox::SandboxConfig;
use flick_vm::stdlib::ConsoleSink;

struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/ListSortNative.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }
}

#[derive(Debug, Default)]
struct CaptureSink {
    stdout: String,
    stderr: String,
}

impl ConsoleSink for CaptureSink {
    fn write_stdout(&mut self, text: &str) {
        self.stdout.push_str(text);
    }

    fn write_stderr(&mut self, text: &str) {
        self.stderr.push_str(text);
    }
}

fn lower_program(
    source: &str,
    module_name: &str,
    entry_name: &str,
    no_native_overrides: bool,
) -> (Program, Name, Name) {
    let entry = Name::new(module_name, entry_name);
    let mut sources = SourceMap::default();
    let target = if no_native_overrides {
        Some(TargetOverride {
            disable_native_overrides: true,
            ..TargetOverride::default()
        })
    } else {
        None
    };
    let (diags, comp, _) = project::compile_for(
        &MemHost(source),
        &mut sources,
        None,
        &[PathBuf::from("/ListSortNative.fl")],
        None,
        target.as_ref(),
        None,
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
    let root = Name::new("Host", "live");
    let program = perceus::lower_roots_with_declarations(modules.iter(), decls, &[&entry, &root])
        .expect("lower ListSortNative");
    (program, entry, root)
}

fn run_reference(program: &Program, entry: &Name, root: &Name, fuel: u64, expected_stdout: &str) {
    let mut heap = Heap::new();
    let report = execute_rooted_main_program_outcome(&mut heap, program, entry, root, fuel);
    assert!(
        matches!(report.outcome, ProgramOutcome::Returned(_)),
        "reference unexpected outcome: {:?}",
        report.outcome
    );
    assert_eq!(report.stdout, expected_stdout);
    report.outcome.release(&mut heap).expect("release outcome");
    let stats = heap.finish().expect("reference zero heap leaks");
    assert_eq!(stats.allocations, stats.frees);
}

fn run_engine_measured(
    program: &Program,
    entry: &Name,
    root: &Name,
    use_native: bool,
    expected_stdout: &str,
) -> RunStats {
    let sandbox = SandboxConfig::unrestricted();
    let mut heap = Heap::new();
    let mut sink = CaptureSink::default();
    let (report, stats) = if use_native {
        native::execute_sandboxed_main_program_outcome_with_sink_measured(
            &mut heap,
            program,
            entry,
            Some(root),
            HostMode::Deterministic,
            Vec::new(),
            &mut sink,
            &sandbox,
        )
        .expect("native measured")
    } else {
        engine::execute_sandboxed_main_program_outcome_with_sink_measured(
            &mut heap,
            program,
            entry,
            Some(root),
            HostMode::Deterministic,
            Vec::new(),
            &mut sink,
            &sandbox,
        )
        .expect("engine measured")
    };
    assert!(
        matches!(report.outcome, ProgramOutcome::Returned(_)),
        "engine (native={use_native}) unexpected outcome: {:?}",
        report.outcome
    );
    assert_eq!(sink.stdout, expected_stdout);
    report.outcome.release(&mut heap).expect("release outcome");
    let heap_stats = heap.finish().expect("engine zero heap leaks");
    assert_eq!(heap_stats.allocations, heap_stats.frees);
    stats
}

#[test]
fn sort_sort_by_and_sort_with_parity_and_stability_across_all_tiers() {
    let source = r#"
module App.Main exposing (main)

import Host
import List
import Platform

type alias Item = { id : Int; key : Int; label : String }

check_tie_order : Int -> Int -> List Item -> Bool
let rec check_tie_order prev_key prev_id items =
  match items with
  | [] -> true
  | [x, ...rest] ->
    if x.key < prev_key then false
    else if x.key == prev_key && x.id <= prev_id then false
    else check_tie_order x.key x.id rest

main : Unit ->{Host.Console} Unit
let main () =
  let empty_ints : List Int = []
  let e0 = List.sort empty_ints
  let big = List.initialize 200 (fun i -> { id = i; key = (i * 17) % 13; label = "x" })
  let slice1 = List.slice 150 151 big |> List.sort_by (fun a b -> compare a.key b.key)
  let prims = List.sort [5, -1, 3, 3, 0, -9, 2]
  let strs = List.sort ["delta", "alpha", "charlie", "alpha", "bravo"]
  let bigs = List.sort [100n, -5n, 42n, 0n, 42n]
  let recs = List.initialize 40 (fun i -> { id = i; key = (i * 7 + 3) % 5; label = "r" ++ show i })
  let by_key = List.sort_by (fun a b -> compare a.key b.key) recs
  let with_key = List.sort_with .key recs
  let same_len = List.length by_key == 40 && List.length with_key == 40
  let stable1 = check_tie_order (-1) (-1) by_key
  let stable2 = check_tie_order (-1) (-1) with_key
  Platform.stdout_line (show (List.length e0))
  Platform.stdout_line (show (List.length slice1))
  Platform.stdout_line (show prims)
  Platform.stdout_line (show strs)
  Platform.stdout_line (show bigs)
  Platform.stdout_line (show same_len ++ "|" ++ show stable1 ++ "|" ++ show stable2)
  Platform.stdout_line (show (by_key == with_key))
"#;
    let expected = "\
0
1
[-9, -1, 0, 2, 3, 3, 5]
[\"alpha\", \"alpha\", \"bravo\", \"charlie\", \"delta\"]
[-5n, 0n, 42n, 42n, 100n]
true|true|true
true
";
    let (program_native, entry, root) = lower_program(source, "App.Main", "main", false);
    run_reference(&program_native, &entry, &root, 10_000_000, expected);
    run_engine_measured(&program_native, &entry, &root, false, expected);
    run_engine_measured(&program_native, &entry, &root, true, expected);

    // Pure Flick fallback via `--no-native-overrides` must produce the exact same output.
    let (program_fallback, entry_fb, root_fb) = lower_program(source, "App.Main", "main", true);
    run_engine_measured(&program_fallback, &entry_fb, &root_fb, false, expected);
}

fn make_row_sort_source(n: usize) -> String {
    format!(
        r#"
module App.Main exposing (main)

import Host
import List
import Platform

type alias Row = {{ key : Int; seq : Int; tag : String }}

check_stable : Int -> Int -> Int -> List Row -> Bool
let rec check_stable prev_k prev_s count xs =
  match xs with
  | [] -> count == {n}
  | [r, ...rest] ->
    if r.key < prev_k then false
    else if r.key == prev_k && r.seq <= prev_s then false
    else check_stable r.key r.seq (count + 1) rest

main : Unit ->{{Host.Console}} Unit
let main () =
  let xs = List.initialize {n} (fun i ->
    {{ key = (i * 1103515245 + 12345) % 997; seq = i; tag = "row" }}
  )
  let sorted = List.sort_by (fun a b -> compare a.key b.key) xs
  Platform.stdout_line (show (check_stable (-1000000) (-1) 0 sorted))
"#
    )
}

#[test]
fn sort_2000_records_under_budget_with_zero_leaks() {
    let (p_2k, entry, root) =
        lower_program(&make_row_sort_source(2_000), "App.Main", "main", false);
    run_reference(&p_2k, &entry, &root, 50_000_000, "true\n");

    let bench_src = r#"
module App.Main exposing (main)
import Clock
import Host
import List
import Platform
type alias Row = { key : Int; seq : Int; tag : String }
main : Unit ->{Host.Clock, Host.Console} Unit
let main () =
  let xs = List.initialize 2000 (fun i -> { key = (i * 1103515245 + 12345) % 997; seq = i; tag = "row" })
  let t0 = Clock.monotonic_time_nanos ()
  let ys = List.sort_by (fun a b -> compare a.key b.key) xs
  let t1 = Clock.monotonic_time_nanos ()
  let head_key = match ys with | [] -> -1 | [h, ..._] -> h.key
  Platform.stdout_line (show (List.length ys) ++ ":" ++ show head_key ++ ":" ++ show (t1 - t0))
"#;
    let (p_b, b_entry, b_root) = lower_program(bench_src, "App.Main", "main", false);
    let prep_b = engine::prepare_with_opts(
        &p_b,
        &b_entry,
        Some(&b_root),
        engine::PrepareOpts::default(),
    )
    .expect("prepare 2k sort bench");
    let mut heap_b = Heap::new();
    let rep_b = engine::execute_prepared_main_outcome_with_host(
        &mut heap_b,
        &prep_b,
        100_000_000,
        HostMode::LiveOs,
    );
    assert!(
        matches!(rep_b.outcome, ProgramOutcome::Returned(_)),
        "2k sort bench failed: {:?}",
        rep_b.outcome
    );
    let parts: Vec<&str> = rep_b.stdout.trim().split(':').collect();
    assert_eq!(parts.len(), 3, "unexpected bench output: {}", rep_b.stdout);
    assert_eq!(parts[0], "2000");
    assert_eq!(parts[1], "-996");
    let sort_ns: u64 = parts[2]
        .trim_end_matches('n')
        .parse()
        .expect("sort duration ns");
    let _ = sort_ns;
    rep_b
        .outcome
        .release(&mut heap_b)
        .expect("release bench outcome");
    let heap_b_stats = heap_b.finish().expect("2k sort bench zero leaks");
    assert_eq!(heap_b_stats.allocations, heap_b_stats.frees);
    #[cfg(not(debug_assertions))]
    assert!(
        sort_ns < 10_000_000,
        "2k record sort on Tier 1 exceeded 10ms release budget: {sort_ns} ns"
    );

    let prepared_2k =
        engine::prepare_with_opts(&p_2k, &entry, Some(&root), engine::PrepareOpts::default())
            .expect("prepare 2k sort");
    let mut heap_2k = Heap::new();
    let (report_2k, metrics_2k) = engine::execute_prepared_main_outcome_measured(
        &mut heap_2k,
        &prepared_2k,
        100_000_000,
        HostMode::Deterministic,
    );
    assert!(
        matches!(report_2k.outcome, ProgramOutcome::Returned(_)),
        "engine prepared 2k unexpected outcome: {:?}",
        report_2k.outcome
    );
    assert_eq!(report_2k.stdout, "true\n");
    report_2k
        .outcome
        .release(&mut heap_2k)
        .expect("release 2k outcome");
    let heap_stats_2k = heap_2k.finish().expect("engine prepared 2k zero leaks");
    assert_eq!(heap_stats_2k.allocations, heap_stats_2k.frees);
    // Old Flick-fallback dispatched 11.77M instructions for 2k records. Native VM must be tiny.
    assert!(
        metrics_2k.dispatches < 1_000_000,
        "2k sort dispatched too many instructions: {}",
        metrics_2k.dispatches
    );
    run_engine_measured(&p_2k, &entry, &root, true, "true\n");
}

#[test]
fn sort_100k_records_stable_with_zero_leaks() {
    let (p_100k, entry_100k, root_100k) =
        lower_program(&make_row_sort_source(100_000), "App.Main", "main", false);
    let t_100k = Instant::now();
    let stats_100k = run_engine_measured(&p_100k, &entry_100k, &root_100k, false, "true\n");
    let elapsed_100k = t_100k.elapsed();
    #[cfg(not(debug_assertions))]
    assert!(
        elapsed_100k.as_secs_f64() < 2.0,
        "100k record sort exceeded 2s release budget: {elapsed_100k:?}"
    );
    #[cfg(debug_assertions)]
    assert!(
        elapsed_100k.as_secs_f64() < 30.0,
        "100k record sort exceeded 30s debug budget: {elapsed_100k:?}"
    );
    assert!(stats_100k.instructions_dispatched < 40_000_000);
    run_engine_measured(&p_100k, &entry_100k, &root_100k, true, "true\n");
}

#[test]
fn defect_inside_comparator_and_fuel_prefixes_unwind_with_zero_leaks() {
    let source = r#"
module App.Main exposing (main)

import Effect
import Host
import Int
import List
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  let res = Effect.catch_defect ("caught:" ++) (task {
    let sorted = List.sort_by (fun a b ->
      if a == 5 || b == 5 then
        let _ = Int.unsafe_div 1 0
        EQ
      else compare a b
    ) [9, 3, 5, 1, 7]
    show sorted
  })
  let ok = List.sort_by (fun (k, _) (k2, _) -> compare k k2) [(2, "a"), (1, "b"), (2, "c"), (1, "d")]
  Platform.stdout_line (res ++ "|" ++ show ok)
"#;
    let expected = "caught:Int.unsafe_div: division by zero|[(1, \"b\"), (1, \"d\"), (2, \"a\"), (2, \"c\")]\n";
    let (program, entry, root) = lower_program(source, "App.Main", "main", false);
    run_reference(&program, &entry, &root, 5_000_000, expected);
    run_engine_measured(&program, &entry, &root, false, expected);
    run_engine_measured(&program, &entry, &root, true, expected);

    // Exhaustive fuel-prefix zero-leak sweep across comparator execution.
    for prefix in [0u64, 5, 25, 100, 250, 500, 1_000, 2_000] {
        let mut h_ref = Heap::new();
        let r_ref =
            execute_rooted_main_program_outcome(&mut h_ref, &program, &entry, &root, prefix);
        assert!(matches!(
            r_ref.outcome,
            ProgramOutcome::Returned(_) | ProgramOutcome::Fault(Error::OutOfFuel)
        ));
        r_ref
            .outcome
            .release(&mut h_ref)
            .expect("release ref prefix");
        assert_eq!(h_ref.finish().expect("ref zero leaks").live_objects, 0);

        let mut h_eng = Heap::new();
        let mut sink = CaptureSink::default();
        let mut sandbox = SandboxConfig::unrestricted();
        sandbox.limits.fuel = Some(prefix);
        let r_eng = engine::execute_sandboxed_main_program_outcome_with_sink(
            &mut h_eng,
            &program,
            &entry,
            Some(&root),
            HostMode::Deterministic,
            Vec::new(),
            &mut sink,
            &sandbox,
        )
        .expect("engine prefix");
        assert!(
            matches!(
                r_eng.outcome,
                ProgramOutcome::Returned(_)
                    | ProgramOutcome::Fault(
                        Error::OutOfFuel | Error::LimitExceeded(LimitKind::Fuel)
                    )
            ),
            "unexpected sandbox outcome: {:?}",
            r_eng.outcome
        );
        r_eng
            .outcome
            .release(&mut h_eng)
            .expect("release eng prefix");
        assert_eq!(h_eng.finish().expect("eng zero leaks").live_objects, 0);
    }
}
