//! Regression tests for #1836: O(1) cell marshaling, early heavy-boundary abort,
//! and per-region adaptive bailout/work-ratio backoff with zero heap leaks.

#![cfg(not(target_arch = "wasm32"))]

use std::io;
use std::path::{Path, PathBuf};
use std::time::Instant;

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::engine::{self, RunStats};
use flick_vm::reference::{
    Data, Heap, HostMode, ProgramOutcome, Value, execute_rooted_main_program_outcome,
};
use flick_vm::sandbox::SandboxConfig;
use flick_vm::stdlib::ConsoleSink;

struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/BackoffRepro.fl") {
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

fn lower_main(source: &str) -> (Program, Name, Name) {
    let entry = Name::new("BackoffRepro", "main");
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(
        &MemHost(source),
        &mut sources,
        None,
        &[PathBuf::from("/BackoffRepro.fl")],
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
        .expect("lower BackoffRepro");
    (program, entry, root)
}

fn run_reference_main(program: &Program, entry: &Name, root: &Name, fuel: u64) -> String {
    let mut heap = Heap::new();
    let report = execute_rooted_main_program_outcome(&mut heap, program, entry, root, fuel);
    assert!(
        matches!(report.outcome, ProgramOutcome::Returned(_)),
        "reference failed: {:?}",
        report.outcome
    );
    report.outcome.release(&mut heap).expect("release");
    let stats = heap.finish().expect("reference zero heap leaks");
    assert_eq!(stats.allocations, stats.frees);
    report.stdout
}

fn run_engine_main(
    program: &Program,
    entry: &Name,
    root: &Name,
    use_native: bool,
    expected_stdout: &str,
) -> RunStats {
    let sandbox = SandboxConfig::unrestricted();
    let mut heap = Heap::new();
    let mut sink = CaptureSink::default();
    let (report, mut stats) = if use_native {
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
        "engine (native={use_native}) failed: {:?}",
        report.outcome
    );
    report.outcome.release(&mut heap).expect("release");
    heap.finish().expect("engine zero heap leaks");
    stats.refresh_heap(heap.stats());
    assert_eq!(sink.stdout, expected_stdout);
    assert!(sink.stderr.is_empty());
    assert_eq!(stats.allocations, stats.frees);
    stats
}

#[test]
fn list_get_sweep_backs_off_with_bounded_bailouts_and_zero_leaks() {
    let make_src = |n: usize, iters: usize, via_helper: bool| -> String {
        let body = if via_helper {
            format!(
                r"
lookup : Int -> List Int -> Int
let lookup i xs =
  match List.get i xs with
  | Some v -> v
  | None -> 0

main : Unit ->{{Host.Console}} Unit
let main () =
  let xs = List.range 0 {n}
  let mut i = 0
  let mut acc = 0
  while i < {iters} do
    acc = acc + lookup (i * 7919 % {n}) xs
    i = i + 1
  Platform.stdout_line (show acc)
"
            )
        } else {
            format!(
                r"
main : Unit ->{{Host.Console}} Unit
let main () =
  let xs = List.range 0 {n}
  let mut i = 0
  let mut acc = 0
  while i < {iters} do
    match List.get (i * 7919 % {n}) xs with
    | Some v -> acc = acc + v
    | None -> ()
    i = i + 1
  Platform.stdout_line (show acc)
"
            )
        };
        format!(
            "module BackoffRepro exposing (main)\nimport Host\nimport List\nimport Platform\n{body}"
        )
    };

    for n in [100, 500, 1_000, 2_000, 10_000] {
        for via_helper in [false, true] {
            let (p_short, e1, r1) = lower_main(&make_src(n, 13_000, via_helper));
            let (p_long, e2, r2) = lower_main(&make_src(n, 20_000, via_helper));
            let want_short = run_reference_main(&p_short, &e1, &r1, 50_000_000);
            let want_long = run_reference_main(&p_long, &e2, &r2, 50_000_000);

            let _ = run_engine_main(&p_short, &e1, &r1, false, &want_short);
            let s_short = run_engine_main(&p_short, &e1, &r1, true, &want_short);
            let _ = run_engine_main(&p_long, &e2, &r2, false, &want_long);
            let s_long = run_engine_main(&p_long, &e2, &r2, true, &want_long);

            if native::is_native_regions_enabled() {
                assert!(
                    s_short.region_bailouts <= 64,
                    "n={n} helper={via_helper}: bailouts not bounded: {s_short:?}"
                );
                assert_eq!(
                    s_short.region_bailouts, s_long.region_bailouts,
                    "n={n} helper={via_helper}: bailouts scaled with iterations ({} vs {})",
                    s_short.region_bailouts, s_long.region_bailouts
                );
                assert_eq!(
                    s_short.region_calls, s_long.region_calls,
                    "n={n} helper={via_helper}: region_calls scaled after backoff ({} vs {})",
                    s_short.region_calls, s_long.region_calls
                );
            }
        }
    }
}

#[test]
fn aoc2024_d09_bump_sift_backs_off_with_bounded_bailouts_and_zero_leaks() {
    let make_src = |n: usize| -> String {
        format!(
            r"
module BackoffRepro exposing (main)

import Host
import List
import Platform
import Ref

read : List (Ref Int) -> Int ->{{State}} Int
let read cells i =
  match List.get i cells with
  | Some c -> Ref.get c
  | None -> 0

write : List (Ref Int) -> Int -> Int ->{{State}} Unit
let write cells i v =
  match List.get i cells with
  | Some c -> Ref.set c v
  | None -> ()

bump : List (Ref Int) -> Int -> Int ->{{State}} Int
let bump cells n size =
  let mut k = 0
  let mut total = 0
  while k < n do
    let mut j = 0
    let mut moving = true
    while moving do
      let c = 2 * j + 1
      if c >= size then
        moving = false
      else {{
        write cells j (read cells c + 1)
        j = c
      }}
    total = total + read cells 0
    k = k + 1
  total

main : Unit ->{{State, Alloc, Host.Console}} Unit
let main () =
  let cells = List.map_effect (fun _ -> Ref.make 0) (List.range 0 4096)
  Platform.stdout_line (show (bump cells {n} 4096))
"
        )
    };

    let (prog_short, e1, r1) = lower_main(&make_src(50));
    let (prog_long, e2, r2) = lower_main(&make_src(150));
    let expected_short = run_reference_main(&prog_short, &e1, &r1, 50_000_000);
    let expected_long = run_reference_main(&prog_long, &e2, &r2, 50_000_000);

    let _ = run_engine_main(&prog_short, &e1, &r1, false, &expected_short);
    let stats_short = run_engine_main(&prog_short, &e1, &r1, true, &expected_short);
    let _ = run_engine_main(&prog_long, &e2, &r2, false, &expected_long);
    let stats_long = run_engine_main(&prog_long, &e2, &r2, true, &expected_long);

    if native::is_native_regions_enabled() {
        assert!(
            stats_short.region_bailouts <= 64,
            "bump bailouts not bounded: {stats_short:?}"
        );
        assert_eq!(
            stats_short.region_bailouts, stats_long.region_bailouts,
            "bump bailouts scaled with iterations ({} vs {})",
            stats_short.region_bailouts, stats_long.region_bailouts
        );
        assert_eq!(
            stats_short.region_calls, stats_long.region_calls,
            "bump region_calls scaled after backoff ({} vs {})",
            stats_short.region_calls, stats_long.region_calls
        );
    }
}

#[test]
fn aoc2024_d22_bump_all_backs_off_with_bounded_bailouts() {
    let make_src = |n: usize| -> String {
        format!(
            r"
module BackoffRepro exposing (main)

import Host
import List
import Platform
import Ref

bump_all : List (Ref Int) -> Int ->{{State}} Int
let bump_all cells n =
  let mut i = 0
  while i < 2000 do
    match List.get (i * 7919 % n) cells with
    | Some c -> Ref.set c (Ref.get c + 1)
    | None -> ()
    i = i + 1
  match List.get 0 cells with
  | Some c -> Ref.get c
  | None -> 0

main : Unit ->{{State, Alloc, Host.Console}} Unit
let main () =
  let cells = List.map_effect (fun _ -> Ref.make 0) (List.repeat {n} 0)
  Platform.stdout_line (show (bump_all cells {n}))
"
        )
    };

    for n in [16_000, 32_000, 64_000, 128_000] {
        let (prog, entry, root) = lower_main(&make_src(n));
        let mut off_heap = Heap::new();
        let mut off_sink = CaptureSink::default();
        let (off_report, _) = engine::execute_sandboxed_main_program_outcome_with_sink_measured(
            &mut off_heap,
            &prog,
            &entry,
            Some(&root),
            HostMode::Deterministic,
            Vec::new(),
            &mut off_sink,
            &SandboxConfig::unrestricted(),
        )
        .expect("engine off");
        off_report.outcome.release(&mut off_heap).expect("release");
        off_heap.finish().expect("engine off zero leaks");
        if n == 16_000 {
            let want = run_reference_main(&prog, &entry, &root, 50_000_000);
            assert_eq!(off_sink.stdout, want);
        }
        let stats = run_engine_main(&prog, &entry, &root, true, &off_sink.stdout);
        if native::is_native_regions_enabled() {
            assert!(
                stats.region_bailouts <= 40,
                "bump_all n={n}: bailouts not bounded: {stats:?}"
            );
            assert!(
                stats.region_calls <= 50,
                "bump_all n={n}: region_calls not bounded: {stats:?}"
            );
        }
    }
}

#[test]
fn marshal_16k_cells_uses_o1_dedup_with_zero_leaks() {
    // Exercise actual O(1) cell deduplication in `marshal_reg` at 16,384 cells
    // by forcing execution past the early node budget with `ForceWasmGuard`.
    let cell_src = r"
module BackoffRepro exposing (touch)
import List
import Ref

touch : List (Ref Int) -> Int
let touch cells = List.length cells
";
    let entry = Name::new("BackoffRepro", "touch");
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(
        &MemHost(cell_src),
        &mut sources,
        None,
        &[PathBuf::from("/BackoffRepro.fl")],
    );
    assert!(diags.iter().all(|d| d.severity != Severity::Error));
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
    let prog =
        perceus::lower_roots_with_declarations(modules.iter(), decls, &[&entry]).expect("lower");
    let prep = native::prepare(&prog, &entry).expect("prepare");

    let mut heap = Heap::new();
    let mut cells = Vec::with_capacity(16_384);
    for i in 0..8_192 {
        let c = heap.allocate(Data::Cell {
            execution: 0,
            contents: Some(Value::Int(i)),
        });
        let dup = heap.dup(&c).expect("dup cell");
        cells.push(c);
        cells.push(dup);
    }
    let list = heap.construct("$list", cells).expect("list");
    let started = Instant::now();
    let res = native::execute_prepared_with_region_hook(
        &mut heap,
        &prep,
        vec![list],
        1_000_000,
        HostMode::Deterministic,
        RegionBailoutHook::ForceWasmGuard,
    );
    let elapsed = started.elapsed();
    let ProgramOutcome::Returned(Value::Int(len)) = res.report.outcome else {
        let _ = res.report.outcome.release(&mut heap);
        panic!("expected Int outcome");
    };
    assert_eq!(len, 16_384);
    heap.finish().expect("zero leaks after 16k cell marshal");
    assert!(
        elapsed.as_secs_f64() < 2.0,
        "marshaling 16,384 cells took unexpectedly long ({elapsed:?}), suspect O(n^2)"
    );
}

#[test]
fn alternating_guard_rate_and_medium_boundary_ratio_back_off() {
    // 1. Alternating 50% Guard bailout rate: never hits 3 consecutive bailouts,
    //    so rate backoff (`calls >= 8 && bailouts * 2 >= calls`) must disable it.
    let alt_src = r"
module BackoffRepro exposing (main)

import Host
import Platform
import Ref

maybe_read : Ref Int -> Int ->{State} Int
let maybe_read = (if _2 == 0 then 0 else Ref.get _1)

main : Unit ->{State, Alloc, Host.Console} Unit
let main () =
  let c = Ref.make 7
  let mut i = 0
  let mut total = 0
  while i < 1000 do
    total = total + maybe_read c (i % 2)
    i = i + 1
  Platform.stdout_line (show total)
";
    let (p_alt, e_alt, r_alt) = lower_main(alt_src);
    let want_alt = run_reference_main(&p_alt, &e_alt, &r_alt, 5_000_000);
    let s_alt = run_engine_main(&p_alt, &e_alt, &r_alt, true, &want_alt);
    if native::is_native_regions_enabled() {
        assert!(
            s_alt.region_calls <= 32,
            "50% bailout rate did not back off: {s_alt:?}"
        );
        assert!(
            s_alt.region_bailouts <= 16,
            "50% bailout rate bailouts not bounded: {s_alt:?}"
        );
    }

    // 2. Medium list (40 elements <= HEAVY_BOUNDARY_NODES=64) doing O(1) work (`List.get`)
    //    triggers the work-to-boundary-copy ratio check after 4 calls, so `pick` backs off
    //    and any inner tiny leaf backs off at `MIN_CALLS_FOR_TINY_WORK` (zero scaling past 13k).
    let med_src = |iters: usize| -> String {
        format!(
            r"
module BackoffRepro exposing (main)

import Host
import List
import Platform

pick : Int -> List Int -> Int
let pick i xs =
  match List.get i xs with
  | Some v -> v
  | None -> 0

main : Unit ->{{Host.Console}} Unit
let main () =
  let xs = List.range 0 40
  let mut i = 0
  let mut total = 0
  while i < {iters} do
    total = total + pick (i % 40) xs
    i = i + 1
  Platform.stdout_line (show total)
"
        )
    };
    let (p_med1, e_med1, r_med1) = lower_main(&med_src(13_000));
    let (p_med2, e_med2, r_med2) = lower_main(&med_src(20_000));
    let want_med1 = run_reference_main(&p_med1, &e_med1, &r_med1, 5_000_000);
    let want_med2 = run_reference_main(&p_med2, &e_med2, &r_med2, 5_000_000);
    let s_med1 = run_engine_main(&p_med1, &e_med1, &r_med1, true, &want_med1);
    let s_med2 = run_engine_main(&p_med2, &e_med2, &r_med2, true, &want_med2);
    if native::is_native_regions_enabled() {
        assert_eq!(
            s_med1.region_calls, s_med2.region_calls,
            "medium boundary low-work loop kept entering regions ({} vs {})",
            s_med1.region_calls, s_med2.region_calls
        );
    }
}
