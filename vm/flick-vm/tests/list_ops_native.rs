//! Differential parity, immutability, early-exit, Tier 1 per-element counter,
//! O(1) amortized append (`grow`), and `aoc2024-d09` tests for native VM list
//! operations (#1844).

#![cfg(not(target_arch = "wasm32"))]

#[path = "list_ops_support/captures.rs"]
mod captures;
#[path = "list_ops_support/d09.rs"]
mod d09;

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
use flick_vm::engine::{self, EngineMetrics, RunStats};
use flick_vm::reference::{
    Error, Heap, HostMode, LimitKind, ProgramOutcome, execute_rooted_main_program_outcome,
};
use flick_vm::sandbox::SandboxConfig;
use flick_vm::stdlib::ConsoleSink;

struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/ListOpsNative.fl") {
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
        &[PathBuf::from("/ListOpsNative.fl")],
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
        .expect("lower ListOpsNative");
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
fn all_list_ops_and_slice_immutability_match_across_tiers_and_fallback() {
    let source = r#"
module App.Main exposing (main)

import Host
import Int
import List
import Platform

exercise_pure : List Int -> String
let exercise_pure base =
  let empty_i : List Int = []

  // non-callback primitives & shared slice immutability
  let s_take = List.take 2 base
  let s_drop = List.drop 1 base
  let s_slice = List.slice 1 3 base
  let s_slice_neg = List.slice (-3) (-1) base
  let s_tr = List.take_right 2 base
  let s_dr = List.drop_right 1 base
  let appended = s_take ++ [99]
  let set_slice = List.set 0 777 s_take
  let set_base = List.set 2 888 base
  let set_oob = List.set 99 0 base
  let set_neg = List.set (-1) 0 base
  let rep = List.repeat 3 "k"
  let rep0 = List.repeat (-2) "k"
  let rng = List.range 3 7
  let rng0 = List.range 5 2
  let rev = List.reverse s_drop
  let flat_concat = List.concat [[1, 2], [], [3, 4]]
  let zipped = List.zip [1, 2, 3] ["a", "b"]
  let (uz_a, uz_b) = List.unzip zipped

  // callback ops (exact order, right-fold order, empty inputs, early exit)
  let wrap_l = fun acc x -> "(" ++ acc ++ "," ++ x ++ ")"
  let wrap_r = fun x acc -> "(" ++ x ++ "," ++ acc ++ ")"
  let fm_fn = fun x -> if x % 2 == 0 then Some (x * 10) else None
  let pm_fn = (if _1 == 2 then [] else [_1, _1 * 10])
  let poison_find = (if _1 == 99 then Int.unsafe_div 1 0 == 0 else _1 == 20)
  let poison_all = (if _1 == 99 then Int.unsafe_div 1 0 == 0 else _1 > 0)
  let mi = List.map_indexed (_1 * 10 + _2) [5, 6, 7]
  let mi0 = List.map_indexed (+) empty_i
  let flt = List.filter (_ % 2 == 0) [1, 2, 3, 4, 5, 6]
  let fm = List.filter_map fm_fn [1, 2, 3, 4]
  let fl = List.fold_left wrap_l "Z" ["a", "b", "c"]
  let fr = List.fold_right wrap_r "Z" ["a", "b", "c"]
  let fr0 = List.fold_right (fun _ acc -> acc + 1) 42 empty_i
  let pm = List.flat_map pm_fn [1, 2, 3]
  let pm_slice = List.flat_map (List.take 2 [_1, _1 * 10, _1 * 100]) [1, 2]
  let (yes, no) = List.partition (> 25) base

  // early exit must never reach poison elements after the first match/mismatch
  let fnd = List.find poison_find [10, 20, 99]
  let fnd_miss = List.find (== 5) [1, 2, 3]
  let fi = List.find_index poison_find [10, 20, 99]
  let any_hit = List.any poison_find [10, 20, 99]
  let all_miss = List.all poison_all [1, -1, 99]
  let any0 = List.any (> 0) empty_i
  let all0 = List.all (> 0) empty_i

  show base ++ "|" ++ show s_take ++ "|" ++ show appended ++ "|" ++ show set_slice ++ "|" ++ show set_base
    ++ "\n" ++ show (set_oob == base) ++ "|" ++ show (set_neg == base) ++ "|" ++ show s_drop ++ "|" ++ show s_slice ++ "|" ++ show s_slice_neg ++ "|" ++ show s_tr ++ "|" ++ show s_dr
    ++ "\n" ++ show rep ++ "|" ++ show rep0 ++ "|" ++ show rng ++ "|" ++ show rng0 ++ "|" ++ show rev ++ "|" ++ show flat_concat
    ++ "\n" ++ show zipped ++ "|" ++ show uz_a ++ "|" ++ show uz_b
    ++ "\n" ++ show mi ++ "|" ++ show mi0 ++ "|" ++ show flt ++ "|" ++ show fm ++ "|" ++ fl ++ "|" ++ fr ++ "|" ++ show fr0
    ++ "\n" ++ show pm ++ "|" ++ show pm_slice ++ "|" ++ show yes ++ "|" ++ show no
    ++ "\n" ++ show fnd ++ "|" ++ show fnd_miss ++ "|" ++ show fi ++ "|" ++ show any_hit ++ "|" ++ show all_miss ++ "|" ++ show any0 ++ "|" ++ show all0

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line (exercise_pure [10, 20, 30, 40])
"#;
    let expected = "\
[10, 20, 30, 40]|[10, 20]|[10, 20, 99]|[777, 20]|[10, 20, 888, 40]
true|true|[20, 30, 40]|[20, 30]|[20, 30]|[30, 40]|[10, 20, 30]
[\"k\", \"k\", \"k\"]|[]|[3, 4, 5, 6]|[]|[40, 30, 20]|[1, 2, 3, 4]
[(1, \"a\"), (2, \"b\")]|[1, 2]|[\"a\", \"b\"]
[5, 16, 27]|[]|[2, 4, 6]|[20, 40]|(((Z,a),b),c)|(a,(b,(c,Z)))|42
[1, 10, 3, 30]|[1, 10, 2, 20]|[30, 40]|[10, 20]
Some 20|None|Some 1|true|false|false|true
";
    let (program_native, entry, root) = lower_program(source, "App.Main", "main", false);
    run_reference(&program_native, &entry, &root, 10_000_000, expected);
    run_engine_measured(&program_native, &entry, &root, false, expected);
    let stats_t2 = run_engine_measured(&program_native, &entry, &root, true, expected);
    assert!(
        stats_t2.region_calls > 0,
        "expected pure list exercise to execute in Tier 2 native region: {stats_t2:?}"
    );

    // Pure Flick fallback (`--no-native-overrides`) must match identically.
    let (program_fallback, entry_fb, root_fb) = lower_program(source, "App.Main", "main", true);
    run_engine_measured(&program_fallback, &entry_fb, &root_fb, false, expected);
}

#[test]
fn tier1_callback_counters_scale_o1_per_element_with_zero_extra_allocs() {
    let make_src = |op_call: &str, n: usize| {
        format!(
            r"
module App.Main exposing (main)
import Host
import List
import Platform
main : Unit ->{{Host.Console}} Unit
let main () =
  let xs = List.range 0 {n}
  let res = {op_call}
  Platform.stdout_line (show res)
"
        )
    };
    let measure = |op_call: &str, n: usize| -> (EngineMetrics, usize, String) {
        let src = make_src(op_call, n);
        let (program, entry, root) = lower_program(&src, "App.Main", "main", false);
        let prep = engine::prepare_with_opts(
            &program,
            &entry,
            Some(&root),
            engine::PrepareOpts::default(),
        )
        .expect("prepare");
        let mut heap = Heap::new();
        let (rep, metrics) = engine::execute_prepared_main_outcome_measured(
            &mut heap,
            &prep,
            50_000_000,
            HostMode::Deterministic,
        );
        assert!(matches!(rep.outcome, ProgramOutcome::Returned(_)));
        let stdout = rep.stdout.clone();
        rep.outcome.release(&mut heap).expect("release");
        let hs = heap.finish().expect("no leaks");
        assert_eq!(hs.live_objects, 0);
        (metrics, hs.allocations, stdout)
    };

    // Scalar/Option observers: 0 extra allocations and 0 extra frames between N=1000 and N=2000!
    for (expr, expected_1k, expected_2k) in [
        ("List.fold_left (+) 0 xs", "499500\n", "1999000\n"),
        ("List.fold_right (+) 0 xs", "499500\n", "1999000\n"),
        ("List.find (< 0) xs", "None\n", "None\n"),
        ("List.find_index (< 0) xs", "None\n", "None\n"),
        ("List.any (< 0) xs", "false\n", "false\n"),
        ("List.all (>= 0) xs", "true\n", "true\n"),
    ] {
        let (m1, a1, s1) = measure(expr, 1_000);
        let (m2, a2, s2) = measure(expr, 2_000);
        assert_eq!(s1, expected_1k, "{expr}");
        assert_eq!(s2, expected_2k, "{expr}");
        let d_alloc = a2 - a1;
        let d_disp = m2.dispatches - m1.dispatches;
        let d_frames = m2.frames - m1.frames;
        assert_eq!(
            d_alloc, 0,
            "{expr}: expected 0 extra allocations between 1k and 2k, got {d_alloc}"
        );
        assert_eq!(
            d_frames, 0,
            "{expr}: expected 0 extra frame pushes between 1k and 2k, got {d_frames}"
        );
        assert!(
            d_disp <= 15_000,
            "{expr}: expected O(1) instructions/elem, delta dispatches={d_disp}"
        );
    }

    // List-producing ops: delta allocations strictly bounded by output elements (0 extra objects).
    for expr in [
        "List.length (List.map (+ 1) xs)",
        // each pass changes the records of the first map
        "List.length (List.fold_left (fun rows k -> List.map (fun r -> { ...r; b = r.a + k }) rows) (List.map (fun x -> { a = x; b = x }) xs) [1, 2, 3])",
        "List.length (List.map_indexed (+) xs)",
        "List.length (List.filter (>= 0) xs)",
        "List.length (List.filter_map (fun x -> Some (x + 1)) xs)",
        "List.length (List.flat_map ([_]) xs)",
        "match List.partition (_ % 2 == 0) xs with | (a, b) -> List.length a + List.length b",
    ] {
        let (m1, a1, s1) = measure(expr, 1_000);
        let (m2, a2, s2) = measure(expr, 2_000);
        assert_eq!(s1, "1000\n", "{expr}");
        assert_eq!(s2, "2000\n", "{expr}");
        let d_disp = m2.dispatches - m1.dispatches;
        let d_frames = m2.frames - m1.frames;
        assert_eq!(
            d_frames, 0,
            "{expr}: expected 0 extra frame pushes between 1k and 2k, got {d_frames}"
        );
        assert!(
            d_disp <= 20_000,
            "{expr}: expected O(1) instructions/elem, delta dispatches={d_disp}"
        );
        assert!(
            a2.abs_diff(a1) <= 1002,
            "{expr}: unexpected extra allocations: a1={a1}, a2={a2}"
        );
    }
}

#[test]
fn grow_list_concat_scales_linearly_10k_vs_20k_with_zero_leaks() {
    let make_grow = |n: usize| {
        format!(
            r"
module App.Main exposing (main)
import Host
import List
import Platform
grow : Int -> List Int -> List Int
let grow i acc =
  if i == 0 then acc else grow (i - 1) (acc ++ [i])
main : Unit ->{{Host.Console}} Unit
let main () =
  let res = grow {n} []
  Platform.stdout_line (show (List.length res))
"
        )
    };
    let (p10, e10, r10) = lower_program(&make_grow(10_000), "App.Main", "main", false);
    let (p20, e20, r20) = lower_program(&make_grow(20_000), "App.Main", "main", false);

    let t10 = Instant::now();
    let s10 = run_engine_measured(&p10, &e10, &r10, true, "10000\n");
    let d10 = t10.elapsed();

    let t20 = Instant::now();
    let s20 = run_engine_measured(&p20, &e20, &r20, true, "20000\n");
    let d20 = t20.elapsed();

    let disp_ratio = f64::from(u32::try_from(s20.instructions_dispatched).expect("u32 disp"))
        / f64::from(u32::try_from(s10.instructions_dispatched).expect("u32 disp"));
    let alloc_ratio = f64::from(u32::try_from(s20.allocations).expect("u32 allocs"))
        / f64::from(u32::try_from(s10.allocations).expect("u32 allocs"));
    let time_ratio = d20.as_secs_f64() / d10.as_secs_f64().max(1e-6);
    eprintln!(
        "grow 10k vs 20k: disp_ratio={disp_ratio:.2}x ({} vs {}), alloc_ratio={alloc_ratio:.2}x ({} vs {}), time_ratio={time_ratio:.2}x ({d10:?} vs {d20:?})",
        s10.instructions_dispatched, s20.instructions_dispatched, s10.allocations, s20.allocations
    );
    assert!(disp_ratio < 2.5, "non-linear dispatches: {disp_ratio:.2}x");
    assert!(
        alloc_ratio < 2.5,
        "non-linear allocations: {alloc_ratio:.2}x"
    );
    #[cfg(not(debug_assertions))]
    assert!(time_ratio < 2.5, "non-linear wall time: {time_ratio:.2}x");

    // Exhaustive fuel-prefix check on grow 200 to verify zero leaks on partial O(1) append.
    let (p_small, e_s, r_s) = lower_program(&make_grow(50), "App.Main", "main", false);
    for prefix in [0u64, 5, 25, 100, 250, 500] {
        let mut h = Heap::new();
        let mut sink = CaptureSink::default();
        let mut sandbox = SandboxConfig::unrestricted();
        sandbox.limits.fuel = Some(prefix);
        let rep = engine::execute_sandboxed_main_program_outcome_with_sink(
            &mut h,
            &p_small,
            &e_s,
            Some(&r_s),
            HostMode::Deterministic,
            Vec::new(),
            &mut sink,
            &sandbox,
        )
        .expect("grow fuel prefix");
        assert!(matches!(
            rep.outcome,
            ProgramOutcome::Returned(_)
                | ProgramOutcome::Fault(Error::OutOfFuel | Error::LimitExceeded(LimitKind::Fuel))
        ));
        rep.outcome.release(&mut h).expect("release");
        assert_eq!(h.finish().expect("zero leaks").live_objects, 0);
    }
}

#[test]
fn aoc2024_d09_list_find_index_set_within_2x_of_ordered_map() {
    d09::run(lower_program);
}
