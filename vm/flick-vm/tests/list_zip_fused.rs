//! Regression tests and T1/T2 benchmarks for #2120: fuse `List.zip` and
//! `List.zip_with` pipelines into scalar consumers without building pair or
//! intermediate lists, with target-specific cost gating on VM.

use std::io;
use std::path::{Path, PathBuf};
use std::slice;
use std::time::Instant;

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::native::{self, ExecutionCounters, RegionBailoutHook};
use flick_vm::engine::{self, EngineMetrics, Prepared};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::session::render_value;
use flick_vm::stdlib::primitives::first_defect_message;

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

fn lower_source(src: &str, entries: &[Name], list_fuse: bool) -> Program {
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
    let refs: Vec<&Name> = entries.iter().collect();
    if list_fuse {
        perceus::lower_roots_with_declarations(modules.iter(), decls, &refs)
            .expect("perceus lower (fused)")
    } else {
        perceus::lower_roots_with_declarations_without_list_fuse(modules.iter(), decls, &refs)
            .expect("perceus lower (unfused)")
    }
}

fn format_outcome(heap: &mut Heap, outcome: ProgramOutcome) -> (String, bool) {
    let returned = matches!(outcome, ProgramOutcome::Returned(_));
    let out = match outcome {
        ProgramOutcome::Returned(v) => {
            let s = render_value(heap, &v).expect("render");
            heap.drop_value(v).expect("drop");
            s
        }
        ProgramOutcome::Failed(cause) => {
            let msg = first_defect_message(heap, cause.object_id())
                .expect("cause query")
                .unwrap_or_else(|| "Failed(non-defect)".to_owned());
            heap.drop_cause(cause).expect("drop cause");
            format!("Defect({msg})")
        }
        other => {
            let s = format!("{other:?}");
            other.release(heap).expect("release");
            s
        }
    };
    (out, returned)
}

fn ints(xs: &[i32]) -> Vec<Value> {
    xs.iter().copied().map(Value::Int).collect()
}

fn run_ref(program: &Program, entry: &Name, args: &[i32], fuel: u64) -> String {
    let mut heap = Heap::new();
    let rep = reference::execute_program_outcome(&mut heap, program, entry, ints(args), fuel);
    let (out, _) = format_outcome(&mut heap, rep.outcome);
    heap.finish().expect("reference leak");
    out
}

fn run_t1(prep: &Prepared, args: &[i32], fuel: u64) -> (String, EngineMetrics, usize, bool) {
    let mut heap = Heap::new();
    let (rep, metrics) = engine::execute_prepared_outcome_measured(
        &mut heap,
        prep,
        ints(args),
        fuel,
        HostMode::Deterministic,
    );
    let (out, returned) = format_outcome(&mut heap, rep.outcome);
    let hs = heap.finish().expect("t1 leak");
    assert_eq!(hs.live_objects, 0);
    (out, metrics, hs.allocations, returned)
}

fn run_t2(prep: &native::Prepared, args: &[i32], fuel: u64) -> (String, ExecutionCounters, usize) {
    let mut heap = Heap::new();
    let nat = native::execute_prepared_with_region_hook(
        &mut heap,
        prep,
        ints(args),
        fuel,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let allocs = heap.stats().allocations;
    let (out, _) = format_outcome(&mut heap, nat.report.outcome);
    heap.finish().expect("t2 leak");
    (out, nat.counters, allocs)
}

fn assert_all_tiers_agree(
    src: &str,
    module: &str,
    func: &str,
    args: &[i32],
    expected: Option<&str>,
) {
    let entry = Name::new(module, func);
    let fused = lower_source(src, slice::from_ref(&entry), true);
    let unfused = lower_source(src, slice::from_ref(&entry), false);
    let prep_f = engine::prepare(&fused, &entry).expect("prep fused");
    let prep_u = engine::prepare(&unfused, &entry).expect("prep unfused");
    let prep_t2 = native::prepare(&fused, &entry).expect("prep t2");

    let ref_u = run_ref(&unfused, &entry, args, 20_000_000);
    let ref_f = run_ref(&fused, &entry, args, 20_000_000);
    let (t1_u, _, _, _) = run_t1(&prep_u, args, 20_000_000);
    let (t1_f, _, _, _) = run_t1(&prep_f, args, 20_000_000);
    let (t2_f, _, _) = run_t2(&prep_t2, args, 20_000_000);

    if let Some(exp) = expected {
        assert_eq!(ref_u, exp, "{func} ref_unfused");
    }
    assert_eq!(ref_f, ref_u, "{func} ref fused vs unfused");
    assert_eq!(t1_u, ref_u, "{func} t1 unfused vs ref");
    assert_eq!(t1_f, ref_u, "{func} t1 fused vs ref");
    assert_eq!(t2_f, ref_u, "{func} t2 fused vs ref");
}

const BENCH_SRC: &str = r"
module ListZip.Bench exposing (
  zip_fold, zip_all, zip_map_fold, zip_with_fold, indexed_control,
  order_list_eq, equiv_list_eq, bytes_equal_probe, lists_bench_gaps,
)

import List
import Int
import Order
import Equivalence
import Bytes
import Option

zip_fold : Int -> Int -> Int
let zip_fold n reps =
  let xs = List.range 0 n
  let mut acc_all = 0
  let mut r = 0
  while r < reps do
    acc_all = acc_all + List.fold_left (fun acc (x, y) -> acc + x - y + 65) 0 (List.zip xs xs)
    r = r + 1
  acc_all

zip_all : Int -> Int -> Int
let zip_all n reps =
  let xs = List.range 0 n
  let mut acc_all = 0
  let mut r = 0
  while r < reps do
    let same = List.all (fun (x, y) -> x == y) (List.zip xs xs)
    acc_all = acc_all + (if same then 65 * n else 0)
    r = r + 1
  acc_all

zip_map_fold : Int -> Int -> Int
let zip_map_fold n reps =
  let xs = List.range 0 n
  let mut acc_all = 0
  let mut r = 0
  while r < reps do
    let mapped = List.map (fun (x, y) -> x - y + 65) (List.zip xs xs)
    acc_all = acc_all + List.fold_left (+) 0 mapped
    r = r + 1
  acc_all

zip_with_fold : Int -> Int -> Int
let zip_with_fold n reps =
  let xs = List.range 0 n
  let mut acc_all = 0
  let mut r = 0
  while r < reps do
    let combined = List.zip_with xs (fun x y -> x - y + 65) xs
    acc_all = acc_all + List.fold_left (+) 0 combined
    r = r + 1
  acc_all

indexed_control : Int -> Int -> Int
let indexed_control n reps =
  let xs = List.range 0 n
  let mut acc_all = 0
  let mut r = 0
  while r < reps do
    let m1 = List.length xs
    let m2 = List.length xs
    let limit = if m1 < m2 then m1 else m2
    let mut total = 0
    let mut i = 0
    while i < limit do
      let x = Option.with_default 0 (List.get i xs)
      let y = Option.with_default 0 (List.get i xs)
      total = total + x - y + 65
      i = i + 1
    acc_all = acc_all + total
    r = r + 1
  acc_all

order_list_eq : Int -> Int -> Int
let order_list_eq n reps =
  let xs = List.range 0 n
  let ord = Order.list compare
  let mut acc_all = 0
  let mut r = 0
  while r < reps do
    acc_all = acc_all + (if ord xs xs == EQ then 65 * n else 0)
    r = r + 1
  acc_all

equiv_list_eq : Int -> Int -> Int
let equiv_list_eq n reps =
  let xs = List.range 0 n
  let eqv = Equivalence.list (==)
  let mut acc_all = 0
  let mut r = 0
  while r < reps do
    acc_all = acc_all + (if eqv xs xs then 65 * n else 0)
    r = r + 1
  acc_all

bytes_equal_probe : Int -> Int -> Int
let bytes_equal_probe n reps =
  let xs = List.range 0 n
  let mut acc_all = 0
  let mut r = 0
  while r < reps do
    acc_all = acc_all + (if Bytes.equal xs xs then 65 * n else 0)
    r = r + 1
  acc_all

lists_bench_gaps : Int -> Int -> Int
let lists_bench_gaps n reps =
  let xs = List.range 0 n
  let mut acc_all = 0
  let mut r = 0
  while r < reps do
    let gaps = List.map (fun (a, b) -> a - b) (List.zip xs (List.reverse xs))
    acc_all = acc_all + 65 * n + List.fold_left (+) 0 gaps
    r = r + 1
  acc_all
";

const SEMANTICS_SRC: &str = r##"
module ListZip.Sem exposing (
  prefix_and_slices, independent_owned_types, pipe_and_eval_order,
  multi_consumer_preserved, stdlib_cases, fail_zip_left_first,
  fail_zip_pipe_right_first, fail_zip_with_order_prefix, fail_zip_with_order_pipe,
  fail_late_map_before_all, fail_late_zip_with_before_all,
  fail_both_zip_with_and_fold, fuel_target,
)

import List
import Int
import Order
import Equivalence
import Bytes

prefix_and_slices : Int -> String
let prefix_and_slices _ =
  let empty_a : List Int = []
  let empty_b : List Int = []
  let r1 = List.fold_left (+) 0 (List.map (fun (x, y) -> x + y) (List.zip empty_a [1, 2, 3]))
  let r2 = List.fold_left (+) 0 (List.map (fun (x, y) -> x + y) (List.zip [1, 2, 3] empty_b))
  let r3 = List.fold_left (+) 0 (List.map (fun (x, y) -> x * 10 + y) (List.zip [1, 2] [3, 4, 5, 6]))
  let r4 = List.fold_left (+) 0 (List.map (fun (x, y) -> x * 10 + y) (List.zip [1, 2, 3, 4] [5, 6]))
  let base = [10, 20, 30, 40, 50, 60]
  let s1 = List.slice 1 5 base
  let s2 = List.slice 2 6 base
  let r5 = List.fold_left (+) 0 (List.zip_with s2 (+) s1)
  let r6 = List.fold_left (+) 0 (List.zip_with s1 (fun x y -> x - y + 1) s1)
  let r7 = List.all (> 0) (List.zip_with [1, 2, 3] (-) [2, 2, 4])
  show (r1, r2, r3, r4, r5, r6, r7)

independent_owned_types : Int -> String
let independent_owned_types _ =
  let tags = ["alpha", "beta", "gamma", "delta"]
  let recs = [
    { name = "n1"; vals = [1, 2] },
    { name = "n2"; vals = [3, 4, 5] },
    { name = "n3"; vals = [6] },
  ]
  let r1 =
    List.fold_left (fun acc s -> acc ++ s ++ ";") ""
      (List.map (fun (t, r) -> t ++ ":" ++ r.name ++ ":" ++ show (List.length r.vals)) (List.zip tags recs))
  let r2 =
    List.fold_left (fun acc s -> acc ++ s ++ "|") ""
      (List.zip_with recs (fun t r -> t ++ "=" ++ r.name) tags)
  let r3 =
    List.fold_left (++) ""
      (List.zip_with tags (fun a b -> a ++ "/" ++ b ++ ",") tags)
  r1 ++ "#" ++ r2 ++ "#" ++ r3

pipe_and_eval_order : Int -> String
let pipe_and_eval_order _ =
  let mut log = ""
  let a =
    (if true then
      log = log ++ "R"
      [10, 20, 30]
    else [])
    |> List.zip (if true then
      log = log ++ "L"
      [1, 2]
    else [])
    |> List.map (fun (x, y) -> x + y)
    |> List.fold_left (+) 0
  let b =
    (if true then
      log = log ++ "X"
      [1, 2, 3]
    else [])
    |> List.zip_with (if true then
      log = log ++ "Y"
      [10, 20]
    else []) (*)
    |> List.fold_left (+) 0
  let c =
    List.fold_left (+) 0
      (List.zip_with (if true then
        log = log ++ "P"
        [10, 20]
      else []) (+) (if true then
        log = log ++ "Q"
        [1, 2, 3]
      else []))
  log ++ ":" ++ show (a, b, c)

multi_consumer_preserved : Int -> String
let multi_consumer_preserved _ =
  let xs = [1, 2, 3, 4]
  let ys = [10, 20, 30]
  let pairs = List.zip xs ys
  let s1 = List.fold_left (+) 0 (List.map (fun (x, y) -> x + y) pairs)
  let n1 = List.length pairs
  let zs = List.zip_with ys (*) xs
  let s2 = List.fold_left (+) 0 zs
  let n2 = List.length zs
  show (s1, n1, s2, n2)

stdlib_cases : Int -> String
let stdlib_cases _ =
  let ord = Order.list compare
  let eqv = Equivalence.list (==)
  show (
    ord [1, 2, 3] [1, 2, 3] == EQ,
    ord [1, 2, 3] [1, 2, 4] == LT,
    ord [1, 2] [1, 2, 3] == LT,
    eqv [1, 2, 3] [1, 2, 3],
    eqv [1, 2, 3] [1, 9, 3],
    eqv [1, 2] [1, 2, 3],
    Bytes.equal [10, 20, 30] [10, 20, 30],
    Bytes.equal [10, 20, 30] [10, 21, 30],
    Bytes.equal [10, 20] [10, 20, 30],
  )

fail_zip_left_first : Int -> Int
let fail_zip_left_first k =
  let mk d =
    let _ = Int.unsafe_div 10 d
    [1, 2]
  List.fold_left (+) 0 (List.map (fun (x, y) -> x + y) (List.zip (mk k) (mk 0)))

fail_zip_pipe_right_first : Int -> Int
let fail_zip_pipe_right_first k =
  let mk d =
    let _ = Int.unsafe_div 10 d
    [1, 2]
  List.fold_left (+) 0 (List.map (fun (x, y) -> x + y) (mk k |> List.zip (mk 0)))

fail_zip_with_order_prefix : Int -> Int
let fail_zip_with_order_prefix k =
  let ys () =
    let _ = Int.unsafe_div 10 k
    [1]
  List.fold_left (+) 0 (List.zip_with (ys ()) (+) [2])

fail_zip_with_order_pipe : Int -> Int
let fail_zip_with_order_pipe k =
  let xs () =
    let _ = Int.unsafe_div 10 k
    [1]
  List.fold_left (+) 0 (xs () |> List.zip_with [2] (+))

fail_late_map_before_all : Int -> Bool
let fail_late_map_before_all k =
  let mapped =
    List.map (fun (x, y) -> if x == k then Int.unsafe_div 10 0 else x - y)
      (List.zip [1, 2, 3] [1, 2, 3])
  List.all (> 0) mapped

fail_late_zip_with_before_all : Int -> Bool
let fail_late_zip_with_before_all k =
  let combined =
    List.zip_with [1, 2, 3] (if _1 == k then Int.unsafe_div 10 0 else _1 - _2) [1, 2, 3]
  List.all (> 0) combined

fail_both_zip_with_and_fold : Int -> Int
let fail_both_zip_with_and_fold k =
  let combined =
    List.zip_with [1, 2] (if _1 == k then Int.unsafe_div 10 0 else _1 - _2) [1, 2]
  List.fold_left (if _2 == 0 then Int.unsafe_rem 10 0 else _1 + _2) 0 combined

fuel_target : Int -> Int
let fuel_target n =
  let xs = List.range 0 n
  let a = List.fold_left (+) 0 (List.map (fun (x, y) -> x + y) (List.zip xs xs))
  let b = List.fold_left (+) 0 (List.zip_with xs (fun x y -> x - y + 1) xs)
  let c = if Bytes.equal xs xs then 100 else 0
  a + b + c
"##;

const BENCH_NAMES: &[&str] = &[
    "zip_fold",
    "zip_all",
    "zip_map_fold",
    "zip_with_fold",
    "indexed_control",
    "order_list_eq",
    "equiv_list_eq",
    "bytes_equal_probe",
    "lists_bench_gaps",
];

#[test]
fn semantics_and_edge_cases_match_expected_and_unfused() {
    let checks = [
        ("prefix_and_slices", "\"(0, 0, 37, 41, 320, 4, false)\""),
        (
            "independent_owned_types",
            "\"alpha:n1:2;beta:n2:3;gamma:n3:1;#alpha=n1|beta=n2|gamma=n3|#alpha/alpha,beta/beta,gamma/gamma,delta/delta,\"",
        ),
        ("pipe_and_eval_order", "\"RLXYPQ:(33, 50, 33)\""),
        ("multi_consumer_preserved", "\"(66, 3, 140, 3)\""),
        (
            "stdlib_cases",
            "\"(true, true, true, true, false, false, true, false, false)\"",
        ),
    ];
    for (func, expected) in checks {
        assert_all_tiers_agree(SEMANTICS_SRC, "ListZip.Sem", func, &[0], Some(expected));
    }
    for (func, arg) in [
        ("fail_zip_left_first", 0),
        ("fail_zip_pipe_right_first", 0),
        ("fail_zip_with_order_prefix", 0),
        ("fail_zip_with_order_pipe", 0),
        ("fail_late_map_before_all", 2),
        ("fail_late_zip_with_before_all", 2),
        ("fail_both_zip_with_and_fold", 2),
    ] {
        assert_all_tiers_agree(SEMANTICS_SRC, "ListZip.Sem", func, &[arg], None);
    }

    let entry = Name::new("ListZip.Sem", "fuel_target");
    let expected = (31 * 32 + 32 + 100).to_string();
    assert_all_tiers_agree(
        SEMANTICS_SRC,
        "ListZip.Sem",
        "fuel_target",
        &[32],
        Some(&expected),
    );
    let fused = lower_source(SEMANTICS_SRC, slice::from_ref(&entry), true);
    let prep = engine::prepare(&fused, &entry).expect("prep fuel");
    for limit in (1u64..=300).step_by(19) {
        let (_, _, _, _) = run_t1(&prep, &[32], limit);
    }
}

#[test]
fn vm_zip_fusion_gating_and_allocation_drop() {
    let (n, reps) = (256, 40);
    let expected = (65 * n * reps).to_string();
    for &name in BENCH_NAMES {
        assert_all_tiers_agree(
            BENCH_SRC,
            "ListZip.Bench",
            name,
            &[n, reps],
            Some(&expected),
        );
    }
    let alloc_delta = |name: &str, list_fuse: bool| -> f64 {
        let entry = Name::new("ListZip.Bench", name);
        let prog = lower_source(BENCH_SRC, slice::from_ref(&entry), list_fuse);
        let prep = engine::prepare(&prog, &entry).expect("prep");
        let (_, _, a1, _) = run_t1(&prep, &[n, reps], 50_000_000);
        let (_, _, a0, _) = run_t1(&prep, &[n, 0], 50_000_000);
        f64::from(u32::try_from(a1.saturating_sub(a0)).expect("delta")) / f64::from(n * reps)
    };
    for (name, plain) in [
        ("zip_map_fold", 1.0),
        ("zip_with_fold", 2.0),
        ("bytes_equal_probe", 2.0),
    ] {
        let before = alloc_delta(name, false);
        let after = alloc_delta(name, true);
        assert!(
            after < 0.05 && before > plain,
            "{name}: expected alloc drop (before={before:.2}, after={after:.2})"
        );
    }
    let gb = alloc_delta("lists_bench_gaps", false);
    let ga = alloc_delta("lists_bench_gaps", true);
    assert!(
        ga < 0.05 && gb > 1.0,
        "lists_bench_gaps: before={gb:.2} after={ga:.2}"
    );
}

fn sample_ns(reps: i32, denom: f64, expected: &str, mut run: impl FnMut(i32) -> String) -> f64 {
    for _ in 0..3 {
        let _ = run(reps);
    }
    let mut xs = Vec::with_capacity(9);
    for _ in 0..9 {
        let t0 = Instant::now();
        assert_eq!(run(reps), expected);
        let dt = t0.elapsed();
        let s0 = Instant::now();
        let _ = run(0);
        xs.push(dt.saturating_sub(s0.elapsed()).as_secs_f64() * 1e9 / denom);
    }
    xs.sort_by(f64::total_cmp);
    xs[4]
}

#[test]
#[ignore = "benchmark probe; run with --profile e2e -- --ignored --nocapture"]
fn bench_vm_zip_fusion_t1_t2() {
    let (len, reps) = (256, 40);
    let denom = f64::from(len * reps);
    let expected = (65 * len * reps).to_string();
    let measure_t1 = |prep: &Prepared| -> (f64, f64, usize) {
        let (_, _, a1, _) = run_t1(prep, &[len, reps], 50_000_000);
        let (_, _, a0, _) = run_t1(prep, &[len, 0], 50_000_000);
        let allocs = f64::from(u32::try_from(a1.saturating_sub(a0)).expect("delta")) / denom;
        let ns = sample_ns(reps, denom, &expected, |r| {
            run_t1(prep, &[len, r], 50_000_000).0
        });
        (
            allocs,
            ns,
            prep.functions.iter().map(|f| f.instructions.len()).sum(),
        )
    };
    let measure_t2 = |prep: &native::Prepared| -> (f64, u64, u64) {
        let mut last = ExecutionCounters::default();
        let ns = sample_ns(reps, denom, &expected, |r| {
            let (out, cnt, _) = run_t2(prep, &[len, r], 50_000_000);
            if r > 0 {
                last = cnt;
            }
            out
        });
        (ns, last.region_calls, last.loop_bailouts)
    };
    println!(
        "{:<20} {:>11} {:>13} {:>15} {:>25}",
        "case", "bc", "T1 alloc/pair", "T1 ns/pair", "T2 ns/pair (r/b)"
    );
    for &name in BENCH_NAMES {
        let entry = Name::new("ListZip.Bench", name);
        let unfused = lower_source(BENCH_SRC, slice::from_ref(&entry), false);
        let fused = lower_source(BENCH_SRC, slice::from_ref(&entry), true);
        let (pu, pf) = (
            engine::prepare(&unfused, &entry).expect("pu"),
            engine::prepare(&fused, &entry).expect("pf"),
        );
        let (nu, nf) = (
            native::prepare(&unfused, &entry).expect("nu"),
            native::prepare(&fused, &entry).expect("nf"),
        );
        let (au, tu, bcu) = measure_t1(&pu);
        let (af, tf, bcf) = measure_t1(&pf);
        let (t2u, _, _) = measure_t2(&nu);
        let (t2f, reg, bail) = measure_t2(&nf);
        println!(
            "{name:<20} {bcu:>4}->{bcf:<4} {au:>5.2}->{af:<5.2} {tu:>6.1}->{tf:<6.1} {t2u:>6.1}->{t2f:<6.1} (r={reg},b={bail})"
        );
    }
}
