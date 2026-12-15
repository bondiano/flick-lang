//! Profiling, regression, and edge-case tests for #1849: `OrderedMap.get`,
//! `OrderedSet.member`, and `OrderedMap.insert` on the VM.

#[path = "native_regions_support/mod.rs"]
mod support;

use std::slice;
use std::time::Instant;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::engine::{self, Prepared};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::{ResourceLimits, SandboxConfig};
use flick_vm::session::{
    EvalOutcome, ExecutionTier, StepEvalOutcome, SwapBinding, SwapDefinitionsRequest, VmSession,
    render_value,
};

use support::lower_source;

const REPRO_SRC: &str = r"
module OrderedMap.Repro exposing (lookups, lookups_miss, set_member, map_insert)

import List
import Option
import OrderedMap exposing (OrderedMap)
import OrderedSet exposing (OrderedSet)

/// Exact #1849 repro: sums `rounds` lookups of keys 0/1 in a map of `n` keys.
lookups : Int -> Int -> Int
let lookups n rounds =
  let m = List.fold_left (OrderedMap.insert _2 _2 _1) OrderedMap.empty (List.range 0 n)
  let mut total = 0
  let mut i = 0
  while i < rounds do
    total = total + Option.with_default 0 (OrderedMap.get (i % 2) m)
    i = i + 1
  total

/// Missing-key `OrderedMap.get` probe (returns `None` on every lookup).
lookups_miss : Int -> Int -> Int
let lookups_miss n rounds =
  let m = List.fold_left (OrderedMap.insert _2 _2 _1) OrderedMap.empty (List.range 0 n)
  let mut total = 0
  let mut i = 0
  while i < rounds do
    total = total + Option.with_default 7 (OrderedMap.get (n + i % 2) m)
    i = i + 1
  total

/// `OrderedSet.member` probe: `hit == 1` queries keys 0/1 (hits), `hit == 0` queries `n`/`n+1` (misses).
set_member : Int -> Int -> Int -> Int
let set_member n rounds hit =
  let s = List.fold_left (OrderedSet.insert _2 _1) OrderedSet.empty (List.range 0 n)
  let base = if hit == 1 then 0 else n
  let mut total = 0
  let mut i = 0
  while i < rounds do
    if OrderedSet.member (base + i % 2) s then
      total = total + 1
    i = i + 1
  total

/// `OrderedMap.insert` probe: performs `rounds` persistent inserts into an `n`-key map.
map_insert : Int -> Int -> Int
let map_insert n rounds =
  let m = List.fold_left (OrderedMap.insert _2 _2 _1) OrderedMap.empty (List.range 0 n)
  let mut total = 0
  let mut i = 0
  while i < rounds do
    let m2 = OrderedMap.insert (i % 2) i m
    total = total + OrderedMap.size m2
    i = i + 1
  total
";

const EDGE_SRC: &str = r#"
module OrderedMap.Edge exposing (edge_keys)

import List
import Option
import OrderedMap exposing (OrderedMap)
import OrderedSet exposing (OrderedSet)

type RevInt = RevInt Int

instance Eq RevInt =
  let eq (RevInt a) (RevInt b) = a == b

instance Ord RevInt =
  let compare (RevInt a) (RevInt b) = compare b a

edge_keys : Int -> String
let edge_keys n =
  let words = ["alpha", "beta", "café", "😀", "\u{E000}", "zebra", "delta"]
  let mut sm = OrderedMap.empty
  let mut idx = 0
  let wlen = List.length words
  while idx < wlen do
    let w = Option.with_default "" (List.get idx words)
    sm = OrderedMap.insert w (idx + 10) sm
    idx = idx + 1
  let s_hit =
    Option.with_default 0 (OrderedMap.get "café" sm)
      + Option.with_default 0 (OrderedMap.get "😀" sm)
      + Option.with_default 0 (OrderedMap.get "\u{E000}" sm)
      + Option.with_default 99 (OrderedMap.get "missing" sm)
  let s_min = match OrderedMap.min sm with | Some (k, _) -> k | None -> ""
  let s_max = match OrderedMap.max sm with | Some (k, _) -> k | None -> ""
  let mut rm = OrderedMap.empty
  let mut i = 0
  while i < n do
    rm = OrderedMap.insert (RevInt i) (i * 3) rm
    i = i + 1
  let r_hit =
    Option.with_default (-1) (OrderedMap.get (RevInt 0) rm)
      + Option.with_default (-1) (OrderedMap.get (RevInt (n - 1)) rm)
      + Option.with_default 77 (OrderedMap.get (RevInt n) rm)
  let r_min = match OrderedMap.min rm with | Some (RevInt k, _) -> k | None -> -1
  let fm =
    OrderedMap.insert 2.5 20 (OrderedMap.insert (-1.5) 10 (OrderedMap.insert 0.0 5 OrderedMap.empty))
  let f_hit =
    Option.with_default 0 (OrderedMap.get (-1.5) fm)
      + Option.with_default 0 (OrderedMap.get 2.5 fm)
      + Option.with_default 1 (OrderedMap.get 9.0 fm)
      + Option.with_default 3 (OrderedMap.get 0 OrderedMap.empty)
  let ss = List.fold_left (OrderedSet.insert _2 _1) OrderedSet.empty words
  let ss_hit =
    (if OrderedSet.member "😀" ss then 1 else 0)
      + (if OrderedSet.member "\u{E000}" ss then 2 else 0)
      + (if OrderedSet.member "nope" ss then 4 else 0)
  s_min ++ ":" ++ s_max ++ ":" ++ show (s_hit + r_hit + r_min + f_hit + ss_hit)
"#;

fn finish_outcome(h: &mut Heap, outcome: ProgramOutcome, label: &str) -> (String, usize) {
    let allocs = h.stats().allocations;
    let rendered = match &outcome {
        ProgramOutcome::Returned(v) => render_value(h, v).expect("render"),
        other => panic!("{label} fault: {other:?}"),
    };
    let _ = outcome.release(h);
    h.finish().expect("leaks");
    (rendered, allocs)
}

fn run_ref(program: &Program, entry: &Name, args: Vec<Value>) -> (String, usize) {
    let mut h = Heap::new();
    let rep = reference::execute_program_outcome(&mut h, program, entry, args, 500_000_000);
    finish_outcome(&mut h, rep.outcome, "ref")
}

fn run_t1(prep: &Prepared, args: Vec<Value>) -> (String, u64, u64, usize, f64) {
    let mut h = Heap::new();
    let start = Instant::now();
    let (rep, m) = engine::execute_prepared_outcome_measured(
        &mut h,
        prep,
        args,
        1_000_000_000,
        HostMode::Deterministic,
    );
    let ms = start.elapsed().as_secs_f64() * 1000.0;
    let (rendered, allocs) = finish_outcome(&mut h, rep.outcome, "T1");
    (rendered, m.dispatches, m.frames, allocs, ms)
}

fn run_t2(
    prep: &native::Prepared,
    args: Vec<Value>,
) -> (String, native::ExecutionCounters, usize, f64) {
    let mut h = Heap::new();
    let start = Instant::now();
    let nat = native::execute_prepared_with_region_hook(
        &mut h,
        prep,
        args,
        1_000_000_000,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let ms = start.elapsed().as_secs_f64() * 1000.0;
    let (rendered, allocs) = finish_outcome(&mut h, nat.report.outcome, "T2");
    (rendered, nat.counters, allocs, ms)
}

struct DeltaStats {
    t1_instr: u64,
    t1_alloc: usize,
    t1_frame: u64,
    t2_alloc: usize,
    t2_bailouts: u64,
}

#[expect(
    clippy::too_many_arguments,
    reason = "compact test measurement harness"
)]
#[expect(
    clippy::cast_precision_loss,
    reason = "human-readable per-op counter ratios"
)]
fn measure_delta(
    label: &str,
    prog: &Program,
    entry: &Name,
    t1: &Prepared,
    t2: &native::Prepared,
    n: i32,
    rounds: i32,
    ref_rounds: i32,
    make_args: impl Fn(i32, i32) -> Vec<Value>,
) -> DeltaStats {
    let (_, d0, f0, a0, ms0) = run_t1(t1, make_args(n, 0));
    let (r1, d1, f1, a1, ms1) = run_t1(t1, make_args(n, rounds));
    let (_, c0, a2_0, ms2_0) = run_t2(t2, make_args(n, 0));
    let (r2, c1, a2_1, ms2_1) = run_t2(t2, make_args(n, rounds));
    assert_eq!(r1, r2, "T1 vs T2 mismatch on {label}");

    let ref_n = if cfg!(debug_assertions) { n.min(64) } else { n };
    let (_, ra0) = run_ref(prog, entry, make_args(ref_n, 0));
    let (rr, ra1) = run_ref(prog, entry, make_args(ref_n, ref_rounds));
    let (rt1, _, _, _, _) = run_t1(t1, make_args(ref_n, ref_rounds));
    assert_eq!(rr, rt1, "REF vs T1 mismatch on {label}");

    let r = f64::from(rounds);
    let stats = DeltaStats {
        t1_instr: d1 - d0,
        t1_alloc: a1 - a0,
        t1_frame: f1 - f0,
        t2_alloc: a2_1 - a2_0,
        t2_bailouts: c1.region_bailouts - c0.region_bailouts,
    };
    eprintln!(
        "[{label} rounds={rounds} res={r1}] REF(n={ref_n},r={ref_rounds}): alloc/op={:.2} | \
         T1: instr/op={:.2} alloc/op={:.2} frame/op={:.2} dt={:.2}ms | \
         T2: disp/op={:.2} alloc/op={:.2} reg_calls={} bailouts={} dt={:.2}ms",
        (ra1 - ra0) as f64 / f64::from(ref_rounds),
        stats.t1_instr as f64 / r,
        stats.t1_alloc as f64 / r,
        stats.t1_frame as f64 / r,
        ms1 - ms0,
        (c1.instructions_dispatched - c0.instructions_dispatched) as f64 / r,
        stats.t2_alloc as f64 / r,
        c1.region_calls - c0.region_calls,
        stats.t2_bailouts,
        ms2_1 - ms2_0,
    );
    stats
}

#[test]
fn issue_1849_ordered_map_get_alloc_and_instr_budget() {
    let entry_get = Name::new("OrderedMap.Repro", "lookups");
    let prog_get = lower_source(REPRO_SRC, slice::from_ref(&entry_get));
    let prep_t1 = engine::prepare(&prog_get, &entry_get).expect("prepare get T1");
    let prep_t2 = native::prepare(&prog_get, &entry_get).expect("prepare get T2");
    assert!(
        prep_t1.stats().compare_ord_branch > 0,
        "expected fused CompareOrdBranch in specialized OrderedMap.get, got {:?}",
        prep_t1.stats()
    );

    for &n in &[256i32, 4096i32] {
        let rounds = 10_000i32;
        let rounds_u64 = u64::try_from(rounds).expect("positive");
        let rounds_usize = usize::try_from(rounds).expect("positive");
        let st = measure_delta(
            &format!("OrderedMap.get n={n}"),
            &prog_get,
            &entry_get,
            &prep_t1,
            &prep_t2,
            n,
            rounds,
            100,
            |sz, k| vec![Value::Int(sz), Value::Int(k)],
        );
        assert!(st.t1_alloc <= rounds_usize, "T1 alloc/op > 1 at n={n}");
        assert!(st.t1_frame <= rounds_u64, "T1 frame/op > 1 at n={n}");
        assert!(st.t2_alloc <= rounds_usize, "T2 alloc/op > 1 at n={n}");
        if n == 4096 {
            assert!(st.t1_instr < rounds_u64 * 150, "T1 instr/op >= 150");
        }
        if native::is_native_regions_enabled() {
            assert_eq!(st.t2_bailouts, 0, "T2 bailed out at n={n}");
        }
    }

    let entry_miss = Name::new("OrderedMap.Repro", "lookups_miss");
    let prog_miss = lower_source(REPRO_SRC, slice::from_ref(&entry_miss));
    let miss_t1 = engine::prepare(&prog_miss, &entry_miss).expect("prepare miss T1");
    let miss_t2 = native::prepare(&prog_miss, &entry_miss).expect("prepare miss T2");
    let st_miss = measure_delta(
        "OrderedMap.get(miss) n=4096",
        &prog_miss,
        &entry_miss,
        &miss_t1,
        &miss_t2,
        4096,
        5_000,
        100,
        |sz, k| vec![Value::Int(sz), Value::Int(k)],
    );
    assert_eq!(st_miss.t1_alloc, 0, "T1 miss must allocate 0 values");
    assert_eq!(st_miss.t2_alloc, 0, "T2 miss must allocate 0 values");
}

#[test]
fn issue_1849_ordered_set_member_and_map_insert_measurements() {
    let entry_mem = Name::new("OrderedMap.Repro", "set_member");
    let prog_mem = lower_source(REPRO_SRC, slice::from_ref(&entry_mem));
    let mem_t1 = engine::prepare(&prog_mem, &entry_mem).expect("prepare mem T1");
    let mem_t2 = native::prepare(&prog_mem, &entry_mem).expect("prepare mem T2");
    for &(hit, label) in &[(1i32, "hit"), (0i32, "miss")] {
        let rounds = 10_000i32;
        let rounds_u64 = u64::try_from(rounds).expect("positive");
        let rounds_usize = usize::try_from(rounds).expect("positive");
        let st = measure_delta(
            &format!("OrderedSet.member({label}) n=4096"),
            &prog_mem,
            &entry_mem,
            &mem_t1,
            &mem_t2,
            4096,
            rounds,
            100,
            |sz, k| vec![Value::Int(sz), Value::Int(k), Value::Int(hit)],
        );
        assert!(st.t1_instr < rounds_u64 * 160);
        assert!(st.t1_alloc <= rounds_usize * 3);
        assert!(st.t2_alloc <= rounds_usize);
        if native::is_native_regions_enabled() {
            assert_eq!(st.t2_bailouts, 0);
        }
    }

    let entry_ins = Name::new("OrderedMap.Repro", "map_insert");
    let prog_ins = lower_source(REPRO_SRC, slice::from_ref(&entry_ins));
    let ins_t1 = engine::prepare(&prog_ins, &entry_ins).expect("prepare ins T1");
    let ins_t2 = native::prepare(&prog_ins, &entry_ins).expect("prepare ins T2");
    let st_ins = measure_delta(
        "OrderedMap.insert n=4096",
        &prog_ins,
        &entry_ins,
        &ins_t1,
        &ins_t2,
        4096,
        2_000,
        50,
        |sz, k| vec![Value::Int(sz), Value::Int(k)],
    );
    if native::is_native_regions_enabled() {
        assert_eq!(st_ins.t2_bailouts, 0);
    }
}

#[test]
fn ordered_map_edge_keys_guard_fail_and_sandbox() {
    let entry = Name::new("OrderedMap.Edge", "edge_keys");
    let program = lower_source(EDGE_SRC, slice::from_ref(&entry));
    let prep_t1 = engine::prepare(&program, &entry).expect("prepare edge T1");
    let prep_t2 = native::prepare(&program, &entry).expect("prepare edge T2");

    for n in [1i32, 16i32] {
        let (expected, _) = run_ref(&program, &entry, vec![Value::Int(n)]);
        let (got1, _, _, _, _) = run_t1(&prep_t1, vec![Value::Int(n)]);
        let (got2, _, _, _) = run_t2(&prep_t2, vec![Value::Int(n)]);
        assert_eq!(got1, expected, "T1 edge_keys({n}) mismatch");
        assert_eq!(got2, expected, "T2 edge_keys({n}) mismatch");
    }

    let lookup_entry = Name::new("OrderedMap.Repro", "lookups");
    let lookup_prog = lower_source(REPRO_SRC, slice::from_ref(&lookup_entry));
    let lookup_prep = engine::prepare(&lookup_prog, &lookup_entry).expect("prepare lookups");
    let (expected, _) = run_ref(
        &lookup_prog,
        &lookup_entry,
        vec![Value::Int(64), Value::Int(40)],
    );
    let mut h = Heap::new();
    let (rep, _) = engine::execute_prepared_outcome_with_guard_fail(
        &mut h,
        &lookup_prep,
        vec![Value::Int(64), Value::Int(40)],
        10_000_000,
        HostMode::Deterministic,
    );
    let (got, _) = finish_outcome(&mut h, rep.outcome, "guard-fail");
    assert_eq!(got, expected);

    let mut limits = ResourceLimits::sandbox_defaults();
    limits.fuel = Some(50_000_000);
    limits.wall_time_ms = Some(60_000);
    limits.max_stack_depth = Some(32);
    let sandbox = SandboxConfig {
        limits,
        ..SandboxConfig::untrusted()
    };
    let mut h_sb = Heap::new();
    let rep_sb = engine::execute_sandboxed_program_outcome(
        &mut h_sb,
        &lookup_prog,
        &lookup_entry,
        vec![Value::Int(64), Value::Int(40)],
        HostMode::Deterministic,
        &sandbox,
    )
    .expect("sandbox prepare");
    let (got_sb, _) = finish_outcome(&mut h_sb, rep_sb.outcome, "sandbox");
    assert_eq!(got_sb, expected);
}

#[test]
fn session_hotswap_of_lookup_helper_invalidates_dict_spec() {
    let src_v1 = r"
module SwapOrdMap exposing (bonus, run)
import OrderedMap
bonus : Int -> Int
let bonus x = x + 1
run : Int
let run =
  let m = OrderedMap.insert 1 10 (OrderedMap.insert 2 20 OrderedMap.empty)
  match OrderedMap.get 1 m with
  | Some v -> bonus v
  | None -> 0
";
    let src_v2 = r"
module SwapOrdMap exposing (bonus, run)
import OrderedMap
bonus : Int -> Int
let bonus x = x + 100
run : Int
let run = 0
";
    let bonus_name = Name::new("SwapOrdMap", "bonus");
    let run_name = Name::new("SwapOrdMap", "run");
    let prog_v1 = lower_source(src_v1, &[run_name.clone(), bonus_name.clone()]);
    let prog_v2 = lower_source(src_v2, slice::from_ref(&bonus_name));

    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Engine);
    assert_eq!(
        session.eval_declarations(
            &prog_v1,
            "SwapOrdMap",
            slice::from_ref(&bonus_name),
            None,
            None
        ),
        EvalOutcome::Declaration {
            stdout: String::new()
        }
    );
    let task = session
        .start_step_existing(&run_name, ExecutionTier::Engine)
        .expect("start run");
    assert!(matches!(
        session.step_eval(task, 1).expect("pause before lookup"),
        StepEvalOutcome::Running { .. }
    ));
    session
        .swap_definitions(SwapDefinitionsRequest::new(
            prog_v2,
            vec![SwapBinding {
                name: bonus_name,
                new_scheme: None,
            }],
        ))
        .expect("hot-swap bonus");
    assert_eq!(
        session.finish_step_eval(task).expect("finish run"),
        EvalOutcome::Value {
            rendered: "110".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()));
}
