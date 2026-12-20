//! Regression tests and T1/T2 benchmarks for #2117: multi-register
//! `ReturnMulti([disc: Bool, payload: Val])` for 2-tag sums (`Option`,
//! `Result`, and 2-variant `0..=1`-field ADTs) across direct calls.

#[path = "native_regions_support/mod.rs"]
mod support;

use std::slice;
use std::time::Instant;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, ExecutionCounters, RegionBailoutHook};
use flick_vm::engine::{self, EngineMetrics, PrepareOpts, Prepared};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::session::{
    EvalOutcome, ExecutionTier, StepEvalOutcome, SwapBinding, SwapDefinitionsRequest, VmSession,
    render_value,
};

use support::lower_source;

const BENCH_SRC: &str = r"
module SumRet.Bench exposing (
  choose_res_match,
  choose_opt_match,
  choose_int_ctrl,
  choose_res_escaped,
)

choose_res : Int -> Result Int Int
let choose_res i = if i % 2 == 0 then Ok 64 else Err 66

choose_opt : Int -> Option Int
let choose_opt i = if i % 2 == 0 then Some 64 else None

choose_int : Int -> Int
let choose_int i = if i % 2 == 0 then 64 else 66

choose_res_match : Int -> Int -> Int
let choose_res_match n reps =
  let mut total = 0
  let mut r = 0
  while r < reps do
    let mut i = 0
    while i < n do
      match choose_res i with
      | Ok x -> total = total + x
      | Err e -> total = total + e
      i = i + 1
    r = r + 1
  total

choose_opt_match : Int -> Int -> Int
let choose_opt_match n reps =
  let mut total = 0
  let mut r = 0
  while r < reps do
    let mut i = 0
    while i < n do
      match choose_opt i with
      | Some x -> total = total + x
      | None -> total = total + 66
      i = i + 1
    r = r + 1
  total

choose_int_ctrl : Int -> Int -> Int
let choose_int_ctrl n reps =
  let mut total = 0
  let mut r = 0
  while r < reps do
    let mut i = 0
    while i < n do
      total = total + choose_int i
      i = i + 1
    r = r + 1
  total

identity : a -> a
let identity x = x

id_res : Result Int Int -> Result Int Int
let id_res = identity

choose_res_escaped : Int -> Int -> Int
let choose_res_escaped n reps =
  let mut total = 0
  let mut r = 0
  while r < reps do
    let mut i = 0
    while i < n do
      let boxed = id_res (choose_res i)
      match boxed with
      | Ok x -> total = total + x
      | Err e -> total = total + e
      i = i + 1
    r = r + 1
  total
";

const EDGE_SRC: &str = r#"
module SumRet.Edge exposing (
  reversed_and_wildcards,
  heterogeneous_heap_layouts,
  nested_and_tailrec,
  mixed_escaping_and_indirect,
  same_ctor_still_works,
)

import List
import String

type Either a b = Left a | Right b

mk_opt : Int -> Option String
let mk_opt i = if i % 2 == 0 then Some ("v" ++ show i) else None

mk_res : Int -> Result (List Int) (Int, String)
let mk_res i =
  if i % 2 == 0 then Ok (i, "ok-" ++ show i) else Err [i, i + 1, i + 2]

mk_nested : Int -> Result (Option Int) (Option String)
let mk_nested i =
  if i % 3 == 0 then Ok (Some ("s" ++ show i))
  else if i % 3 == 1 then Ok None
  else Err (Some (i * 10))

mk_either : Int -> Either String Int
let mk_either i = if i % 2 == 0 then Left ("L" ++ show i) else Right (i * 5)

rec_find_opt : Int -> Int -> Option Int
let rec rec_find_opt cur limit =
  if cur >= limit then None
  else if cur % 7 == 5 then Some cur
  else rec_find_opt (cur + 1) limit

rec_find_res : Int -> Int -> Result Int String
let rec rec_find_res cur limit =
  if cur >= limit then Err limit
  else if cur % 5 == 3 then Ok ("hit" ++ show cur)
  else rec_find_res (cur + 1) limit

reversed_and_wildcards : Int -> String
let reversed_and_wildcards n =
  let mut a = 0
  let mut b = 0
  let mut c = 0
  let mut d = 0
  let mut i = 0
  while i < n do
    match mk_opt i with
    | None -> a = a + 10
    | Some s -> a = a + String.length s
    match mk_opt i with
    | Some _ -> b = b + 1
    | _ -> b = b + 100
    match mk_either i with
    | Right v -> c = c + v
    | Left s -> c = c + String.length s
    match mk_either i with
    | Left _ -> d = d + 3
    | _ -> d = d + 7
    i = i + 1
  String.join "," [show a, show b, show c, show d]

heterogeneous_heap_layouts : Int -> String
let heterogeneous_heap_layouts n =
  let mut ok_acc = 0
  let mut err_acc = 0
  let mut wild_acc = 0
  let mut i = 0
  while i < n do
    match mk_res i with
    | Ok (k, s) -> ok_acc = ok_acc + k + String.length s
    | Err xs -> err_acc = err_acc + List.length xs + List.sum xs
    match mk_res i with
    | Ok _ -> wild_acc = wild_acc + 1
    | Err _ -> wild_acc = wild_acc + 2
    i = i + 1
  String.join "," [show ok_acc, show err_acc, show wild_acc]

nested_and_tailrec : Int -> String
let nested_and_tailrec n =
  let mut nested_sum = 0
  let mut i = 0
  while i < n do
    match mk_nested i with
    | Ok inner ->
      match inner with
      | Some s -> nested_sum = nested_sum + String.length s
      | None -> nested_sum = nested_sum + 100
    | Err inner ->
      match inner with
      | Some v -> nested_sum = nested_sum + v
      | None -> nested_sum = nested_sum + 1000
    i = i + 1
  let r1 =
    match rec_find_opt 0 n with
    | Some v -> v
    | None -> -1
  let r2 =
    match rec_find_opt 0 3 with
    | Some v -> v
    | None -> -1
  let r3 =
    match rec_find_res 0 n with
    | Ok s -> String.length s
    | Err e -> e
  let r4 =
    match rec_find_res 0 2 with
    | Ok s -> String.length s
    | Err e -> e
  String.join "," [show nested_sum, show r1, show r2, show r3, show r4]

apply_indirect : (Int -> Option String) -> Int -> Int
let apply_indirect f x =
  match f x with
  | Some s -> String.length s
  | None -> 9

mixed_escaping_and_indirect : Int -> String
let mixed_escaping_and_indirect n =
  let escaped = mk_opt n
  let esc_len =
    match escaped with
    | Some s -> String.length s
    | None -> 0
  let direct_len =
    match mk_opt (n + 1) with
    | Some s -> String.length s
    | None -> 7
  let ind_len = apply_indirect mk_opt n + apply_indirect mk_opt (n + 1)
  String.join "," [show esc_len, show direct_len, show ind_len]

mk_pair : (Int, Int) -> Int -> (Int, Int)
let rec mk_pair p n =
  let (x, y) = p
  if n == 0 then (x, y) else mk_pair (x + 1, y + 2) (n - 1)

same_ctor_still_works : Int -> Int
let same_ctor_still_works n =
  let (a, b) = mk_pair (0, 0) n
  a + b
"#;

fn ints(xs: &[i32]) -> Vec<Value> {
    xs.iter().copied().map(Value::Int).collect()
}

fn opts_without_sum_ret() -> PrepareOpts {
    PrepareOpts {
        tagged_sum_returns: false,
        ..PrepareOpts::all()
    }
}

fn format_outcome(heap: &mut Heap, outcome: ProgramOutcome) -> String {
    match outcome {
        ProgramOutcome::Returned(v) => {
            let s = render_value(heap, &v).expect("render");
            heap.drop_value(v).expect("drop");
            s
        }
        other => {
            let s = format!("{other:?}");
            other.release(heap).expect("release");
            panic!("unexpected outcome: {s}")
        }
    }
}

fn run_ref(program: &Program, entry: &Name, args: &[i32]) -> String {
    let mut heap = Heap::new();
    let rep = reference::execute_program_outcome(&mut heap, program, entry, ints(args), 50_000_000);
    let out = format_outcome(&mut heap, rep.outcome);
    heap.finish().expect("ref leak");
    out
}

fn run_t1(prep: &Prepared, args: &[i32]) -> (String, EngineMetrics, usize) {
    let mut heap = Heap::new();
    let (rep, metrics) = engine::execute_prepared_outcome_measured(
        &mut heap,
        prep,
        ints(args),
        100_000_000,
        HostMode::Deterministic,
    );
    let out = format_outcome(&mut heap, rep.outcome);
    let hs = heap.finish().expect("t1 leak");
    assert_eq!(hs.live_objects, 0);
    (out, metrics, hs.allocations)
}

fn run_t2(prep: &native::Prepared, args: &[i32]) -> (String, ExecutionCounters) {
    let mut heap = Heap::new();
    let nat = native::execute_prepared_with_region_hook(
        &mut heap,
        prep,
        ints(args),
        100_000_000,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let out = format_outcome(&mut heap, nat.report.outcome);
    heap.finish().expect("t2 leak");
    (out, nat.counters)
}

fn run_t1_guard_fail(prep: &Prepared, args: &[i32]) -> (String, EngineMetrics) {
    let mut heap = Heap::new();
    let (rep, metrics) = engine::execute_prepared_outcome_with_guard_fail(
        &mut heap,
        prep,
        ints(args),
        100_000_000,
        HostMode::Deterministic,
    );
    let out = format_outcome(&mut heap, rep.outcome);
    let hs = heap.finish().expect("fallback leak");
    assert_eq!(hs.live_objects, 0);
    (out, metrics)
}

fn assert_all_agree(src: &str, module: &str, func: &str, args: &[i32], expected: &str) {
    let entry = Name::new(module, func);
    let prog = lower_source(src, slice::from_ref(&entry));
    let prep_off =
        engine::prepare_with_opts(&prog, &entry, None, opts_without_sum_ret()).expect("prep off");
    let prep_on = engine::prepare(&prog, &entry).expect("prep on");
    let prep_t2 = native::prepare(&prog, &entry).expect("prep t2");

    assert_eq!(run_ref(&prog, &entry, args), expected, "{func} ref");
    assert_eq!(run_t1(&prep_off, args).0, expected, "{func} t1 off");
    assert_eq!(run_t1(&prep_on, args).0, expected, "{func} t1 on");
    assert_eq!(
        run_t1_guard_fail(&prep_on, args).0,
        expected,
        "{func} fallback"
    );
    assert_eq!(run_t2(&prep_t2, args).0, expected, "{func} t2 on");
}

#[test]
fn option_and_result_direct_calls_eliminate_wrapper_allocations() {
    let args = [256, 40];
    let args0 = [256, 0];
    for func in ["choose_res_match", "choose_opt_match"] {
        let entry = Name::new("SumRet.Bench", func);
        let prog = lower_source(BENCH_SRC, slice::from_ref(&entry));
        let prep_off = engine::prepare_with_opts(&prog, &entry, None, opts_without_sum_ret())
            .expect("prep off");
        let prep_on = engine::prepare(&prog, &entry).expect("prep on");
        let prep_t2 = native::prepare(&prog, &entry).expect("prep t2");

        assert!(
            prep_on.stats().return_multi > prep_off.stats().return_multi,
            "{func} should synthesize ReturnMulti"
        );

        let (out_off, m_off, a_off) = run_t1(&prep_off, &args);
        let (out_on, m_on, a_on) = run_t1(&prep_on, &args);
        let (_, _, base_off) = run_t1(&prep_off, &args0);
        let (_, _, base_on) = run_t1(&prep_on, &args0);
        let (out_t2, _) = run_t2(&prep_t2, &args);

        assert_eq!(out_off, "665600", "{func} off");
        assert_eq!(out_on, "665600", "{func} on");
        assert_eq!(out_t2, "665600", "{func} t2");
        assert!(
            a_off - base_off >= 5_000,
            "{func} unfused should allocate wrappers, got {}",
            a_off - base_off
        );
        assert!(
            a_on - base_on <= 40,
            "{func} fused must allocate only O(reps) loop vars (0 per call), got {}",
            a_on - base_on
        );
        assert!(
            m_on.dispatches <= m_off.dispatches,
            "{func} dispatches {} should not exceed {}",
            m_on.dispatches,
            m_off.dispatches
        );
    }

    // Escaping/boxed site keeps 0 ReturnMulti and still produces exact checksum.
    let esc = Name::new("SumRet.Bench", "choose_res_escaped");
    let esc_prog = lower_source(BENCH_SRC, slice::from_ref(&esc));
    let esc_prep = engine::prepare(&esc_prog, &esc).expect("prep esc");
    assert_eq!(esc_prep.stats().return_multi, 0);
    assert_eq!(run_t1(&esc_prep, &args).0, "665600");
}

#[test]
fn edges_layouts_ownership_tailcalls_and_existing_same_ctor_match_reference() {
    assert_all_agree(
        EDGE_SRC,
        "SumRet.Edge",
        "reversed_and_wildcards",
        &[6],
        "\"36,303,51,30\"",
    );
    assert_all_agree(
        EDGE_SRC,
        "SumRet.Edge",
        "heterogeneous_heap_layouts",
        &[6],
        "\"18,45,9\"",
    );
    assert_all_agree(
        EDGE_SRC,
        "SumRet.Edge",
        "nested_and_tailrec",
        &[9],
        "\"456,5,-1,4,2\"",
    );
    assert_all_agree(
        EDGE_SRC,
        "SumRet.Edge",
        "mixed_escaping_and_indirect",
        &[4],
        "\"2,7,11\"",
    );
    assert_all_agree(
        EDGE_SRC,
        "SumRet.Edge",
        "same_ctor_still_works",
        &[10],
        "30",
    );

    // Verify recursive self-tail callees actually synthesized ReturnMulti.
    let entry = Name::new("SumRet.Edge", "nested_and_tailrec");
    let prog = lower_source(EDGE_SRC, slice::from_ref(&entry));
    let prep = engine::prepare(&prog, &entry).expect("prep nested");
    assert!(
        prep.stats().return_multi >= 4,
        "expected ReturnMulti on nested + self-tail callees, got {}",
        prep.stats().return_multi
    );

    // Verify existing same-constructor tuple ReturnMulti still fires.
    let pair = Name::new("SumRet.Edge", "same_ctor_still_works");
    let pair_prog = lower_source(EDGE_SRC, slice::from_ref(&pair));
    let pair_prep = engine::prepare(&pair_prog, &pair).expect("prep pair");
    assert!(
        pair_prep.stats().return_multi >= 1,
        "expected #1819 same-constructor ReturnMulti to keep firing"
    );
}

#[test]
fn live_session_rebinding_falls_back_to_redefined_callee() {
    let v1_src = r"
module LiveSum exposing (choose, run_before, run_mid)

choose : Int -> Result Int Int
let choose i = if i % 2 == 0 then Ok 10 else Err 1

sum_up : Int -> Int
let sum_up n =
  let mut acc = 0
  let mut i = 0
  while i < n do
    match choose i with
    | Ok x -> acc = acc + x
    | Err e -> acc = acc + e
    i = i + 1
  acc

run_before : Int
let run_before = sum_up 4

run_mid : Int
let run_mid = sum_up 4
";
    let v2_src = r"
module LiveSum exposing (choose, run_before, run_mid)

choose : Int -> Result Int Int
let choose i = if i % 2 == 0 then Err 100 else Ok 5

run_before : Int
let run_before = 0

run_mid : Int
let run_mid = 0
";
    let before_name = Name::new("LiveSum", "run_before");
    let mid_name = Name::new("LiveSum", "run_mid");
    let choose_name = Name::new("LiveSum", "choose");
    let p1 = lower_source(
        v1_src,
        &[before_name.clone(), mid_name.clone(), choose_name.clone()],
    );
    let p2 = lower_source(v2_src, slice::from_ref(&choose_name));
    let prep1 = engine::prepare(&p1, &before_name).expect("prep v1");
    assert!(
        prep1.stats().return_multi >= 2,
        "expected ReturnMulti in v1"
    );

    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Engine);
    assert_eq!(
        session.eval_declarations(&p1, "LiveSum", slice::from_ref(&choose_name), None, None),
        EvalOutcome::Declaration {
            stdout: String::new()
        }
    );
    assert_eq!(
        session.eval_existing_on_tier(ExecutionTier::Engine, &before_name),
        EvalOutcome::Value {
            rendered: "22".to_owned(),
            stdout: String::new(),
        }
    );
    // Pause `run_mid` before its first `CallDirect` to `choose`, then hot-swap `choose`!
    let task = session
        .start_step_existing(&mid_name, ExecutionTier::Engine)
        .expect("start");
    assert!(matches!(
        session.step_eval(task, 1).expect("pause"),
        StepEvalOutcome::Running { .. }
    ));
    session
        .swap_definitions(SwapDefinitionsRequest::new(
            p2,
            vec![SwapBinding {
                name: choose_name,
                new_scheme: None,
            }],
        ))
        .expect("swap choose");
    assert_eq!(
        session.finish_step_eval(task).expect("finish"),
        EvalOutcome::Value {
            rendered: "210".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()));
}

fn median_ns(mut run: impl FnMut(&[i32]), args: &[i32], args0: &[i32], calls: f64) -> f64 {
    let mut times = Vec::with_capacity(9);
    for _ in 0..9 {
        let t0 = Instant::now();
        run(args);
        let dt = t0.elapsed().as_secs_f64() * 1e9;
        let t00 = Instant::now();
        run(args0);
        let dt0 = t00.elapsed().as_secs_f64() * 1e9;
        times.push((dt - dt0).max(0.0) / calls);
    }
    times.sort_by(f64::total_cmp);
    times[times.len() / 2]
}

fn per_call(delta: u64, calls: f64) -> f64 {
    f64::from(u32::try_from(delta).expect("delta fits u32")) / calls
}

#[test]
#[ignore = "timing benchmark; run with cargo test -p flick-vm --test tagged_sum_returns --profile e2e -- --ignored --nocapture"]
fn measure_tagged_sum_returns_t1_and_t2() {
    let (count, reps) = (256_i32, 40_i32);
    let calls = f64::from(count * reps);
    let (args, args0) = ([count, reps], [count, 0]);
    for name in [
        "choose_int_ctrl",
        "choose_opt_match",
        "choose_res_match",
        "choose_res_escaped",
    ] {
        let entry = Name::new("SumRet.Bench", name);
        let prog = lower_source(BENCH_SRC, slice::from_ref(&entry));
        let prep_off = engine::prepare_with_opts(&prog, &entry, None, opts_without_sum_ret())
            .expect("prep off");
        let prep_on = engine::prepare(&prog, &entry).expect("prep on");
        let t2_on_p = native::prepare(&prog, &entry).expect("t2 on");

        let meas_t1 = |prep: &Prepared| {
            let (out, metrics, allocs) = run_t1(prep, &args);
            assert_eq!(out, "665600");
            let (_, base_m, base_a) = run_t1(prep, &args0);
            let ns = median_ns(
                |xs| {
                    let mut heap = Heap::new();
                    let rep = engine::execute_prepared_outcome(
                        &mut heap,
                        prep,
                        ints(xs),
                        100_000_000,
                        HostMode::Deterministic,
                    );
                    rep.outcome.release(&mut heap).expect("release");
                    heap.finish().expect("finish");
                },
                &args,
                &args0,
                calls,
            );
            (
                per_call(metrics.dispatches - base_m.dispatches, calls),
                per_call((allocs - base_a) as u64, calls),
                per_call(metrics.frames - base_m.frames, calls),
                ns,
            )
        };
        let (out_t2, c2) = run_t2(&t2_on_p, &args);
        assert_eq!(out_t2, "665600");
        let t2_ns = median_ns(
            |xs| {
                let mut heap = Heap::new();
                let nat = native::execute_prepared_with_region_hook(
                    &mut heap,
                    &t2_on_p,
                    ints(xs),
                    100_000_000,
                    HostMode::Deterministic,
                    RegionBailoutHook::None,
                );
                nat.report.outcome.release(&mut heap).expect("release");
                heap.finish().expect("finish");
            },
            &args,
            &args0,
            calls,
        );
        let (d_off, a_off, f_off, ns_off) = meas_t1(&prep_off);
        let (d_on, a_on, f_on, ns_on) = meas_t1(&prep_on);
        let st_off = prep_off.stats();
        let st_on = prep_on.stats();
        println!(
            "{name:20} bc {:4}->{:4} rm {}->{} | T1 d={d_off:5.2}->{d_on:5.2} a={a_off:4.2}->{a_on:4.2} f={f_off:4.2}->{f_on:4.2} {ns_off:6.1}->{ns_on:6.1} ns | T2 {t2_ns:6.1} ns (r={},b={})",
            st_off.instructions,
            st_on.instructions,
            st_off.return_multi,
            st_on.return_multi,
            c2.region_calls,
            c2.region_bailouts,
        );
    }
}
