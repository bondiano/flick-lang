//! Regression, semantic parity, and measurement tests for `#2118`:
//! `String.code_point_at`, `String.char_at`, and `String.at` fused into
//! immediate `Option` matches and `Option.with_default` on VM T1 and T2.

#[path = "native_regions_support/mod.rs"]
mod support;

use std::time::Instant;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::engine::opcode::{Instr, PrepareOpts, StringReadKind};
use flick_vm::engine::{self, Prepared};
use flick_vm::reference::{self, Error, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::verify_bytecode;
use flick_vm::session::render_value;

use support::lower_source;

const BENCH_SRC: &str = r#"
module StringRead.Bench exposing (bench_ascii, scan_ascii, bench_non_ascii_cold, bench_non_ascii_warm)
import Option
import String
scan_ascii : Int -> String -> Int -> Int -> Int
let scan_ascii v text n reps =
  let target = "A"
  let mut tot = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      if v == 0 then tot = tot + Option.with_default 0 (String.code_point_at i text)
      else if v == 1 then match String.at i text with | Some _ -> tot = tot + 65 | None -> ()
      else if v == 2 then match String.char_at i text with | Some _ -> tot = tot + 65 | None -> ()
      else if v == 3 then match String.at i text with | Some s -> if s == target then tot = tot + 65 else () | None -> ()
      else if v == 4 then match String.char_at i text with | Some s -> if s == target then tot = tot + 65 else () | None -> ()
      else match String.at (-1 - i) text with | Some _ -> tot = tot + 65 | None -> ()
      i = i + 1
    r = r + 1
  tot
bench_ascii : Int -> Int -> Int ->{} Int
let bench_ascii v n reps = scan_ascii v (String.repeat n "A") n reps
scan_non_ascii : Int -> String -> Int -> Int
let scan_non_ascii v text reps =
  let n = String.length text
  let mut tot = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      if v == 0 then tot = tot + Option.with_default 0 (String.code_point_at i text)
      else if v == 1 then match String.at (-1 - i) text with | Some _ -> tot = tot + 1 | None -> ()
      else match String.char_at i text with | Some s -> tot = tot + String.length s | None -> ()
      i = i + 1
    r = r + 1
  tot
bench_non_ascii_cold : Int -> Int ->{} Int
let bench_non_ascii_cold v n = scan_non_ascii v (String.repeat n "é😀A") 1
bench_non_ascii_warm : Int -> Int -> Int ->{} Int
let bench_non_ascii_warm v n reps =
  let text = String.repeat n "é😀A"
  let _ = scan_non_ascii v text 1
  scan_non_ascii v text reps
"#;

const EDGE_SRC: &str = r#"
module StringRead.Edge exposing (empty_and_bounds, negative_and_at_vs_char_at, bmp_and_surrogate_pairs, lone_surrogates_utf16, escaping_and_pipes, eager_default_order)
import Option
import Ref
import String
empty_and_bounds : Unit -> String
let empty_and_bounds () =
  let a = Option.with_default (-1) (String.code_point_at 0 "")
  let b = Option.with_default (-1) (String.code_point_at (-1) "")
  let c = match String.char_at 0 "" with | Some v -> v | None -> "none"
  let d = match String.at (-1) "" with | Some v -> v | None -> "none"
  let e = match String.at (-2147483648) "abc" with | Some v -> v | None -> "min-none"
  let f = match String.at 2147483647 "abc" with | Some v -> v | None -> "max-none"
  let g = match String.char_at (-2147483648) "abc" with | Some v -> v | None -> "cmin"
  show a ++ "|" ++ show b ++ "|" ++ c ++ "|" ++ d ++ "|" ++ e ++ "|" ++ f ++ "|" ++ g
negative_and_at_vs_char_at : Unit -> String
let negative_and_at_vs_char_at () =
  let s = "abc"
  let a1 = Option.with_default "x" (String.at (-1) s)
  let a3 = Option.with_default "x" (String.at (-3) s)
  let a4 = Option.with_default "x" (String.at (-4) s)
  let c1 = Option.with_default "x" (String.char_at (-1) s)
  let p1 = Option.with_default (-9) (String.code_point_at (-1) s)
  let ap = match String.at (-1) s with | Some _ -> 1 | None -> 0
  let cp = match String.char_at (-1) s with | Some _ -> 1 | None -> 0
  let ia = if Option.is_some (String.at (-2) s) then "T" else "F"
  let ic = if Option.is_some (String.char_at (-2) s) then "T" else "F"
  a1 ++ "|" ++ a3 ++ "|" ++ a4 ++ "|" ++ c1 ++ "|" ++ show p1 ++ "|" ++ show ap ++ "|" ++ show cp ++ "|" ++ ia ++ "|" ++ ic
bmp_and_surrogate_pairs : Unit -> String
let bmp_and_surrogate_pairs () =
  let s = "é😀B"
  let p0 = Option.with_default 0 (String.code_point_at 0 s)
  let p1 = Option.with_default 0 (String.code_point_at 1 s)
  let p2 = Option.with_default 0 (String.code_point_at 2 s)
  let p3 = Option.with_default 0 (String.code_point_at 3 s)
  let p4 = Option.with_default (-1) (String.code_point_at 4 s)
  let c0 = Option.with_default "?" (String.char_at 0 s)
  let c3 = Option.with_default "?" (String.at (-1) s)
  let lo = match String.at (-2) s with | Some v -> Option.with_default 0 (String.char_code_at 0 v) | None -> 0
  let hi = match String.char_at 1 s with | Some v -> Option.with_default 0 (String.char_code_at 0 v) | None -> 0
  show p0 ++ "|" ++ show p1 ++ "|" ++ show p2 ++ "|" ++ show p3 ++ "|" ++ show p4 ++ "|" ++ c0 ++ "|" ++ c3 ++ "|" ++ show hi ++ "|" ++ show lo
lone_surrogates_utf16 : Unit -> String
let lone_surrogates_utf16 () =
  let hi = Option.with_default "" (String.char_at 1 "A😀B")
  let lo = Option.with_default "" (String.char_at 2 "A😀B")
  let pair = hi ++ lo
  let h0 = Option.with_default (-1) (String.code_point_at 0 hi)
  let l0 = Option.with_default (-1) (String.code_point_at 0 lo)
  let p0 = Option.with_default (-1) (String.code_point_at 0 pair)
  let p1 = Option.with_default (-1) (String.code_point_at 1 pair)
  let ha = match String.at (-1) hi with | Some v -> Option.with_default (-1) (String.char_code_at 0 v) | None -> -2
  let hp = match String.char_at 0 hi with | Some _ -> 1 | None -> 0
  let ho = match String.at (-2) hi with | Some _ -> 1 | None -> 0
  show h0 ++ "|" ++ show l0 ++ "|" ++ show p0 ++ "|" ++ show p1 ++ "|" ++ show ha ++ "|" ++ show hp ++ "|" ++ show ho
keep_opt : Int -> String -> Option String
let keep_opt = String.at
escaping_and_pipes : Unit -> String
let escaping_and_pipes () =
  let e1 = keep_opt (-1) "xyz"
  let e2 = keep_opt (-9) "xyz"
  let p1 = "hello" |> String.at (-1) |> Option.with_default "?"
  let p2 = "hello" |> String.code_point_at 1 |> Option.with_default 0
  let ra = match String.char_at 2 "hello" with | None -> "?" | Some ch -> ch
  let rw = match String.at (-2) "hello" with | None -> 0 | Some _ -> 1
  Option.with_default "?" e1 ++ "|" ++ Option.with_default "none" e2 ++ "|" ++ p1 ++ "|" ++ show p2 ++ "|" ++ ra ++ "|" ++ show rw
eager_default_order : Unit ->{State} String
let eager_default_order () =
  let log = Ref.make 0
  let bump () =
    Ref.set log (Ref.get log + 1)
    99
  let hit = Option.with_default (bump ()) (String.code_point_at 0 "A")
  let miss = Option.with_default (bump ()) (String.code_point_at 5 "A")
  show hit ++ "|" ++ show miss ++ "|" ++ show (Ref.get log)
"#;

fn run_ref(program: &Program, entry: &Name, args: Vec<Value>, fuel: u64) -> String {
    let mut heap = Heap::new();
    let rep = reference::execute_program_outcome(&mut heap, program, entry, args, fuel);
    let rendered = match &rep.outcome {
        ProgramOutcome::Returned(v) => render_value(&heap, v).expect("render"),
        other => panic!("reference fault on {entry:?}: {other:?}"),
    };
    let _ = rep.outcome.release(&mut heap);
    heap.finish().expect("reference heap zero leaks");
    rendered
}

#[derive(Debug, PartialEq, Eq)]
enum RunOut {
    Val(String),
    OutOfFuel,
    OtherFault(String),
}

fn classify(heap: &Heap, outcome: &ProgramOutcome) -> RunOut {
    match outcome {
        ProgramOutcome::Returned(v) => RunOut::Val(render_value(heap, v).expect("render")),
        ProgramOutcome::Fault(Error::OutOfFuel) => RunOut::OutOfFuel,
        ProgramOutcome::Fault(err) => RunOut::OtherFault(format!("{err:?}")),
        other => panic!("unexpected outcome: {other:?}"),
    }
}

fn ints(xs: &[i32]) -> Vec<Value> {
    xs.iter().copied().map(Value::Int).collect()
}

fn run_t1(prepared: &Prepared, args: Vec<Value>, fuel: u64) -> (RunOut, u64, u64) {
    let mut heap = Heap::new();
    let (rep, m) = engine::execute_prepared_outcome_measured(
        &mut heap,
        prepared,
        args,
        fuel,
        HostMode::Deterministic,
    );
    let out = classify(&heap, &rep.outcome);
    let allocs = heap.stats().allocations;
    let _ = rep.outcome.release(&mut heap);
    heap.finish().expect("engine T1 heap zero leaks");
    (out, m.dispatches, u64::try_from(allocs).expect("allocs"))
}

fn run_t2(
    prepared: &native::Prepared,
    args: Vec<Value>,
    fuel: u64,
) -> (RunOut, native::ExecutionCounters) {
    let mut heap = Heap::new();
    let nat = native::execute_prepared_with_region_hook(
        &mut heap,
        prepared,
        args,
        fuel,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let out = classify(&heap, &nat.report.outcome);
    let _ = nat.report.outcome.release(&mut heap);
    heap.finish().expect("engine T2 heap zero leaks");
    (out, nat.counters)
}

fn fused_kinds_in(prepared: &Prepared) -> Vec<(StringReadKind, bool)> {
    prepared
        .functions
        .iter()
        .flat_map(|f| f.instructions.iter())
        .filter_map(|ins| match ins {
            Instr::StringCharCodeAtBranch { kind, dst, .. } => Some((*kind, dst.is_some())),
            _ => None,
        })
        .collect()
}

fn edge_name(s: &str) -> Name {
    Name::new("StringRead.Edge", s)
}

fn bench_name(s: &str) -> Name {
    Name::new("StringRead.Bench", s)
}

#[test]
fn string_read_edge_cases_match_expected_and_reference_on_t1_and_t2() {
    let cases: &[(&str, &str)] = &[
        (
            "empty_and_bounds",
            "\"-1|-1|none|none|min-none|max-none|cmin\"",
        ),
        ("negative_and_at_vs_char_at", "\"c|a|x|x|-9|1|0|T|F\""),
        (
            "bmp_and_surrogate_pairs",
            "\"233|128512|56832|66|-1|é|B|55357|56832\"",
        ),
        (
            "lone_surrogates_utf16",
            "\"55357|56832|128512|56832|55357|1|0\"",
        ),
        ("escaping_and_pipes", "\"z|none|o|101|l|1\""),
        ("eager_default_order", "\"65|99|2\""),
    ];
    let entries: Vec<Name> = cases.iter().map(|(n, _)| edge_name(n)).collect();
    let program = lower_source(EDGE_SRC, &entries);

    for &(name, expected) in cases {
        let entry = edge_name(name);
        let prepared = engine::prepare(&program, &entry).expect("prepare");
        verify_bytecode(&prepared).expect("verify_bytecode");
        let nat_prep = native::prepare(&program, &entry).expect("native prepare");
        assert_eq!(
            run_ref(&program, &entry, vec![Value::Unit], 500_000),
            expected,
            "{name}: ref"
        );
        let (t1_out, _, _) = run_t1(&prepared, vec![Value::Unit], 500_000);
        assert_eq!(t1_out, RunOut::Val(expected.to_owned()), "{name}: T1");
        let (t2_out, t2_c) = run_t2(&nat_prep, vec![Value::Unit], 500_000);
        assert_eq!(t2_out, RunOut::Val(expected.to_owned()), "{name}: T2");
        assert_eq!(t2_c.region_bailouts, 0, "{name}: T2 bailout: {t2_c:?}");
    }
}

fn run_t2_with_str(
    nat: &native::Prepared,
    variant: i32,
    text: Value,
    n: i32,
    reps: i32,
    heap: &mut Heap,
) -> (RunOut, native::ExecutionCounters) {
    let r = native::execute_prepared_with_region_hook(
        heap,
        nat,
        vec![Value::Int(variant), text, Value::Int(n), Value::Int(reps)],
        50_000_000,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let out = classify(heap, &r.report.outcome);
    let _ = r.report.outcome.release(heap);
    (out, r.counters)
}

#[test]
fn string_read_fusion_eliminates_option_and_unused_string_allocations() {
    let entries = [bench_name("bench_ascii"), bench_name("scan_ascii")];
    let program = lower_source(BENCH_SRC, &entries);
    let fused = engine::prepare(&program, &entries[0]).expect("prepare fused");
    verify_bytecode(&fused).expect("verify fused");
    let kinds = fused_kinds_in(&fused);
    for expected_kind in [
        (StringReadKind::CodePointAt, true),
        (StringReadKind::At, false),
        (StringReadKind::CharAt, false),
        (StringReadKind::At, true),
        (StringReadKind::CharAt, true),
    ] {
        assert!(
            kinds.contains(&expected_kind),
            "missing {expected_kind:?} in {kinds:?}"
        );
    }

    let unfused = engine::prepare_with_opts(
        &program,
        &entries[0],
        None,
        PrepareOpts {
            list_get_fuse: false,
            ..PrepareOpts::all()
        },
    )
    .expect("prepare unfused");
    assert!(fused_kinds_in(&unfused).is_empty());

    let nat = native::prepare(&program, &entries[1]).expect("native prepare");
    let (n, reps, reads, expected) = (64i32, 10i32, 640u64, "41600");

    for variant in 0..=5 {
        let (f_out, _, f_a) = run_t1(&fused, ints(&[variant, n, reps]), 5_000_000);
        let (u_out, _, u_a) = run_t1(&unfused, ints(&[variant, n, reps]), 5_000_000);
        let mut h2 = Heap::new();
        let tv = h2
            .try_alloc_string("A".repeat(64), flick_vm_core::AsciiState::Ascii)
            .expect("s");
        let (t2_out, tc) = run_t2_with_str(&nat, variant, tv, n, reps, &mut h2);
        h2.finish().expect("T2 zero leaks");
        assert_eq!(f_out, RunOut::Val(expected.to_owned()), "v={variant} T1");
        assert_eq!(u_out, RunOut::Val(expected.to_owned()), "v={variant} unf");
        assert_eq!(t2_out, RunOut::Val(expected.to_owned()), "v={variant} T2");
        assert_eq!(tc.region_bailouts, 0, "v={variant} bail");
        assert!(tc.region_calls >= 1, "v={variant} region");

        let (_, _, base_a) = run_t1(&fused, ints(&[variant, n, 0]), 5_000_000);
        let net_allocs = f_a.saturating_sub(base_a);
        let expect_allocs = if matches!(variant, 0 | 1 | 2 | 5) {
            0
        } else {
            reads
        };
        assert_eq!(
            net_allocs, expect_allocs,
            "v={variant} allocs={net_allocs}/{reads}"
        );
        assert!(f_a < u_a, "v={variant} fused ({f_a}) >= unfused ({u_a})");
    }

    let mut h_u16 = Heap::new();
    let u16_str = h_u16.alloc_utf16(vec![0xD83D, 0xDE00, 0x0041]);
    let (u16_out, u16_c) = run_t2_with_str(&nat, 0, u16_str, 3, 2, &mut h_u16);
    h_u16.finish().expect("utf16 T2 zero leaks");
    assert_eq!(
        u16_out,
        RunOut::Val(((128_512 + 56_832 + 65) * 2).to_string())
    );
    assert_eq!(u16_c.region_bailouts, 0);
    assert!(u16_c.region_calls >= 1);
}

#[test]
fn string_read_fuel_exhaustion_leaves_zero_leaks() {
    let names = ["bmp_and_surrogate_pairs", "lone_surrogates_utf16"];
    let entries: Vec<Name> = names.iter().map(|n| edge_name(n)).collect();
    let program = lower_source(EDGE_SRC, &entries);
    for name in names {
        let entry = edge_name(name);
        let prepared = engine::prepare(&program, &entry).expect("prepare");
        let nat = native::prepare(&program, &entry).expect("native");
        let expected = run_ref(&program, &entry, vec![Value::Unit], 500_000);
        for budget in (0..=300).step_by(7) {
            let (t1, _, _) = run_t1(&prepared, vec![Value::Unit], budget);
            assert!(
                t1 == RunOut::Val(expected.clone()) || t1 == RunOut::OutOfFuel,
                "{name} T1"
            );
            let (t2, _) = run_t2(&nat, vec![Value::Unit], budget);
            assert!(
                t2 == RunOut::Val(expected.clone()) || t2 == RunOut::OutOfFuel,
                "{name} T2"
            );
        }
    }
}

#[expect(
    clippy::cast_precision_loss,
    reason = "nanosecond benchmark averages only need f64 precision"
)]
fn median_ns(reads: f64, mut f: impl FnMut()) -> f64 {
    let mut ts = Vec::with_capacity(5);
    for _ in 0..5 {
        let t0 = Instant::now();
        f();
        ts.push(t0.elapsed().as_nanos() as f64 / reads);
    }
    ts.sort_by(f64::total_cmp);
    ts[ts.len() / 2]
}

#[test]
#[ignore = "opt-in measurement harness for #2118 before/after table"]
#[expect(
    clippy::cast_precision_loss,
    reason = "per-read benchmark averages only need f64 precision"
)]
fn measure_string_read_fusion_t1_and_t2() {
    let entries = [
        bench_name("bench_ascii"),
        bench_name("scan_ascii"),
        bench_name("bench_non_ascii_cold"),
        bench_name("bench_non_ascii_warm"),
    ];
    let program = lower_source(BENCH_SRC, &entries);
    let no_fuse = PrepareOpts {
        list_get_fuse: false,
        ..PrepareOpts::all()
    };
    let af = engine::prepare(&program, &entries[0]).expect("af");
    let au = engine::prepare_with_opts(&program, &entries[0], None, no_fuse).expect("au");
    let an = native::prepare(&program, &entries[1]).expect("an");

    let labels = [
        "code_point_at->with_default",
        "at->Some _ (pos)",
        "char_at->Some _",
        "at->Some v==\"A\"",
        "char_at->Some v==\"A\"",
        "at->Some _ (neg)",
    ];
    let (n, reps, reads) = (256i32, 40i32, f64::from(256 * 40));
    eprintln!("=== ASCII (n={n}, reps={reps}) ===");
    for (v, label) in labels.iter().enumerate() {
        let vi = i32::try_from(v).expect("variant");
        let (_, ud, ua) = run_t1(&au, ints(&[vi, n, reps]), 50_000_000);
        let (_, uzd, uza) = run_t1(&au, ints(&[vi, n, 0]), 50_000_000);
        let (_, fd, fa) = run_t1(&af, ints(&[vi, n, reps]), 50_000_000);
        let (_, fzd, fza) = run_t1(&af, ints(&[vi, n, 0]), 50_000_000);
        let u_ns = median_ns(reads, || {
            let _ = run_t1(&au, ints(&[vi, n, reps]), 50_000_000);
        });
        let f_ns = median_ns(reads, || {
            let _ = run_t1(&af, ints(&[vi, n, reps]), 50_000_000);
        });
        let mut tc = native::ExecutionCounters::default();
        let t2_ns = median_ns(reads, || {
            let mut h2 = Heap::new();
            let sv = h2
                .try_alloc_string("A".repeat(256), flick_vm_core::AsciiState::Ascii)
                .expect("s");
            tc = run_t2_with_str(&an, vi, sv, n, reps, &mut h2).1;
            h2.finish().expect("t2");
        });
        eprintln!(
            "{label:28} | unfused: d={:.1} a={:.2} {:.0}ns | fused: d={:.1} a={:.2} {:.0}ns | T2: {:.0}ns (r={},b={})",
            (ud - uzd) as f64 / reads,
            (ua - uza) as f64 / reads,
            u_ns,
            (fd - fzd) as f64 / reads,
            (fa - fza) as f64 / reads,
            f_ns,
            t2_ns,
            tc.region_calls,
            tc.region_bailouts,
        );
    }

    let cf = engine::prepare(&program, &entries[2]).expect("cf");
    let wf = engine::prepare(&program, &entries[3]).expect("wf");
    let wu = engine::prepare_with_opts(&program, &entries[3], None, no_fuse).expect("wu");
    let wn = native::prepare(&program, &entries[3]).expect("wn");
    eprintln!("=== Non-ASCII (\"é😀A\" x 64) ===");
    for (v, label) in [(0, "code_point_at"), (1, "at(neg)->_"), (2, "char_at->v")] {
        let (_, _, ca) = run_t1(&cf, ints(&[v, 64]), 50_000_000);
        let (_, wd, wa) = run_t1(&wf, ints(&[v, 64, 40]), 50_000_000);
        let (_, wud, wua) = run_t1(&wu, ints(&[v, 64, 40]), 50_000_000);
        let (_, tc) = run_t2(&wn, ints(&[v, 64, 40]), 50_000_000);
        eprintln!(
            "{label:14} | cold1 a={ca} | warm40 unfused a={wua} d={wud} | fused a={wa} d={wd} | T2 r={} b={}",
            tc.region_calls, tc.region_bailouts,
        );
    }
}
