//! Regression and differential parity tests for `#2250`:
//! `MatchBranch`, `MatchFlag`, `UnpackOwned`, and indexed `SwitchTag` inside
//! `run_fast_batch` plus native Wasm `BrTable` lowering.

#[path = "native_regions_support/mod.rs"]
mod support;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine;
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::engine::opcode::{
    CompiledFunction, FunctionDebug, Instr, PrepareOpts, Prepared, SwitchTagArm, SwitchTagOp,
};
use flick_vm::reference::{self, Error, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::verify_bytecode;
use flick_vm::session::render_value;

use support::lower_source;

const SWITCH_SRC: &str = r"
module SwitchTag.Cases exposing (
  eval_many,
  eval_with_default,
  eval_mixed_nested,
  eval_shared_and_unique,
  eval_nominal_wrappers,
  eval_intervening_drops,
)

type Op =
  | Add Int Int
  | Sub Int Int
  | Mul Int Int
  | Neg Int
  | Inc Int
  | Dec Int
  | Xor Int Int
  | And Int Int
  | Or Int Int
  | Tri Int Int Int
  | Const Int
  | Zero

eval_op : Op -> Int
let eval_op op =
  match op with
  | Add a b -> a + b
  | Sub a b -> a - b
  | Mul a b -> a * b
  | Neg a -> 0 - a
  | Inc a -> a + 1
  | Dec a -> a - 1
  | Xor a b -> a + b * 3
  | And a b -> a * 2 + b
  | Or a b -> a + b * 2
  | Tri a b c -> a + b + c
  | Const a -> a
  | Zero -> 7

make_op : Int -> Op
let make_op i =
  let k = i % 12
  if k == 0 then Add i (i + 1)
  else if k == 1 then Sub i 3
  else if k == 2 then Mul (i % 17) 5
  else if k == 3 then Neg i
  else if k == 4 then Inc i
  else if k == 5 then Dec i
  else if k == 6 then Xor i 4
  else if k == 7 then And i 2
  else if k == 8 then Or i 9
  else if k == 9 then Tri i 1 2
  else if k == 10 then Const i
  else Zero

eval_many : Int -> Int
let eval_many n =
  let mut i = 0
  let mut acc = 0
  while i < n do
    acc = acc + eval_op (make_op i)
    i = i + 1
  acc

eval_with_default : Int -> Int
let eval_with_default n =
  let mut i = 0
  let mut acc = 0
  while i < n do
    let op = make_op i
    let v = match op with
      | Add a b -> a + b
      | Neg a -> 0 - a
      | Zero -> 99
      | _ -> 1
    acc = acc + v
    i = i + 1
  acc

eval_mixed_nested : Int -> Int
let eval_mixed_nested n =
  let mut i = 0
  let mut acc = 0
  while i < n do
    let op = make_op i
    let v = match op with
      | Zero -> 10
      | Inc a -> a + 1
      | Add 0 b -> b + 100
      | Add a b -> a + b
      | _ -> 5
    acc = acc + v
    i = i + 1
  acc

type Pair =
  | MkPair Int Int
  | MkSingle Int

step_pair : Pair -> Pair
let step_pair p =
  match p with
  | MkPair a b -> MkPair (a + 1) (b + 2)
  | MkSingle a -> MkSingle (a + 3)

sum_pair : Pair -> Int
let sum_pair p =
  match p with
  | MkPair a b -> a + b
  | MkSingle a -> a

eval_shared_and_unique : Int -> Int
let eval_shared_and_unique n =
  let shared = MkPair 10 20
  let mut cur = MkPair 1 2
  let mut acc = 0
  let mut i = 0
  while i < n do
    cur = step_pair cur
    acc = acc + sum_pair cur + sum_pair shared
    i = i + 1
  acc

type Boxed =
  | BInt Int
  | BPair Int Int
  | BFlag Bool
  | BNone

eval_nominal_wrappers : Int -> Int
let eval_nominal_wrappers n =
  let mut i = 0
  let mut acc = 0
  while i < n do
    let k = i % 4
    let b =
      if k == 0 then BInt i
      else if k == 1 then BPair i 3
      else if k == 2 then BFlag (i % 2 == 0)
      else BNone
    let v = match b with
      | BInt x -> x
      | BPair x y -> x + y
      | BFlag f -> if f then 11 else 22
      | BNone -> 33
    acc = acc + v
    i = i + 1
  acc

eval_intervening_drops : Int -> Int
let eval_intervening_drops n =
  let mut i = 0
  let mut acc = 0
  while i < n do
    let extra = MkPair i (i + 1)
    let op = make_op i
    let v = match op with
      | Add a b -> a + b + sum_pair extra
      | Sub a b -> a - b
      | Mul a b -> a * b
      | _ -> 42
    acc = acc + v
    i = i + 1
  acc
";

const ALL_ENTRIES: &[&str] = &[
    "eval_many",
    "eval_with_default",
    "eval_mixed_nested",
    "eval_shared_and_unique",
    "eval_nominal_wrappers",
    "eval_intervening_drops",
];

fn all_entry_names() -> Vec<Name> {
    ALL_ENTRIES
        .iter()
        .map(|n| Name::new("SwitchTag.Cases", n))
        .collect()
}

fn run_ref(program: &Program, entry: &Name, arg: i32, fuel: u64) -> String {
    let mut heap = Heap::new();
    let rep =
        reference::execute_program_outcome(&mut heap, program, entry, vec![Value::Int(arg)], fuel);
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
    PatternKindCtor,
    OtherFault(String),
}

fn classify_outcome(heap: &Heap, outcome: &ProgramOutcome) -> RunOut {
    match outcome {
        ProgramOutcome::Returned(v) => RunOut::Val(render_value(heap, v).expect("render")),
        ProgramOutcome::Fault(Error::OutOfFuel) => RunOut::OutOfFuel,
        ProgramOutcome::Fault(Error::PatternKind("constructor")) => RunOut::PatternKindCtor,
        ProgramOutcome::Fault(err) => RunOut::OtherFault(format!("{err:?}")),
        other => panic!("unexpected outcome: {other:?}"),
    }
}

fn run_t1(prepared: &Prepared, arg: i32, fuel: u64) -> (RunOut, u64) {
    let mut heap = Heap::new();
    let (rep, metrics) = engine::execute_prepared_outcome_measured(
        &mut heap,
        prepared,
        vec![Value::Int(arg)],
        fuel,
        HostMode::Deterministic,
    );
    let out = classify_outcome(&heap, &rep.outcome);
    let _ = rep.outcome.release(&mut heap);
    heap.finish().expect("engine T1 heap zero leaks");
    (out, metrics.dispatches)
}

fn run_t2(prepared: &native::Prepared, arg: i32, fuel: u64) -> (RunOut, native::ExecutionCounters) {
    let mut heap = Heap::new();
    let nat = native::execute_prepared_with_region_hook(
        &mut heap,
        prepared,
        vec![Value::Int(arg)],
        fuel,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let out = classify_outcome(&heap, &nat.report.outcome);
    let _ = nat.report.outcome.release(&mut heap);
    heap.finish().expect("engine T2 heap zero leaks");
    (out, nat.counters)
}

#[test]
fn switch_tag_emitted_verified_and_reduces_t1_dispatches() {
    let entries = all_entry_names();
    let program = lower_source(SWITCH_SRC, &entries);
    let entry = Name::new("SwitchTag.Cases", "eval_many");
    let prepared = engine::prepare(&program, &entry).expect("prepare");
    verify_bytecode(&prepared).expect("verify_bytecode");
    assert!(
        prepared.stats().switch_tag >= 1,
        "expected SwitchTag in eval_op, stats = {:?}",
        prepared.stats()
    );
    let switch_fn = prepared
        .functions
        .iter()
        .find(|f| {
            f.instructions
                .iter()
                .any(|ins| matches!(ins, Instr::SwitchTag(op) if op.arms.len() >= 11))
        })
        .expect(
            "expected all 12-arm mixed-arity Op cases to collapse into one SwitchTag (>= 11 arms)",
        );
    let remaining_matches = switch_fn
        .instructions
        .iter()
        .filter(|ins| matches!(ins, Instr::Match { .. }))
        .count();
    assert_eq!(
        remaining_matches, 0,
        "expected multi-field UnpackOwned match arms in eval_op to unpack with zero Instr::Match left"
    );

    let no_switch_opts = PrepareOpts {
        switch_tag: false,
        ..PrepareOpts::all()
    };
    let prepared_no_switch =
        engine::prepare_with_opts(&program, &entry, None, no_switch_opts).expect("prepare no-st");
    assert_eq!(prepared_no_switch.stats().switch_tag, 0);

    let nat_prep = native::prepare(&program, &entry).expect("native prepare");

    let expected = run_ref(&program, &entry, 240, 2_000_000);
    let (t1_out, t1_steps) = run_t1(&prepared, 240, 2_000_000);
    let (t1_no_st_out, t1_no_st_steps) = run_t1(&prepared_no_switch, 240, 2_000_000);
    let (t2_out, t2_counters) = run_t2(&nat_prep, 240, 2_000_000);

    assert_eq!(
        t1_out,
        RunOut::Val(expected.clone()),
        "T1 vs Reference mismatch"
    );
    assert_eq!(
        t1_no_st_out,
        RunOut::Val(expected.clone()),
        "T1 no-switch vs Reference mismatch"
    );
    assert_eq!(t2_out, RunOut::Val(expected), "T2 vs Reference mismatch");
    assert!(
        t1_steps < t1_no_st_steps,
        "SwitchTag should reduce T1 dispatches: with={t1_steps}, without={t1_no_st_steps}"
    );
    assert!(
        t2_counters.region_calls >= 1 && t2_counters.region_bailouts == 0,
        "expected clean T2 native region execution with SwitchTag BrTable, got {t2_counters:?}"
    );
}

#[test]
fn switch_tag_and_fast_batch_match_parity_across_all_shapes() {
    let entries = all_entry_names();
    let program = lower_source(SWITCH_SRC, &entries);
    for fn_name in ALL_ENTRIES {
        let entry = Name::new("SwitchTag.Cases", fn_name);
        let prepared = engine::prepare(&program, &entry).expect("prepare");
        verify_bytecode(&prepared).expect("verify_bytecode");
        let nat_prep = native::prepare(&program, &entry).expect("native prepare");

        let expected = run_ref(&program, &entry, 60, 2_000_000);
        let (t1_out, _) = run_t1(&prepared, 60, 2_000_000);
        let (t2_out, t2_counters) = run_t2(&nat_prep, 60, 2_000_000);

        assert_eq!(
            t1_out,
            RunOut::Val(expected.clone()),
            "{fn_name}: T1 vs Reference mismatch"
        );
        assert_eq!(
            t2_out,
            RunOut::Val(expected),
            "{fn_name}: T2 vs Reference mismatch"
        );
        assert_eq!(
            t2_counters.region_bailouts, 0,
            "{fn_name}: unexpected T2 bailout: {t2_counters:?}"
        );
    }
}

#[test]
fn fuel_exhaustion_sweep_zero_leaks_on_switch_match_and_unpack() {
    let entries = all_entry_names();
    let program = lower_source(SWITCH_SRC, &entries);
    for fn_name in [
        "eval_many",
        "eval_mixed_nested",
        "eval_shared_and_unique",
        "eval_intervening_drops",
    ] {
        let entry = Name::new("SwitchTag.Cases", fn_name);
        let prepared = engine::prepare(&program, &entry).expect("prepare");
        let nat_prep = native::prepare(&program, &entry).expect("native prepare");
        let expected = run_ref(&program, &entry, 12, 200_000);

        for budget in (0..=400).step_by(7) {
            let (t1_out, _) = run_t1(&prepared, 12, budget);
            assert!(
                t1_out == RunOut::Val(expected.clone()) || t1_out == RunOut::OutOfFuel,
                "{fn_name} T1 fuel={budget}: unexpected outcome {t1_out:?}"
            );
            let (t2_out, _) = run_t2(&nat_prep, 12, budget);
            assert!(
                t2_out == RunOut::Val(expected.clone()) || t2_out == RunOut::OutOfFuel,
                "{fn_name} T2 fuel={budget}: unexpected outcome {t2_out:?}"
            );
        }
    }
}

#[test]
fn switch_tag_verifier_rejects_malformed_tables_and_runtime_checks_kind() {
    let entries = all_entry_names();
    let program = lower_source(SWITCH_SRC, &entries);
    let entry = Name::new("SwitchTag.Cases", "eval_many");
    let base = engine::prepare(&program, &entry).expect("prepare");

    let mut bad_empty = base.clone();
    bad_empty.functions[0].instructions = vec![
        Instr::SwitchTag(Box::new(SwitchTagOp {
            object: 0,
            arms: vec![],
            default_pc: 1,
        })),
        Instr::ReturnUnit,
    ];
    bad_empty.functions[0].spans = vec![None; 2];
    assert!(verify_bytecode(&bad_empty).is_err());

    let mut bad_dup = base.clone();
    bad_dup.functions[0].instructions = vec![
        Instr::SwitchTag(Box::new(SwitchTagOp {
            object: 0,
            arms: vec![
                SwitchTagArm {
                    tag: 0,
                    arity: 0,
                    dicts: 0,
                    target_pc: 1,
                },
                SwitchTagArm {
                    tag: 0,
                    arity: 0,
                    dicts: 0,
                    target_pc: 1,
                },
            ],
            default_pc: 1,
        })),
        Instr::ReturnUnit,
    ];
    bad_dup.functions[0].spans = vec![None; 2];
    assert!(verify_bytecode(&bad_dup).is_err());

    let mut bad_tag = base.clone();
    bad_tag.functions[0].instructions = vec![
        Instr::SwitchTag(Box::new(SwitchTagOp {
            object: 0,
            arms: vec![SwitchTagArm {
                tag: bad_tag.tags.len() + 10,
                arity: 0,
                dicts: 0,
                target_pc: 1,
            }],
            default_pc: 1,
        })),
        Instr::ReturnUnit,
    ];
    bad_tag.functions[0].spans = vec![None; 2];
    assert!(verify_bytecode(&bad_tag).is_err());

    let mut non_con = base;
    let entry_code = non_con.globals[non_con.entry];
    let target_code = non_con.functions[entry_code]
        .instructions
        .iter()
        .find_map(|ins| match ins {
            Instr::Closure { code, .. } => Some(*code),
            _ => None,
        })
        .expect("entry returns closure");
    non_con.functions[target_code] = CompiledFunction {
        params: vec![0, 1],
        slots: 2,
        instructions: vec![
            Instr::SwitchTag(Box::new(SwitchTagOp {
                object: 1,
                arms: vec![SwitchTagArm {
                    tag: 0,
                    arity: 0,
                    dicts: 0,
                    target_pc: 1,
                }],
                default_pc: 1,
            })),
            Instr::Drop { src: 0 },
            Instr::Return { value: 1 },
        ],
        spans: vec![None; 3],
        reserve: None,
        block_len: Box::new([]),
        debug: FunctionDebug::default(),
    };
    non_con.recompute_block_lengths();
    non_con.rebuild_flat_tables();
    verify_bytecode(&non_con).expect("well-typed synthetic SwitchTag");
    let (out, _) = run_t1(&non_con, 42, 10_000);
    assert_eq!(
        out,
        RunOut::PatternKindCtor,
        "expected PatternKind(constructor), got {out:?}"
    );
}
