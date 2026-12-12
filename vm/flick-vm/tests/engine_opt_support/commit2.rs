//! Benchmark and runtime guard fallback tests for `#981` Commit 2
//! (`ClosureSpec`: known-capture specialization and hoisted dictionary entries).

use std::collections::BTreeMap;
use std::slice;

use flick_core::ir::memory::{
    Block, DictionaryEntry, Exit, Function, Global, Instruction, Name, Operation, Program, ValueRep,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};
use flick_vm::engine::{self, PrepareOpts};
use flick_vm::reference::{HostMode, Value};
use flick_vm::session::{EvalOutcome, ExecutionTier, VmSession};

use super::{
    lower_mtl_with_bench, lower_standalone, prepare_ab, run_engine_guard_fail, run_engine_measured,
    run_reference_rendered,
};

const MTL_PLAN_BENCH_SRC: &str = r#"
module App.OptBench exposing (run_plan_batch)

import App.Plan as Plan

run_plan_batch : Int -> Int
let run_plan_batch rounds =
  let cfg = { budget = 60.0; overhead = 0.0 }
  let items = ["docs", "tests", "lint"]
  let mut i = 0
  let mut ok_count = 0
  while i < rounds do
    match Plan.plan cfg items with
    | (Some _, _) ->
      ok_count = ok_count + 1
    | (None, _) -> ()
    i = i + 1
  ok_count
"#;

const POLY_DYN_HOIST_SRC: &str = r#"
module PolyDynHoist exposing (Weight(..), sum_weighted, run_dyn)

import List

class Weight a =
  weight : a -> Int
  bonus : a -> Int -> Int

instance Weight Int =
  let weight x = x + 2
  let bonus _ b = b + 1

instance Weight String =
  let weight _ = 5
  let bonus _ b = b + 3

fold_list : (Int -> a -> Int) -> Int -> List a -> Int
let rec fold_list step acc xs =
  match xs with
  | [] -> acc
  | [head, ...tail] -> fold_list step (step acc head) tail

// `sum_weighted` is called polymorphically at two distinct types so its
// dictionary parameter stays dynamic at runtime, exercising `ClosureSpec`
// dictionary-entry hoisting across calls.
sum_weighted : Weight a => List a -> Int
let sum_weighted xs =
  fold_list (bonus _2 _1 + weight _2) 0 xs

run_dyn : Int -> Int
let run_dyn rounds =
  let nums = List.range 0 50
  let words = ["a", "b", "c", "d", "e"]
  let mut i = 0
  let mut total = 0
  while i < rounds do
    total = total + sum_weighted nums + sum_weighted words
    i = i + 1
  total
"#;

#[test]
fn commit2_closure_spec_lowers_mtl_and_polymorphic_fold_counters() {
    let mtl_entry = Name::new("App.OptBench", "run_plan_batch");
    let mtl_prog = lower_mtl_with_bench(Some(("OptBench.fl", MTL_PLAN_BENCH_SRC)), &[&mtl_entry]);
    let rounds = 40;
    let expected_mtl =
        run_reference_rendered(&mtl_prog, &mtl_entry, vec![Value::Int(rounds)], 50_000_000);

    let opts_c1 = PrepareOpts {
        closed_dict_pool: true,
        ..PrepareOpts::fused_only()
    };
    let opts_c2 = PrepareOpts {
        closure_spec: true,
        ..opts_c1
    };
    let (mtl_c1, mtl_c2) = prepare_ab(&mtl_prog, &mtl_entry, opts_c1, opts_c2);
    assert!(
        mtl_c2.stats().spec_functions > 0,
        "expected specialized closure functions on examples/mtl, got {:?}",
        mtl_c2.stats()
    );

    let (out_c1, heap_c1, vm_c1) =
        run_engine_measured(&mtl_c1, |_| vec![Value::Int(rounds)], 50_000_000);
    let (out_c2, heap_c2, vm_c2) =
        run_engine_measured(&mtl_c2, |_| vec![Value::Int(rounds)], 50_000_000);
    assert_eq!(out_c1, expected_mtl);
    assert_eq!(out_c2, expected_mtl);
    assert_eq!(vm_c2.guard_fallbacks, 0);

    eprintln!(
        "[#981 Commit 2 - ClosureSpec on App.Plan.plan x{rounds}]\n  \
         before (c1): allocs={} dups={} drops={} dispatches={} frames={}\n  \
         after  (c2): allocs={} dups={} drops={} dispatches={} frames={}",
        heap_c1.allocations,
        heap_c1.dups,
        heap_c1.drops,
        vm_c1.dispatches,
        vm_c1.frames,
        heap_c2.allocations,
        heap_c2.dups,
        heap_c2.drops,
        vm_c2.dispatches,
        vm_c2.frames,
    );

    assert!(heap_c2.dups < heap_c1.dups);
    assert!(heap_c2.drops < heap_c1.drops);
    assert!(vm_c2.dispatches < vm_c1.dispatches);

    let (out_fb, _, vm_fb) =
        run_engine_guard_fail(&mtl_c2, |_| vec![Value::Int(rounds)], 50_000_000);
    assert_eq!(out_fb, expected_mtl);
    assert!(vm_fb.guard_fallbacks > 0);

    // Dynamic dictionary-entry hoisting across calls (`ClosureSpec.hoisted`).
    let dyn_entry = Name::new("PolyDynHoist", "run_dyn");
    let dyn_prog = lower_standalone(POLY_DYN_HOIST_SRC, &[&dyn_entry]);
    let dyn_rounds = 20;
    let expected_dyn = run_reference_rendered(
        &dyn_prog,
        &dyn_entry,
        vec![Value::Int(dyn_rounds)],
        50_000_000,
    );
    let (dyn_c1, dyn_c2) = prepare_ab(&dyn_prog, &dyn_entry, opts_c1, opts_c2);
    assert!(
        dyn_c2.stats().closure_spec > 0,
        "expected ClosureSpec instructions on polymorphic fold, got {:?}",
        dyn_c2.stats()
    );
    let (d_out1, d_heap1, d_vm1) =
        run_engine_measured(&dyn_c1, |_| vec![Value::Int(dyn_rounds)], 50_000_000);
    let (d_out2, d_heap2, d_vm2) =
        run_engine_measured(&dyn_c2, |_| vec![Value::Int(dyn_rounds)], 50_000_000);
    assert_eq!(d_out1, expected_dyn);
    assert_eq!(d_out2, expected_dyn);
    assert_eq!(d_vm2.guard_fallbacks, 0);

    eprintln!(
        "[#981 Commit 2 - ClosureSpec dynamic hoist on PolyDynHoist x{dyn_rounds}]\n  \
         before (c1): allocs={} dups={} drops={} dispatches={} frames={}\n  \
         after  (c2): allocs={} dups={} drops={} dispatches={} frames={}",
        d_heap1.allocations,
        d_heap1.dups,
        d_heap1.drops,
        d_vm1.dispatches,
        d_vm1.frames,
        d_heap2.allocations,
        d_heap2.dups,
        d_heap2.drops,
        d_vm2.dispatches,
        d_vm2.frames,
    );
    assert!(d_vm2.dispatches < d_vm1.dispatches);
    assert!(d_heap2.dups < d_heap1.dups);
    assert!(d_heap2.drops < d_heap1.drops);

    let (d_fb, _, d_vm_fb) =
        run_engine_guard_fail(&dyn_c2, |_| vec![Value::Int(dyn_rounds)], 50_000_000);
    assert_eq!(d_fb, expected_dyn);
    assert!(d_vm_fb.guard_fallbacks > 0);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "covers natural Getter fallback and session closure escape across tiers"
)]
fn commit2_closure_spec_getter_and_session_escape_fallbacks() {
    let getter_fn = Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                Instruction::Drop(0),
                Instruction::Drop(1),
                Instruction::Let {
                    binding: 2,
                    value: Operation::Literal(Lit::Int(77)),
                },
            ],
            exit: Exit::Return(2),
        },
    };
    let callee_fn = Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                Instruction::Let {
                    binding: 2,
                    value: Operation::Project {
                        object: 0,
                        field: 0,
                        rep: ValueRep::Cell,
                    },
                },
                Instruction::Drop(0),
                Instruction::Let {
                    binding: 3,
                    value: Operation::Method {
                        dictionary: 2,
                        field: "val".to_owned(),
                    },
                },
                Instruction::Drop(2),
                Instruction::Let {
                    binding: 4,
                    value: Operation::Binary {
                        op: BinOp::Arith(Arith::Add, Num::Int),
                        left: 3,
                        right: 1,
                    },
                },
            ],
            exit: Exit::Return(4),
        },
    };
    let invoke_fn = Function {
        params: vec![0],
        body: Block {
            instructions: vec![
                Instruction::Let {
                    binding: 1,
                    value: Operation::Closure {
                        code: 1,
                        captures: vec![0],
                    },
                },
                Instruction::Let {
                    binding: 2,
                    value: Operation::Literal(Lit::Int(5)),
                },
                Instruction::Let {
                    binding: 3,
                    value: Operation::Apply {
                        function: 1,
                        argument: 2,
                    },
                },
            ],
            exit: Exit::Return(3),
        },
    };
    let main_fn = Function {
        params: Vec::new(),
        body: Block {
            instructions: vec![
                Instruction::Let {
                    binding: 0,
                    value: Operation::Closure {
                        code: 0,
                        captures: Vec::new(),
                    },
                },
                Instruction::Let {
                    binding: 1,
                    value: Operation::Dictionary {
                        entries: vec![("val".to_owned(), DictionaryEntry::Getter(0))],
                    },
                },
                Instruction::Let {
                    binding: 2,
                    value: Operation::Call {
                        code: 2,
                        args: vec![1],
                    },
                },
                // Second call passes a `Value`-entry dictionary so `"val"` is a
                // mixed Value/Getter field and `ClosureSpec` hoists `"val"`,
                // hitting on the Value dictionary and naturally falling back on
                // the Getter dictionary above.
                Instruction::Let {
                    binding: 3,
                    value: Operation::Literal(Lit::Int(10)),
                },
                Instruction::Let {
                    binding: 4,
                    value: Operation::Dictionary {
                        entries: vec![("val".to_owned(), DictionaryEntry::Value(3))],
                    },
                },
                Instruction::Let {
                    binding: 5,
                    value: Operation::Call {
                        code: 2,
                        args: vec![4],
                    },
                },
                Instruction::Let {
                    binding: 6,
                    value: Operation::Binary {
                        op: BinOp::Arith(Arith::Add, Num::Int),
                        left: 2,
                        right: 5,
                    },
                },
            ],
            exit: Exit::Return(6),
        },
    };
    let entry = Name::new("GetterSpec", "main");
    let prog = Program {
        functions: BTreeMap::from([(0, getter_fn), (1, callee_fn), (2, invoke_fn), (3, main_fn)]),
        globals: vec![Global {
            name: entry.clone(),
            initializer: 3,
        }],
        ..Program::default()
    };
    let expected = run_reference_rendered(&prog, &entry, Vec::new(), 100_000);
    assert_eq!(expected, "97");
    let prep = engine::prepare(&prog, &entry).expect("prepare GetterSpec");
    assert!(prep.stats().closure_spec > 0);
    let (out, _, metrics) = run_engine_measured(&prep, |_| Vec::new(), 100_000);
    assert_eq!(out, "97");
    assert!(
        metrics.guard_fallbacks > 0,
        "expected natural Getter fallback on ClosureSpec"
    );

    // Specialized closure escaping into `VmSession` persistent globals remains
    // callable in subsequent phrases on both `Engine` and `Reference`.
    let esc_src = r"
module SessionEsc exposing (Tag(..), saved_fn, call_saved)
class Tag a =
  tag_num : a -> Int
instance Tag Int =
  let tag_num x = x + 100
make_adder : Tag a => Int -> (a -> Int)
let make_adder k = fun x -> tag_num x + k
saved_fn : Int -> Int
let saved_fn = make_adder 23
call_saved : Int
let call_saved = saved_fn 7
";
    let saved_name = Name::new("SessionEsc", "saved_fn");
    let call_name = Name::new("SessionEsc", "call_saved");
    let esc_prog = lower_standalone(esc_src, &[&saved_name, &call_name]);
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Engine);
    let _ = session.eval_declarations(
        &esc_prog,
        "SessionEsc",
        slice::from_ref(&saved_name),
        None,
        None,
    );
    session.set_tier(ExecutionTier::Reference);
    let res_t0 = session.eval_phrase(&esc_prog, &call_name, None, false, None);
    assert_eq!(
        res_t0,
        EvalOutcome::Value {
            rendered: "130".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()));
}
