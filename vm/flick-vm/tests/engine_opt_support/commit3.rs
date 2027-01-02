//! Benchmark and runtime guard fallback tests for `#981` Commit 3
//! (`GuardInlined`, `Move`, `Jump`, short pure splicing, and tail-call forwarding).

use std::collections::BTreeMap;

use flick_core::ir::memory::{
    Block, Exit, Function, Global, HandlerEffect, HandlerOperation, Instruction, Name, Operation,
    Program,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};
use flick_core::types::OpClass;
use flick_vm::engine::{self, PrepareOpts};
use flick_vm::reference::Value;

use super::{
    lower_mtl_with_bench, lower_standalone, prepare_ab, run_engine_guard_fail, run_engine_measured,
    run_reference_rendered,
};

const MTL_PLAN_BENCH_SRC: &str = r#"
module App.OptBench3 exposing (run_plan_batch)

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

const CURRIED_TAIL_BENCH_SRC: &str = r"
module CurriedTailBench exposing (run_bench)

import Int

clamp_step : Int -> Int -> Int -> Int
let clamp_step scale bias x = x * scale + bias

apply_pair : (Int -> Int) -> Int -> Int
let apply_pair f v = f (f v)

// Mutual recursion keeps `ping`/`pong` as real calls rather than a single
// `Loop`, while the unused `String` parameter drops right before the tail call
// so `opt_tail_fwd` promotes both calls to `TailCall` and reuses the frame.
ping : String -> Int -> Int -> Int
let ping tag n acc =
  if n <= 0 then acc
  else
    let next = apply_pair (clamp_step 1 3) acc
    pong tag (n - 1) (next - 5)

pong : String -> Int -> Int -> Int
let pong tag n acc =
  if n <= 0 then acc
  else
    let next = apply_pair (clamp_step 1 2) acc
    ping tag (n - 1) (next - 3)

run_bench : Int -> Int
let run_bench rounds =
  let mut i = 0
  let mut sum = 0
  while i < rounds do
    sum = sum + ping (Int.to_string i) 200 1
    i = i + 1
  sum
";

#[test]
fn commit3_short_apply_and_tail_fwd_lower_mtl_and_curried_counters() {
    let mtl_entry = Name::new("App.OptBench3", "run_plan_batch");
    let mtl_prog = lower_mtl_with_bench(Some(("OptBench3.fl", MTL_PLAN_BENCH_SRC)), &[&mtl_entry]);
    let rounds = 40;
    let expected_mtl =
        run_reference_rendered(&mtl_prog, &mtl_entry, vec![Value::Int(rounds)], 50_000_000);

    let opts_c2 = PrepareOpts {
        closed_dict_pool: true,
        closure_spec: true,
        ..PrepareOpts::fused_only()
    };
    let opts_c3 = PrepareOpts {
        short_apply: true,
        ..opts_c2
    };
    let (mtl_c2, mtl_c3) = prepare_ab(&mtl_prog, &mtl_entry, opts_c2, opts_c3);
    assert!(
        mtl_c3.stats().guard_inlined > 0,
        "expected GuardInlined sites on examples/mtl, got {:?}",
        mtl_c3.stats()
    );

    let (out_c2, heap_c2, vm_c2) =
        run_engine_measured(&mtl_c2, |_| vec![Value::Int(rounds)], 50_000_000);
    let (out_c3, heap_c3, vm_c3) =
        run_engine_measured(&mtl_c3, |_| vec![Value::Int(rounds)], 50_000_000);
    assert_eq!(out_c2, expected_mtl);
    assert_eq!(out_c3, expected_mtl);
    assert_eq!(vm_c3.guard_fallbacks, 0);

    eprintln!(
        "[#981 Commit 3 - ShortApply+TailFwd on App.Plan.plan x{rounds}]\n  \
         before (c2): allocs={} dups={} drops={} dispatches={} frames={}\n  \
         after  (c3): allocs={} dups={} drops={} dispatches={} frames={}",
        heap_c2.allocations,
        heap_c2.dups,
        heap_c2.drops,
        vm_c2.dispatches,
        vm_c2.frames,
        heap_c3.allocations,
        heap_c3.dups,
        heap_c3.drops,
        vm_c3.dispatches,
        vm_c3.frames,
    );
    assert!(
        vm_c3.frames < vm_c2.frames && vm_c3.dispatches <= vm_c2.dispatches,
        "expected Commit 3 to lower frames without increasing dispatches on mtl ({vm_c3:?} vs {vm_c2:?})"
    );

    let ct_entry = Name::new("CurriedTailBench", "run_bench");
    let ct_prog = lower_standalone(CURRIED_TAIL_BENCH_SRC, &[&ct_entry]);
    let ct_rounds = 25;
    let expected_ct =
        run_reference_rendered(&ct_prog, &ct_entry, vec![Value::Int(ct_rounds)], 50_000_000);
    let (prep_before, prep_after) = prepare_ab(&ct_prog, &ct_entry, opts_c2, opts_c3);
    let (ct_out2, heap_before, ct_vm2) =
        run_engine_measured(&prep_before, |_| vec![Value::Int(ct_rounds)], 50_000_000);
    let (ct_out3, heap_after, ct_vm3) =
        run_engine_measured(&prep_after, |_| vec![Value::Int(ct_rounds)], 50_000_000);
    assert_eq!(ct_out2, expected_ct);
    assert_eq!(ct_out3, expected_ct);
    assert_eq!(ct_vm3.guard_fallbacks, 0);

    eprintln!(
        "[#981 Commit 3 - CurriedTailBench x{ct_rounds}]\n  \
         before (c2): allocs={} dups={} drops={} dispatches={} frames={}\n  \
         after  (c3): allocs={} dups={} drops={} dispatches={} frames={}",
        heap_before.allocations,
        heap_before.dups,
        heap_before.drops,
        ct_vm2.dispatches,
        ct_vm2.frames,
        heap_after.allocations,
        heap_after.dups,
        heap_after.drops,
        ct_vm3.dispatches,
        ct_vm3.frames,
    );
    assert!(
        ct_vm3.frames < ct_vm2.frames && ct_vm3.dispatches <= ct_vm2.dispatches,
        "expected Commit 3 to lower frames on CurriedTailBench ({} vs {})",
        ct_vm3.frames,
        ct_vm2.frames,
    );
}

const MUT_VAR_TAIL_SAFETY_SRC: &str = r"
module MutVarTailSafety exposing (run_var_check)

import Int

invoke_fn : (Int -> Int) -> Int -> Int
let invoke_fn f x = f x

with_mut_var : String -> Int -> Int
let with_mut_var unused x =
  let mut local_cell = x + 1
  local_cell = local_cell + 2
  let cur = local_cell
  // `local_cell` is frame-owned (`VarMake`) and `unused` drops before the call,
  // verifying `opt_tail_fwd` + `can_tail_call` safely clean up `Var` without leaks.
  invoke_fn (+ 10) cur

run_var_check : Int
let run_var_check = with_mut_var (Int.to_string 99) 4
";

#[test]
#[allow(clippy::too_many_lines)]
fn commit3_forced_continuation_and_closure_mismatch_fallbacks() {
    // 1. Forced guard failure on `examples/mtl` (`GuardMode::ForceFail`)
    let mtl_entry = Name::new("App.OptBench3", "run_plan_batch");
    let mtl_prog = lower_mtl_with_bench(Some(("OptBench3.fl", MTL_PLAN_BENCH_SRC)), &[&mtl_entry]);
    let expected_mtl =
        run_reference_rendered(&mtl_prog, &mtl_entry, vec![Value::Int(5)], 20_000_000);
    let mtl_c3 = engine::prepare(&mtl_prog, &mtl_entry).expect("prepare mtl c3");
    let (forced_mtl, _, forced_metrics) =
        run_engine_guard_fail(&mtl_c3, |_| vec![Value::Int(5)], 20_000_000);
    assert_eq!(forced_mtl, expected_mtl);
    assert!(
        forced_metrics.guard_fallbacks > 0,
        "expected forced GuardInlined fallbacks"
    );

    // 2. Frame-owned `Var` cell safety under tail-call forwarding
    let var_entry = Name::new("MutVarTailSafety", "run_var_check");
    let var_prog = lower_standalone(MUT_VAR_TAIL_SAFETY_SRC, &[&var_entry]);
    let expected_var = run_reference_rendered(&var_prog, &var_entry, Vec::new(), 500_000);
    assert_eq!(expected_var, "17");
    let var_prep = engine::prepare(&var_prog, &var_entry).expect("prepare var_prog");
    let (out_var, _, _) = run_engine_measured(&var_prep, |_| Vec::new(), 500_000);
    assert_eq!(out_var, "17");
    let (out_var_fail, _, _) = run_engine_guard_fail(&var_prep, |_| Vec::new(), 500_000);
    assert_eq!(out_var_fail, "17");

    // 3. `OpClass::Control` `Data::Continuation` passed through `TailApply` / `Apply`:
    // fn 0 (body_fn): `[self=0, unit=1]` -> `Perform("Choose", "pick", [1])` + 10
    let body_fn = Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                Instruction::Drop(0),
                Instruction::Let {
                    binding: 2,
                    value: Operation::Perform {
                        effect: "Choose".into(),
                        op: "pick".into(),
                        dicts: Vec::new(),
                        args: vec![1],
                    },
                },
                Instruction::Let {
                    binding: 3,
                    value: Operation::Literal(Lit::Int(10)),
                },
                Instruction::Let {
                    binding: 4,
                    value: Operation::Binary {
                        op: BinOp::Arith(Arith::Add, Num::Int),
                        left: 2,
                        right: 3,
                    },
                },
            ],
            exit: Exit::Return(4),
        },
    };
    // fn 1 (arm_outer): `[self=0, arg=1]` -> returns `Closure { code: 2, captures: [] }`
    let arm_outer = Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                Instruction::Drop(0),
                Instruction::Drop(1),
                Instruction::Let {
                    binding: 2,
                    value: Operation::Closure {
                        code: 2,
                        captures: Vec::new(),
                    },
                },
            ],
            exit: Exit::Return(2),
        },
    };
    // fn 2 (arm_inner for `OpClass::Control`): `[self=0, k=1]`
    // Drops `self` after `Apply`, so `opt_tail_fwd` promotes `Apply(k, 32)` to `TailApply`
    // on `Data::Continuation`!
    let arm_inner = Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                Instruction::Let {
                    binding: 2,
                    value: Operation::Literal(Lit::Int(32)),
                },
                Instruction::Let {
                    binding: 3,
                    value: Operation::Apply {
                        function: 1,
                        argument: 2,
                    },
                },
                Instruction::Drop(0),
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
                    value: Operation::Closure {
                        code: 1,
                        captures: Vec::new(),
                    },
                },
                Instruction::Let {
                    binding: 2,
                    value: Operation::Handle {
                        body: 0,
                        effects: vec![HandlerEffect {
                            record: false,
                            effect: "Choose".into(),
                            operations: vec![HandlerOperation {
                                name: "pick".into(),
                                class: OpClass::Control,
                                dicts: 0,
                                arity: 1,
                                function: 1,
                            }],
                        }],
                        ret: None,
                        errors: None,
                    },
                },
            ],
            exit: Exit::Return(2),
        },
    };
    let cont_entry = Name::new("ContTest", "main");
    let cont_prog = Program {
        functions: BTreeMap::from([(0, body_fn), (1, arm_outer), (2, arm_inner), (3, main_fn)]),
        globals: vec![Global {
            name: cont_entry.clone(),
            initializer: 3,
        }],
        ..Program::default()
    };
    let expected_cont = run_reference_rendered(&cont_prog, &cont_entry, Vec::new(), 100_000);
    assert_eq!(expected_cont, "42");
    let cont_prep = engine::prepare(&cont_prog, &cont_entry).expect("prepare ContTest");
    let (out_cont, _, _) = run_engine_measured(&cont_prep, |_| Vec::new(), 100_000);
    assert_eq!(out_cont, "42");
    let (out_cont_fail, _, _) = run_engine_guard_fail(&cont_prep, |_| Vec::new(), 100_000);
    assert_eq!(out_cont_fail, "42");
}
