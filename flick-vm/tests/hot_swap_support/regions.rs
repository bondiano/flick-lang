//! Live Tier-2 pure region `NativeRegionCache` (`RegionInvalidator`) hot-swap tests.

use std::collections::BTreeMap;
use std::slice;

use flick_core::ir::memory::{
    Block, Exit, Function, Global, Instruction, Name, Operation, Program,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};
use flick_vm::session::{
    EvalOutcome, ExecutionTier, StepEvalOutcome, SwapBinding, SwapDefinitionsRequest, VmSession,
};
use flick_vm::tier0::HostMode;
use flick_vm::tier2;

use super::support::{add_const_program, int_ty, pure_fun, render_two_version_program};

fn pure_region_caller_program(
    helper_mod: &str,
    helper_name: &str,
    delta: i32,
    caller_mod: &str,
    caller_name: &str,
) -> Program {
    let mut prog = add_const_program(helper_mod, helper_name, delta);
    // Function `compute(x)` runs >3 instructions + calls `A.helper`, wrapped in a closure global
    // `B.apply_helper : Int -> Int` so repeated probes call it dynamically without memoizing `35`.
    prog.functions.insert(
        2,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![
                    Instruction::Drop(0),
                    Instruction::Let {
                        binding: 2,
                        value: Operation::Global(Name::new(helper_mod, helper_name)),
                    },
                    Instruction::Let {
                        binding: 3,
                        value: Operation::Apply {
                            function: 2,
                            argument: 1,
                        },
                    },
                    Instruction::Let {
                        binding: 4,
                        value: Operation::Literal(Lit::Int(2)),
                    },
                    Instruction::Let {
                        binding: 5,
                        value: Operation::Binary {
                            op: BinOp::Arith(Arith::Mul, Num::Int),
                            left: 3,
                            right: 4,
                        },
                    },
                    Instruction::Let {
                        binding: 6,
                        value: Operation::Literal(Lit::Int(1)),
                    },
                    Instruction::Let {
                        binding: 7,
                        value: Operation::Binary {
                            op: BinOp::Arith(Arith::Add, Num::Int),
                            left: 5,
                            right: 6,
                        },
                    },
                ],
                exit: Exit::Return(7),
            },
        },
    );
    prog.functions.insert(
        3,
        Function {
            params: vec![],
            body: Block {
                instructions: vec![Instruction::Let {
                    binding: 0,
                    value: Operation::Closure {
                        code: 2,
                        captures: vec![],
                    },
                }],
                exit: Exit::Return(0),
            },
        },
    );
    prog.globals.push(Global {
        name: Name::new(caller_mod, caller_name),
        initializer: 3,
    });
    prog
}

fn call_caller_phrase(
    caller_mod: &str,
    caller_name: &str,
    probe_mod: &str,
    probe_name: &str,
) -> Program {
    Program {
        functions: BTreeMap::from([(
            0,
            Function {
                params: vec![],
                body: Block {
                    instructions: vec![
                        Instruction::Let {
                            binding: 0,
                            value: Operation::Global(Name::new(caller_mod, caller_name)),
                        },
                        Instruction::Let {
                            binding: 1,
                            value: Operation::Literal(Lit::Int(7)),
                        },
                        Instruction::Let {
                            binding: 2,
                            value: Operation::Apply {
                                function: 0,
                                argument: 1,
                            },
                        },
                    ],
                    exit: Exit::Return(2),
                },
            },
        )]),
        globals: vec![Global {
            name: Name::new(probe_mod, probe_name),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    }
}

fn int_global_program(module: &str, name: &str, val: i32) -> Program {
    Program {
        functions: BTreeMap::from([(
            0,
            Function {
                params: vec![],
                body: Block {
                    instructions: vec![
                        Instruction::Let {
                            binding: 0,
                            value: Operation::Literal(Lit::Int(val)),
                        },
                        Instruction::Let {
                            binding: 1,
                            value: Operation::Literal(Lit::Int(1)),
                        },
                        Instruction::Let {
                            binding: 2,
                            value: Operation::Binary {
                                op: BinOp::Arith(Arith::Add, Num::Int),
                                left: 0,
                                right: 1,
                            },
                        },
                    ],
                    exit: Exit::Return(2),
                },
            },
        )]),
        globals: vec![Global {
            name: Name::new(module, name),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end Tier-2 + Tier-1 hot-swap cache invalidation test"
)]
fn live_region_invalidator_swaps_definition_used_by_tier2_region_and_tier1_bytecode() {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    let helper = Name::new("A", "helper");
    let caller = Name::new("B", "caller");
    let prog = pure_region_caller_program("A", "helper", 10, "B", "caller");

    assert_eq!(
        session.eval_declarations(&prog, "B", &[helper.clone(), caller.clone()], None, None),
        EvalOutcome::Declaration {
            stdout: String::new(),
        }
    );
    session.register_binding_scheme(helper.clone(), pure_fun(int_ty(), int_ty()));
    session.register_binding_scheme(caller.clone(), pure_fun(int_ty(), int_ty()));

    // Execute callers on BOTH Tier 2 (compiled pure region) and Tier 1 (fused bytecode).
    // (7 + 10) * 2 + 1 = 35.
    let probe_t2_before = call_caller_phrase("B", "caller", "Probe", "before_t2");
    assert_eq!(
        session.eval_phrase_on_tier(
            ExecutionTier::Tier2,
            &probe_t2_before,
            &Name::new("Probe", "before_t2")
        ),
        EvalOutcome::Value {
            rendered: "35".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.tier2_cache_len(), 1);
    if tier2::is_native_regions_enabled() {
        let counters = session
            .last_tier2_counters()
            .expect("tier2 counters recorded");
        assert!(
            counters.region_calls >= 1,
            "expected compiled pure region call before swap, got {counters:?}"
        );
    }

    let probe_t1_before = call_caller_phrase("B", "caller", "Probe", "before_t1");
    assert_eq!(
        session.eval_phrase_on_tier(
            ExecutionTier::Tier1,
            &probe_t1_before,
            &Name::new("Probe", "before_t1")
        ),
        EvalOutcome::Value {
            rendered: "35".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.tier1_cache_len(), 1);
    assert_eq!(session.tier2_invalidations(), 0);

    // Hot-swap `A.helper` to add 50 instead of 10: (7 + 50) * 2 + 1 = 115.
    let report = session
        .swap_definitions(SwapDefinitionsRequest::new(
            add_const_program("A", "helper", 50),
            vec![SwapBinding {
                name: helper.clone(),
                new_scheme: Some(pure_fun(int_ty(), int_ty())),
            }],
        ))
        .expect("compatible swap succeeds");
    assert!(report.bytecode_verified);
    assert_eq!(report.swapped_bindings, vec![helper.clone()]);
    assert!(report.invalidated_bindings.contains(&helper));
    assert!(report.invalidated_bindings.contains(&caller));
    assert_eq!(session.tier1_cache_len(), 0);
    assert_eq!(session.tier2_cache_len(), 0);
    assert!(session.tier2_invalidations() >= 1);

    let inv_after_swap = session.tier2_invalidations();
    // Both Tier 2 and Tier 1 immediately pick up the swapped helper and match Tier 0.
    let probe_t0_after = call_caller_phrase("B", "caller", "Probe", "after_t0");
    let t0 = session.eval_phrase_on_tier(
        ExecutionTier::Tier0,
        &probe_t0_after,
        &Name::new("Probe", "after_t0"),
    );
    assert_eq!(
        t0,
        EvalOutcome::Value {
            rendered: "115".to_owned(),
            stdout: String::new(),
        }
    );
    let probe_t2_after = call_caller_phrase("B", "caller", "Probe", "after_t2");
    assert_eq!(
        session.eval_phrase_on_tier(
            ExecutionTier::Tier2,
            &probe_t2_after,
            &Name::new("Probe", "after_t2")
        ),
        t0
    );
    assert_eq!(session.tier2_cache_len(), 1);
    assert_eq!(session.tier2_invalidations(), inv_after_swap);
    if tier2::is_native_regions_enabled() {
        let counters = session
            .last_tier2_counters()
            .expect("post-swap tier2 counters");
        assert!(
            counters.region_calls >= 1,
            "expected recompiled pure region call after swap, got {counters:?}"
        );
    }
    let probe_t1_after = call_caller_phrase("B", "caller", "Probe", "after_t1");
    assert_eq!(
        session.eval_phrase_on_tier(
            ExecutionTier::Tier1,
            &probe_t1_after,
            &Name::new("Probe", "after_t1")
        ),
        t0
    );
    assert_eq!(session.tier1_cache_len(), 1);
    assert_eq!(
        session.shutdown(),
        Ok(()),
        "zero leaks after region hot swap"
    );
}

#[test]
fn tier2_paused_pre_swap_frame_completes_old_while_post_swap_call_uses_new_and_respects_global_swap()
 {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Tier2);

    let prog = render_two_version_program(5);
    let render = Name::new("Ui", "render");
    let driver = Name::new("App", "driver");
    assert_eq!(
        session.eval_declarations(&prog, "Ui", slice::from_ref(&render), None, None),
        EvalOutcome::Declaration {
            stdout: String::new(),
        }
    );
    session.register_binding_scheme(render.clone(), pure_fun(int_ty(), int_ty()));

    let task = session
        .start_step_existing(&driver, ExecutionTier::Tier2)
        .expect("start Tier-2 driver task");
    assert!(matches!(
        session.step_eval(task, 6).expect("step into render"),
        StepEvalOutcome::Running { .. }
    ));

    session
        .swap_definitions(SwapDefinitionsRequest::new(
            add_const_program("Ui", "render", 100),
            vec![SwapBinding {
                name: render,
                new_scheme: Some(pure_fun(int_ty(), int_ty())),
            }],
        ))
        .expect("swap Ui.render");
    assert_eq!(session.tier2_cache_len(), 0);

    // Paused frame sees `(15, 110, 15)` (first call + captured closure use old `render`, second sees new `render`).
    assert_eq!(
        session
            .finish_step_eval(task)
            .expect("finish Tier-2 driver"),
        EvalOutcome::Value {
            rendered: "(15, 110, 15)".to_owned(),
            stdout: String::new(),
        }
    );

    assert_eq!(session.shutdown(), Ok(()), "zero leaks on shutdown");
}

#[test]
fn tier2_swapped_global_constant_is_immediately_observed() {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Tier2);
    let offset = Name::new("Cfg", "offset");
    let use_offset_1 = Name::new("Cfg", "compute_before");
    let use_offset_2 = Name::new("Cfg", "compute_after");
    let gprog = int_global_program("Cfg", "offset", 10);
    let make_probe = |probe_name: &Name| Program {
        functions: BTreeMap::from([(
            0,
            Function {
                params: vec![],
                body: Block {
                    instructions: vec![
                        Instruction::Let {
                            binding: 0,
                            value: Operation::Global(offset.clone()),
                        },
                        Instruction::Let {
                            binding: 1,
                            value: Operation::Literal(Lit::Int(5)),
                        },
                        Instruction::Let {
                            binding: 2,
                            value: Operation::Binary {
                                op: BinOp::Arith(Arith::Mul, Num::Int),
                                left: 0,
                                right: 1,
                            },
                        },
                        Instruction::Let {
                            binding: 3,
                            value: Operation::Literal(Lit::Int(2)),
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
            },
        )]),
        globals: vec![Global {
            name: probe_name.clone(),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    assert_eq!(
        session.eval_declarations(&gprog, "Cfg", slice::from_ref(&offset), None, None),
        EvalOutcome::Declaration {
            stdout: String::new(),
        }
    );
    session.register_binding_scheme(offset.clone(), int_ty());

    // (10 + 1) * 5 + 2 = 57.
    let probe1 = make_probe(&use_offset_1);
    assert_eq!(
        session.eval_phrase_on_tier(ExecutionTier::Tier2, &probe1, &use_offset_1),
        EvalOutcome::Value {
            rendered: "57".to_owned(),
            stdout: String::new(),
        }
    );
    session
        .swap_definitions(SwapDefinitionsRequest::new(
            int_global_program("Cfg", "offset", 20),
            vec![SwapBinding {
                name: offset.clone(),
                new_scheme: Some(int_ty()),
            }],
        ))
        .expect("swap Cfg.offset");
    // (20 + 1) * 5 + 2 = 107.
    let probe2 = make_probe(&use_offset_2);
    assert_eq!(
        session.eval_phrase_on_tier(ExecutionTier::Tier2, &probe2, &use_offset_2),
        EvalOutcome::Value {
            rendered: "107".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()), "zero leaks on shutdown");
}

#[test]
fn failed_phrase_rollback_evicts_tier1_and_tier2_prepared_caches() {
    use flick_core::ir::memory::Intrinsic;

    let make_div_phrase = |divisor: i32| Program {
        functions: BTreeMap::from([(
            0,
            Function {
                params: vec![],
                body: Block {
                    instructions: vec![
                        Instruction::Let {
                            binding: 0,
                            value: Operation::Literal(Lit::Int(42)),
                        },
                        Instruction::Let {
                            binding: 1,
                            value: Operation::Literal(Lit::Int(divisor)),
                        },
                        Instruction::Let {
                            binding: 2,
                            value: Operation::Intrinsic {
                                kind: Intrinsic::IntUnsafeDiv,
                                args: vec![0, 1],
                            },
                        },
                    ],
                    exit: Exit::Return(2),
                },
            },
        )]),
        globals: vec![Global {
            name: Name::new("Repl.Roll", "it"),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };

    let entry = Name::new("Repl.Roll", "it");
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    let fail_prog = make_div_phrase(0);
    assert!(matches!(
        session.eval_phrase_on_tier(ExecutionTier::Tier2, &fail_prog, &entry),
        EvalOutcome::Fault { .. }
    ));
    assert_eq!(session.tier2_cache_len(), 0);
    assert!(matches!(
        session.eval_phrase_on_tier(ExecutionTier::Tier1, &fail_prog, &entry),
        EvalOutcome::Fault { .. }
    ));
    assert_eq!(session.tier1_cache_len(), 0);

    // Subsequent valid phrase reusing the exact same Name must not hit stale caches.
    let ok_prog = make_div_phrase(6);
    assert_eq!(
        session.eval_phrase_on_tier(ExecutionTier::Tier2, &ok_prog, &entry),
        EvalOutcome::Value {
            rendered: "7".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()), "zero leaks on shutdown");
}

#[test]
fn unload_module_evicts_tier1_and_tier2_prepared_caches_for_module_and_dependents() {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    let helper = Name::new("A", "helper");
    let caller = Name::new("B", "caller");
    let prog = pure_region_caller_program("A", "helper", 10, "B", "caller");

    assert_eq!(
        session.eval_declarations(&prog, "B", &[helper.clone(), caller.clone()], None, None),
        EvalOutcome::Declaration {
            stdout: String::new(),
        }
    );
    let probe_t2 = call_caller_phrase("B", "caller", "Probe", "t2");
    assert_eq!(
        session.eval_phrase_on_tier(ExecutionTier::Tier2, &probe_t2, &Name::new("Probe", "t2")),
        EvalOutcome::Value {
            rendered: "35".to_owned(),
            stdout: String::new(),
        }
    );
    let probe_t1 = call_caller_phrase("B", "caller", "Probe", "t1");
    assert_eq!(
        session.eval_phrase_on_tier(ExecutionTier::Tier1, &probe_t1, &Name::new("Probe", "t1")),
        EvalOutcome::Value {
            rendered: "35".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.tier2_cache_len(), 1);
    assert_eq!(session.tier1_cache_len(), 1);

    let report = session.unload_module("A").expect("unload module A");
    assert_eq!(report.removed_globals, vec![helper]);
    assert_eq!(session.tier2_cache_len(), 0);
    assert_eq!(session.tier1_cache_len(), 0);

    // Re-evaluating the evicted dependent probe must fault instead of hitting stale caches.
    assert!(matches!(
        session.eval_existing_on_tier(ExecutionTier::Tier2, &Name::new("Probe", "t2")),
        EvalOutcome::Fault { .. }
    ));
    assert!(matches!(
        session.eval_existing_on_tier(ExecutionTier::Tier1, &Name::new("Probe", "t1")),
        EvalOutcome::Fault { .. }
    ));
    assert_eq!(session.shutdown(), Ok(()), "zero leaks on shutdown");
}
