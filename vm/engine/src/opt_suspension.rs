//! Wires the Engine preparation pipeline to the shared target-independent
//! conservative suspension analysis (`#2529`) and closed pure scalar
//! tail-resume elimination pass (`#2530`) in `flick-backend-support::suspension`.
//!
//! Gated under `PrepareOpts::shared_tail_resume` (off in `PrepareOpts::base()`,
//! so `prepare_base`, `just model-certs`, and Lean recomputation certificates
//! stay completely unaffected).

use std::borrow::Cow;
#[cfg(not(target_arch = "wasm32"))]
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[cfg(not(target_arch = "wasm32"))]
use flick_backend_support::suspension::{TailResumeConfig, optimize_typed_memory};
#[cfg(not(target_arch = "wasm32"))]
use flick_core::ir::memory::{
    self, Block, CodeId, DebugInfo, Exit, Instruction, Operation, TargetMemoryProfile,
    TypedMemoryProgram,
};
use flick_core::ir::memory::{Name, Program};

#[cfg(not(target_arch = "wasm32"))]
fn collect_block_refs<'a>(
    block: &'a Block,
    codes: &mut Vec<CodeId>,
    globals: &mut Vec<&'a Name>,
    has_handle: &mut bool,
) {
    for instr in &block.instructions {
        let Instruction::Let { value, .. } = instr else {
            continue;
        };
        match value {
            Operation::Handle { .. } => *has_handle = true,
            Operation::Closure { code, .. }
            | Operation::Task { code, .. }
            | Operation::Call { code, .. }
            | Operation::Within { code, .. }
            | Operation::WithOwnerEvidence { code, .. }
            | Operation::Loop { code, .. }
            | Operation::FunctionBoundary { code, .. }
            | Operation::GenerateStrict { code, .. }
            | Operation::GenerateLazy { code, .. } => codes.push(*code),
            Operation::Global(name) => globals.push(name),
            _ => {}
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        collect_block_refs(then_, codes, globals, has_handle);
        collect_block_refs(else_, codes, globals, has_handle);
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn reachable_slice(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
) -> Option<(BTreeSet<CodeId>, BTreeSet<Name>)> {
    let initializers: BTreeMap<&Name, CodeId> = program
        .globals
        .iter()
        .map(|g| (&g.name, g.initializer))
        .collect();
    let mut visited_codes = BTreeSet::new();
    let mut visited_globals = BTreeSet::new();
    let mut queue = VecDeque::new();
    for seed in [Some(entry), root].into_iter().flatten() {
        if let Some(&init) = initializers.get(seed) {
            visited_globals.insert(seed.clone());
            if visited_codes.insert(init) {
                queue.push_back(init);
            }
        }
    }
    let mut has_handle = false;
    let mut next_codes = Vec::new();
    let mut next_globals = Vec::new();
    while let Some(code) = queue.pop_front() {
        let Some(func) = program.functions.get(&code) else {
            continue;
        };
        next_codes.clear();
        next_globals.clear();
        collect_block_refs(
            &func.body,
            &mut next_codes,
            &mut next_globals,
            &mut has_handle,
        );
        for callee in next_codes.drain(..) {
            if visited_codes.insert(callee) {
                queue.push_back(callee);
            }
        }
        for name in next_globals.drain(..) {
            if visited_globals.insert(name.clone())
                && let Some(&init) = initializers.get(name)
                && visited_codes.insert(init)
            {
                queue.push_back(init);
            }
        }
    }
    has_handle.then_some((visited_codes, visited_globals))
}

/// Runs the shared `#2529`/`#2530` pass over only the functions reachable from
/// `entry` (and optional `root`) when that subgraph contains at least one
/// `Operation::Handle`, returning a validated rewritten [`Program`] if any
/// closed pure scalar tail-resume `Perform` sites were eliminated.
///
/// On `wasm32` (`flick-vm-wasm`), omits `flick-backend-support` to stay within
/// the browser VM bundle budget; `opt_scalar_pass` continues to optimize scalar
/// handlers there.
#[cfg(not(target_arch = "wasm32"))]
pub(super) fn optimize_shared_suspension<'a>(
    program: &'a Program,
    entry: &Name,
    root: Option<&Name>,
) -> Cow<'a, Program> {
    let Some((codes, globals)) = reachable_slice(program, entry, root) else {
        return Cow::Borrowed(program);
    };
    let slice = Program {
        functions: codes
            .iter()
            .filter_map(|c| program.functions.get(c).map(|f| (*c, f.clone())))
            .collect(),
        globals: program
            .globals
            .iter()
            .filter(|g| globals.contains(&g.name))
            .cloned()
            .collect(),
        op_spans: program
            .op_spans
            .iter()
            .filter(|((c, _), _)| codes.contains(c))
            .map(|(k, v)| (*k, *v))
            .collect(),
        op_evidence: program
            .op_evidence
            .iter()
            .filter(|((c, _), _)| codes.contains(c))
            .map(|(k, v)| (*k, v.clone()))
            .collect(),
        op_ownership: program
            .op_ownership
            .iter()
            .filter(|((c, _), _)| codes.contains(c))
            .map(|(k, v)| (*k, v.clone()))
            .collect(),
        c_structs: program.c_structs.clone(),
        sole_tags: program.sole_tags.clone(),
        no_alloc: program
            .no_alloc
            .iter()
            .filter(|n| codes.contains(&n.code))
            .cloned()
            .collect(),
        debug: DebugInfo::default(),
    };
    let mut typed = TypedMemoryProgram::new(slice, TargetMemoryProfile::target_64());
    let (_report, metrics) = optimize_typed_memory(&mut typed, &TailResumeConfig::default());
    if metrics.rewritten_performs == 0 {
        return Cow::Borrowed(program);
    }
    typed.program.debug = program.debug.clone();
    if memory::validate_program(&typed.program).is_ok() {
        Cow::Owned(typed.program)
    } else {
        Cow::Borrowed(program)
    }
}

#[cfg(target_arch = "wasm32")]
pub(super) fn optimize_shared_suspension<'a>(
    program: &'a Program,
    _entry: &Name,
    _root: Option<&Name>,
) -> Cow<'a, Program> {
    Cow::Borrowed(program)
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use std::collections::BTreeMap;

    use flick_backend_support::suspension::{
        RewriteMetrics, SuspensionReport, TailResumeConfig, optimize_typed_memory,
    };
    use flick_core::ir::memory::{
        Block, Exit, Function, Global, HandlerEffect, HandlerOperation, Instruction, Local, Name,
        Operation, Program, TargetMemoryProfile, TypedMemoryProgram, ValueRep,
    };
    use flick_core::ir::{BinOp, Lit};
    use flick_core::numeric::{Arith, Num};
    use flick_core::types::OpClass;
    use flick_vm_core::{Heap, ProgramOutcome, Value};
    use flick_vm_stdlib::HostMode;

    use crate::execute_prepared_outcome;
    use crate::opcode::{Instr, PrepareOpts, Prepared};
    use crate::prepare::{prepare_base, prepare_with_opts};

    fn inspect_shared_suspension(program: &Program) -> (SuspensionReport, RewriteMetrics) {
        let mut typed = TypedMemoryProgram::new(program.clone(), TargetMemoryProfile::target_64());
        optimize_typed_memory(&mut typed, &TailResumeConfig::default())
    }

    fn let_op(binding: Local, value: Operation) -> Instruction {
        Instruction::Let { binding, value }
    }

    /// Builds a valid Memory IR program exercising `try perform E.step(35) with | E.step v -> ...`.
    #[expect(
        clippy::too_many_lines,
        reason = "constructs validated unary-curried Memory IR handler fixture for tail vs non-tail control"
    )]
    fn build_handler_program(work_after_resume: bool) -> (Program, Name) {
        let entry = Name {
            module: "M".into(),
            name: "main".into(),
        };
        let mut functions = BTreeMap::new();

        // Code 3: inner arm `fn(env=[v_cap], resume) -> ...`
        let inner_body = if work_after_resume {
            Block {
                instructions: vec![
                    let_op(
                        2,
                        Operation::Project {
                            object: 0,
                            field: 0,
                            rep: ValueRep::Cell,
                        },
                    ),
                    Instruction::Drop(0),
                    let_op(3, Operation::Literal(Lit::Int(1))),
                    let_op(
                        4,
                        Operation::Binary {
                            op: BinOp::Arith(Arith::Add, Num::Int),
                            left: 2,
                            right: 3,
                        },
                    ),
                    let_op(
                        5,
                        Operation::Apply {
                            function: 1,
                            argument: 4,
                        },
                    ),
                    let_op(6, Operation::Literal(Lit::Int(1))),
                    let_op(
                        7,
                        Operation::Binary {
                            op: BinOp::Arith(Arith::Add, Num::Int),
                            left: 5,
                            right: 6,
                        },
                    ),
                ],
                exit: Exit::Return(7),
            }
        } else {
            Block {
                instructions: vec![
                    let_op(
                        2,
                        Operation::Project {
                            object: 0,
                            field: 0,
                            rep: ValueRep::Cell,
                        },
                    ),
                    Instruction::Drop(0),
                    let_op(3, Operation::Literal(Lit::Int(7))),
                    let_op(
                        4,
                        Operation::Binary {
                            op: BinOp::Arith(Arith::Add, Num::Int),
                            left: 2,
                            right: 3,
                        },
                    ),
                    let_op(
                        5,
                        Operation::Apply {
                            function: 1,
                            argument: 4,
                        },
                    ),
                ],
                exit: Exit::Return(5),
            }
        };
        functions.insert(
            3,
            Function {
                params: vec![0, 1],
                body: inner_body,
            },
        );

        // Code 1: outer unary arm `fn(env=[], v) -> Closure(3, [v])`
        functions.insert(
            1,
            Function {
                params: vec![0, 1],
                body: Block {
                    instructions: vec![
                        Instruction::Drop(0),
                        let_op(
                            2,
                            Operation::Closure {
                                code: 3,
                                captures: vec![1],
                            },
                        ),
                    ],
                    exit: Exit::Return(2),
                },
            },
        );

        // Code 2: handled body `fn(env=[], unit) -> perform E.step(35)`
        functions.insert(
            2,
            Function {
                params: vec![0, 1],
                body: Block {
                    instructions: vec![
                        Instruction::Drop(0),
                        Instruction::Drop(1),
                        let_op(2, Operation::Literal(Lit::Int(35))),
                        let_op(
                            3,
                            Operation::Perform {
                                effect: "E".into(),
                                op: "step".into(),
                                dicts: Vec::new(),
                                args: vec![2],
                            },
                        ),
                    ],
                    exit: Exit::Return(3),
                },
            },
        );

        // Code 0: entry `try body() with | E.step v -> arm(v)(resume)`
        functions.insert(
            0,
            Function {
                params: Vec::new(),
                body: Block {
                    instructions: vec![
                        let_op(
                            0,
                            Operation::Closure {
                                code: 2,
                                captures: Vec::new(),
                            },
                        ),
                        let_op(
                            1,
                            Operation::Closure {
                                code: 1,
                                captures: Vec::new(),
                            },
                        ),
                        let_op(
                            2,
                            Operation::Handle {
                                body: 0,
                                ret: None,
                                effects: vec![HandlerEffect {
                                    record: false,
                                    effect: "E".into(),
                                    operations: vec![HandlerOperation {
                                        name: "step".into(),
                                        class: OpClass::Control,
                                        dicts: 0,
                                        arity: 1,
                                        function: 1,
                                    }],
                                }],
                                errors: None,
                            },
                        ),
                    ],
                    exit: Exit::Return(2),
                },
            },
        );

        let program = Program {
            functions,
            globals: vec![Global {
                name: entry.clone(),
                initializer: 0,
            }],
            ..Program::default()
        };
        (program, entry)
    }

    fn count_handle_instrs(prepared: &Prepared) -> usize {
        prepared
            .functions
            .iter()
            .flat_map(|f| &f.instructions)
            .filter(|i| matches!(i, Instr::Handle { .. }))
            .count()
    }

    #[test]
    fn shared_suspension_eliminates_closed_tail_resume_and_keeps_base_untouched() {
        let (program, entry) = build_handler_program(false);
        let (_report, metrics) = inspect_shared_suspension(&program);
        assert_eq!(metrics.rewritten_performs, 1);
        assert_eq!(metrics.eliminated_handles, 1);

        let prepared_on =
            prepare_with_opts(&program, &entry, None, PrepareOpts::all()).expect("on");
        let prepared_off = prepare_with_opts(
            &program,
            &entry,
            None,
            PrepareOpts {
                shared_tail_resume: false,
                ..PrepareOpts::all()
            },
        )
        .expect("off");
        let prepared_base = prepare_base(&program, &entry, None).expect("base");

        // Shared pass eliminates Handle; prepare_base preserves Handle for Lean certificates!
        assert_eq!(count_handle_instrs(&prepared_on), 0);
        assert_eq!(count_handle_instrs(&prepared_base), 1);

        for img in [&prepared_on, &prepared_off, &prepared_base] {
            let mut heap = Heap::default();
            let res = execute_prepared_outcome(
                &mut heap,
                img,
                Vec::new(),
                100_000,
                HostMode::Deterministic,
            );
            assert!(matches!(
                res.outcome,
                ProgramOutcome::Returned(Value::Int(42))
            ));
        }
    }

    #[test]
    fn shared_suspension_preserves_nontail_work_after_resume() {
        let (program, entry) = build_handler_program(true);
        let (_report, metrics) = inspect_shared_suspension(&program);
        assert_eq!(metrics.rewritten_performs, 0);

        let prepared = prepare_with_opts(&program, &entry, None, PrepareOpts::all()).expect("prep");
        let mut heap = Heap::default();
        let res = execute_prepared_outcome(
            &mut heap,
            &prepared,
            Vec::new(),
            100_000,
            HostMode::Deterministic,
        );
        // 35 + 1 = 36, then + 1 after resume = 37
        assert!(matches!(
            res.outcome,
            ProgramOutcome::Returned(Value::Int(37))
        ));
    }
}
