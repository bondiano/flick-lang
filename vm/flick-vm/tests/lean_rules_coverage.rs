//! Exhaustive coverage tests pinning every `flick_ir::memory` operation,
//! instruction, exit, and intrinsic to its exact Lean rule in
//! `formal/Formal/MemoryMachine/Syntax.lean` (#979).

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use flick_core::ir::memory::{
    ArenaIntrinsic, Block, Exit, ForeignCallSpec, Function, Global, Instruction, Intrinsic,
    ListCallbackIntrinsic, LocalArrayIntrinsic, Name, Operation, Program, ValueRep, WireHint,
};
use flick_core::ir::{Adapter, BinOp, ForeignMode, Lit, Pat};
use flick_core::numeric::Num;
use flick_vm::reference::{
    Heap, LeanRule, ProgramOutcome, Value, execute_program_traced, lean_rule_for_exit,
    lean_rule_for_instruction, lean_rule_for_intrinsic, lean_rule_for_operation,
};

fn parse_lean_inductive_ctors(source: &str, type_name: &str) -> BTreeSet<String> {
    let header = format!("inductive {type_name} where");
    let mut in_block = false;
    let mut ctors = BTreeSet::new();
    for line in source.lines() {
        let trimmed = line.trim();
        if !in_block {
            if trimmed == header {
                in_block = true;
            }
            continue;
        }
        if trimmed.starts_with("deriving ") || trimmed.starts_with("end ") {
            break;
        }
        if let Some(rest) = trimmed.strip_prefix("| ")
            && let Some(ident) = rest.split_whitespace().next()
        {
            ctors.insert(ident.to_owned());
        }
    }
    ctors
}

/// Exhaustive sample list of all `flick_ir::memory::Operation` variants.
#[expect(clippy::too_many_lines, reason = "constructs every Operation variant")]
fn all_operation_samples() -> Vec<Operation> {
    let dummy_spec = Box::new(ForeignCallSpec {
        module: "M".into(),
        source_dir: None,
        from: None,
        name: "f".into(),
        mode: ForeignMode::Pure,
        dicts: 0,
        arity: 0,
        taken: 0,
        runtime: false,
        has_catch: false,
        adapter: Adapter::default(),
        arg_hints: vec![],
        result_hint: WireHint::default(),
        remaining_stages: vec![],
        native_abi: None,
        decl_span: None,
    });
    vec![
        Operation::Literal(Lit::Unit),
        Operation::Construct {
            tag: "T".into(),
            fields: vec![],
            rep: ValueRep::Cell,
            layout: None,
        },
        Operation::ConstructWithDicts {
            tag: "T".into(),
            fields: vec![],
            dicts: vec![],
            rep: ValueRep::Cell,
            layout: None,
        },
        Operation::Project {
            object: 0,
            field: 0,
            rep: ValueRep::Cell,
        },
        Operation::Record {
            fields: vec![],
            rep: ValueRep::Cell,
        },
        Operation::Field {
            object: 0,
            field: "x".into(),
        },
        Operation::FieldSlot {
            object: 0,
            field: "x".into(),
            slot: 0,
        },
        Operation::Match {
            object: 0,
            pattern: Box::new(Pat::Wild),
            rep: ValueRep::Cell,
        },
        Operation::Update {
            object: 0,
            fields: vec![],
        },
        Operation::Closure {
            code: 0,
            captures: vec![],
        },
        Operation::Task {
            code: 0,
            captures: vec![],
        },
        Operation::Await(0),
        Operation::Apply {
            function: 0,
            argument: 1,
        },
        Operation::Call {
            code: 0,
            args: vec![],
        },
        Operation::Within {
            owner: 0,
            code: 0,
            args: vec![],
        },
        Operation::ReadOwnerEvidence,
        Operation::WithOwnerEvidence {
            owner: 0,
            code: 0,
            args: vec![],
        },
        Operation::Global(Name::new("M", "g")),
        Operation::Binary {
            op: BinOp::And,
            left: 0,
            right: 1,
        },
        Operation::Not(0),
        Operation::Neg {
            num: Num::Int,
            value: 0,
        },
        Operation::Intrinsic {
            kind: Intrinsic::Show,
            args: vec![0],
        },
        Operation::DropReuse(0),
        Operation::Reuse {
            object: 0,
            tag: "T".into(),
            fields: vec![],
            rep: ValueRep::Cell,
            layout: None,
        },
        Operation::ReuseWithDicts {
            object: 0,
            tag: "T".into(),
            fields: vec![],
            dicts: vec![],
            rep: ValueRep::Cell,
            layout: None,
        },
        Operation::ReuseRecord {
            object: 0,
            fields: vec![],
        },
        Operation::BoxAggregate {
            value: 0,
            layout: None,
        },
        Operation::UnboxBorrow { object: 0 },
        Operation::UnboxConsume { object: 0 },
        Operation::Handle {
            body: 0,
            effects: vec![],
            ret: None,
            errors: None,
        },
        Operation::Perform {
            effect: "E".into(),
            op: "o".into(),
            dicts: vec![],
            args: vec![],
        },
        Operation::ServiceTag("S".into()),
        Operation::Dictionary { entries: vec![] },
        Operation::Method {
            dictionary: 0,
            field: "m".into(),
        },
        Operation::Structure {
            object: 0,
            expected: 0,
        },
        Operation::RecoveryResult { selected: None },
        Operation::VarMake(0),
        Operation::VarGet(0),
        Operation::VarSet { var: 0, value: 1 },
        Operation::Loop {
            id: "l".into(),
            code: 0,
            args: vec![],
        },
        Operation::LoopExit {
            id: "l".into(),
            value: None,
        },
        Operation::FunctionBoundary {
            code: 0,
            args: vec![],
        },
        Operation::UnwrapOption(0),
        Operation::GenerateStrict {
            code: 0,
            args: vec![],
        },
        Operation::GenerateLazy {
            code: 0,
            captures: vec![],
            limit: None,
            sync: true,
        },
        Operation::Yield(0),
        Operation::SeqOpen(0),
        Operation::SeqNext(0),
        Operation::Label("a".into()),
        Operation::ForeignCall {
            spec: dummy_spec,
            args: vec![],
        },
    ]
}

/// Compile-time exhaustiveness guard: adding any new `Operation` variant without
/// updating this match (and `lean_rule_for_operation`) fails compilation.
fn assert_exhaustive_operation_variant(op: &Operation) -> &'static str {
    let rule = lean_rule_for_operation(op);
    match op {
        Operation::Literal(_)
        | Operation::Construct { .. }
        | Operation::ConstructWithDicts { .. }
        | Operation::Project { .. }
        | Operation::Record { .. }
        | Operation::Field { .. }
        | Operation::FieldSlot { .. }
        | Operation::Match { .. }
        | Operation::Update { .. }
        | Operation::Closure { .. }
        | Operation::Task { .. }
        | Operation::Await(_)
        | Operation::Apply { .. }
        | Operation::Call { .. }
        | Operation::Within { .. }
        | Operation::ReadOwnerEvidence
        | Operation::WithOwnerEvidence { .. }
        | Operation::Global(_)
        | Operation::Binary { .. }
        | Operation::Not(_)
        | Operation::Neg { .. }
        | Operation::Intrinsic { .. }
        | Operation::DropReuse(_)
        | Operation::Reuse { .. }
        | Operation::ReuseWithDicts { .. }
        | Operation::ReuseRecord { .. }
        | Operation::BoxAggregate { .. }
        | Operation::UnboxBorrow { .. }
        | Operation::UnboxConsume { .. }
        | Operation::Handle { .. }
        | Operation::Perform { .. }
        | Operation::ServiceTag(_)
        | Operation::Dictionary { .. }
        | Operation::Method { .. }
        | Operation::Structure { .. }
        | Operation::RecoveryResult { .. }
        | Operation::VarMake(_)
        | Operation::VarGet(_)
        | Operation::VarSet { .. }
        | Operation::Loop { .. }
        | Operation::LoopExit { .. }
        | Operation::FunctionBoundary { .. }
        | Operation::UnwrapOption(_)
        | Operation::GenerateStrict { .. }
        | Operation::GenerateLazy { .. }
        | Operation::Yield(_)
        | Operation::SeqOpen(_)
        | Operation::SeqNext(_)
        | Operation::Label(_)
        | Operation::ForeignCall { .. } => rule.as_lean_name(),
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive op/instr/exit/intrinsic cross-check"
)]
fn every_memory_ir_operation_has_a_lean_rule_and_matches_lean_syntax() {
    let syntax_path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../formal/Formal/MemoryMachine/Syntax.lean");
    let lean_src = fs::read_to_string(&syntax_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", syntax_path.display()));

    let lean_rules = parse_lean_inductive_ctors(&lean_src, "RuleName");
    let rust_rules: BTreeSet<String> = LeanRule::ALL
        .iter()
        .map(|r| r.as_lean_name().to_owned())
        .collect();
    assert_eq!(
        rust_rules, lean_rules,
        "Rust LeanRule::ALL and Lean RuleName enum must match 1-to-1"
    );

    let lean_mem_ops = parse_lean_inductive_ctors(&lean_src, "MemOp");
    let samples = all_operation_samples();
    assert_eq!(
        samples.len(),
        lean_mem_ops.len(),
        "Every flick_ir::memory::Operation variant must have a matching Lean MemOp constructor"
    );

    for op in &samples {
        let name = assert_exhaustive_operation_variant(op);
        assert!(
            lean_rules.contains(name),
            "rule {name:?} for {op:?} missing from Lean RuleName"
        );
    }

    for instr in [
        Instruction::Let {
            binding: 0,
            value: Operation::Literal(Lit::Unit),
        },
        Instruction::Dup(0),
        Instruction::Drop(0),
    ] {
        let name = lean_rule_for_instruction(&instr).as_lean_name();
        assert!(lean_rules.contains(name), "missing instr rule {name}");
    }

    for (exit, taken) in [
        (Exit::Return(0), false),
        (
            Exit::Branch {
                condition: 0,
                then_: Box::new(Block {
                    instructions: vec![],
                    exit: Exit::Return(0),
                }),
                else_: Box::new(Block {
                    instructions: vec![],
                    exit: Exit::Return(0),
                }),
            },
            true,
        ),
        (
            Exit::Branch {
                condition: 0,
                then_: Box::new(Block {
                    instructions: vec![],
                    exit: Exit::Return(0),
                }),
                else_: Box::new(Block {
                    instructions: vec![],
                    exit: Exit::Return(0),
                }),
            },
            false,
        ),
    ] {
        let name = lean_rule_for_exit(&exit, taken).as_lean_name();
        assert!(lean_rules.contains(name), "missing exit rule {name}");
    }

    for kind in [
        Intrinsic::LocalArray(LocalArrayIntrinsic::Store),
        Intrinsic::RefMake,
        Intrinsic::RefGet,
        Intrinsic::RefSet,
        Intrinsic::RefModify,
        Intrinsic::RefSame,
        Intrinsic::ScopeRun,
        Intrinsic::ScopeCurrent,
        Intrinsic::ScopeAddFinalizer,
        Intrinsic::ScopeAddFinalizerExit,
        Intrinsic::ScopeAddClose,
        Intrinsic::AcquireRelease,
        Intrinsic::Bracket,
        Intrinsic::Uninterruptible,
        Intrinsic::ArenaMake,
        Intrinsic::ArenaAlloc,
        Intrinsic::ArenaGet,
        Intrinsic::Arena(ArenaIntrinsic::Write),
        Intrinsic::Raise,
        Intrinsic::Try,
        Intrinsic::FromResult,
        Intrinsic::MatchFail,
        Intrinsic::EffectExit,
        Intrinsic::EffectDie,
        Intrinsic::EffectCatchDefect,
        Intrinsic::FailureRethrow,
        Intrinsic::LazyMake,
        Intrinsic::LazyMakeLocal,
        Intrinsic::LazyForce,
        Intrinsic::LayerSucceed,
        Intrinsic::LayerRun,
        Intrinsic::LayerMerge,
        Intrinsic::PrintLine,
        Intrinsic::Show,
        Intrinsic::ListSortBy,
        Intrinsic::ListCallback(ListCallbackIntrinsic::MapIndexed),
    ] {
        let name = lean_rule_for_intrinsic(kind).as_lean_name();
        assert!(lean_rules.contains(name), "missing intrinsic rule {name}");
    }
}

#[test]
fn reference_emits_continuous_step_trace_with_lean_rules() {
    let mut program = Program::default();
    program.functions.insert(
        0,
        Function {
            params: vec![],
            body: Block {
                instructions: vec![
                    Instruction::Let {
                        binding: 0,
                        value: Operation::Literal(Lit::Bool(true)),
                    },
                    Instruction::Let {
                        binding: 1,
                        value: Operation::Literal(Lit::Int(42)),
                    },
                ],
                exit: Exit::Branch {
                    condition: 0,
                    then_: Box::new(Block {
                        instructions: vec![],
                        exit: Exit::Return(1),
                    }),
                    else_: Box::new(Block {
                        instructions: vec![
                            Instruction::Drop(1),
                            Instruction::Let {
                                binding: 2,
                                value: Operation::Literal(Lit::Int(0)),
                            },
                        ],
                        exit: Exit::Return(2),
                    }),
                },
            },
        },
    );
    let entry = Name::new("Test", "main");
    program.globals.push(Global {
        name: entry.clone(),
        initializer: 0,
    });

    let mut heap = Heap::new();
    let (report, trace) = execute_program_traced(&mut heap, &program, &entry, vec![], 10_000);
    let ProgramOutcome::Returned(val) = report.outcome else {
        panic!("expected Returned, got {:?}", report.outcome);
    };
    assert_eq!(val, Value::Int(42));
    assert_eq!(heap.finish().expect("zero leaks").live_objects, 0);

    let rules: Vec<LeanRule> = trace.events.iter().map(|e| e.rule).collect();
    assert_eq!(
        rules,
        vec![
            LeanRule::OpLiteral,
            LeanRule::OpLiteral,
            LeanRule::ExitBranchTrue,
            LeanRule::ExitReturn,
            LeanRule::HaltOk,
        ]
    );
    for pair in trace.events.windows(2) {
        assert_eq!(pair[0].frame_after, pair[1].frame_before);
        assert_eq!(pair[0].owner_after, pair[1].owner_before);
        assert_eq!(pair[0].handler_after, pair[1].handler_before);
        assert_eq!(pair[0].fiber_after, pair[1].fiber_before);
    }
    let lean = trace.to_lean_theorem("test_branch_trace");
    assert!(lean.contains(".op_literal"));
    assert!(lean.contains(".exit_branch_true"));
    assert!(lean.contains(".halt_ok"));
}

/// The Lean base translation `Flick.Bytecode.transOp` has its own case for
/// every `MemOp` constructor and no catch-all, so a new memory IR operation
/// fails the Lean build until it has a translation case.
#[test]
fn every_memory_ir_operation_has_a_lean_translation_case() {
    let formal = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../formal/Formal");
    let syntax = fs::read_to_string(formal.join("MemoryMachine/Syntax.lean"))
        .expect("read MemoryMachine/Syntax.lean");
    let translate = fs::read_to_string(formal.join("Bytecode/Translate.lean"))
        .expect("read Bytecode/Translate.lean");
    let body: Vec<&str> = translate
        .lines()
        .skip_while(|line| !line.starts_with("def transOp "))
        .skip(1)
        .take_while(|line| !line.is_empty())
        .collect();
    let arms: Vec<&str> = body
        .iter()
        .filter_map(|line| line.strip_prefix("  | "))
        .collect();
    assert!(
        arms.iter().all(|arm| arm.starts_with('.')),
        "transOp must not have a catch-all case: {arms:?}"
    );
    let cases: BTreeSet<String> = arms
        .iter()
        .filter_map(|arm| arm[1..].split_whitespace().next())
        .map(str::to_owned)
        .collect();
    assert_eq!(cases, parse_lean_inductive_ctors(&syntax, "MemOp"));
}
