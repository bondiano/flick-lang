//! Every tier 1 instruction maps to a constructor of the Lean `BInstr`, and
//! every `BInstr` constructor stands for some tier 1 instruction.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use flick_core::ir::memory::{
    AsyncIntrinsic, CliIntrinsic, HostServiceIntrinsic, Intrinsic, LayerIntrinsic, Name, ValueRep,
};
use flick_core::ir::{BinOp, Pat};
use flick_core::numeric::Num;
use flick_core::types::OpClass;

use super::lean_cert_instr::instr;
use super::lean_cert_ir::LeanIds;
use super::opcode::{CompiledHandlerOp, Immediate, Instr, Prepared, PreparedOp, ValueSource};

fn lean_constructors(source: &str, type_name: &str) -> BTreeSet<String> {
    let header = format!("inductive {type_name} where");
    source
        .lines()
        .skip_while(|line| line.trim() != header)
        .skip(1)
        .take_while(|line| !line.trim().starts_with("deriving "))
        .filter_map(|line| line.trim().strip_prefix("| "))
        .filter_map(|rest| rest.split_whitespace().next().map(str::to_owned))
        .collect()
}

fn image() -> Prepared {
    Prepared {
        functions: Vec::new(),
        record_read_sites: 0,
        ir_codes: vec![7],
        code_indices: BTreeMap::new(),
        globals: vec![0],
        global_names: vec![Name::new("M", "g")],
        entry: 0,
        root: None,
        tags: vec!["T".into()],
        dictionary_fields: vec!["d".into()],
        loops: vec!["l".into()],
        operations: vec![PreparedOp {
            effect: "E".into(),
            op: "o".into(),
            console_fallback: None,
        }],
        native_calls: Vec::new(),
    }
}

/// One instruction of every variant; the match below keeps the list complete.
#[allow(clippy::too_many_lines)]
fn samples() -> Vec<Instr> {
    let slot = ValueSource::Slot(1);
    let pattern = || Box::new(Pat::Wild);
    let samples = vec![
        Instr::Literal {
            dst: 0,
            value: Immediate::Int(-1),
        },
        Instr::String {
            dst: 0,
            value: "s".into(),
        },
        Instr::BigInt {
            dst: 0,
            value: "1".into(),
        },
        Instr::Label {
            dst: 0,
            value: "a".into(),
        },
        Instr::ServiceTag {
            dst: 0,
            key: "k".into(),
        },
        Instr::ReadOwnerEvidence { dst: 0 },
        Instr::Dup { src: 1, dst: 0 },
        Instr::Drop { src: 1 },
        Instr::Binary {
            dst: 0,
            op: BinOp::Concat,
            left: 1,
            right: 2,
        },
        Instr::Compute {
            dst: 0,
            op: BinOp::Concat,
            left: slot,
            right: ValueSource::Cell(2),
        },
        Instr::Not { dst: 0, src: 1 },
        Instr::Neg {
            dst: 0,
            num: Num::Int,
            src: 1,
        },
        Instr::Primitive {
            dst: 0,
            kind: Intrinsic::StringLength,
            args: vec![1],
        },
        Instr::StringPredicate {
            dst: 0,
            kind: Intrinsic::StringIncludes,
            needle: 1,
            subject: 2,
        },
        Instr::HostIntrinsic {
            dst: 0,
            kind: Intrinsic::Show,
            src: 1,
        },
        Instr::HostService {
            dst: 0,
            op: HostServiceIntrinsic::FileOpen,
            args: vec![1],
        },
        Instr::Cli {
            dst: 0,
            op: CliIntrinsic::Command,
            args: vec![1],
        },
        Instr::Construct {
            dst: 0,
            tag: 0,
            fields: vec![1],
            dicts: vec![],
            rep: ValueRep::Cell,
            layout: None,
        },
        Instr::DropReuse { dst: 0, object: 1 },
        Instr::Reuse {
            dst: 0,
            object: 1,
            tag: 0,
            fields: vec![],
            dicts: vec![],
            layout: None,
        },
        Instr::ReuseRecord {
            dst: 0,
            object: 1,
            fields: vec![("x".into(), 2)],
        },
        Instr::BoxAggregate {
            dst: 0,
            value: 1,
            layout: None,
        },
        Instr::UnboxBorrow { dst: 0, object: 1 },
        Instr::UnboxConsume { dst: 0, object: 1 },
        Instr::Project {
            dst: 0,
            object: 1,
            field: 0,
        },
        Instr::ProjectOwned {
            dst: 0,
            object: 1,
            field: 0,
        },
        Instr::Record {
            dst: 0,
            fields: vec![],
        },
        Instr::Field {
            site: 0,
            dst: 0,
            object: 1,
            field: "x".into(),
        },
        Instr::FieldSlot {
            dst: 0,
            object: 1,
            field: "x".into(),
            slot: 0,
        },
        Instr::Update {
            dst: 0,
            object: 1,
            labels: vec!["x".into()],
            values: vec![2],
        },
        Instr::Match {
            dst: 0,
            object: 1,
            pattern: pattern(),
        },
        Instr::MatchFlag {
            dst: 0,
            object: 1,
            pattern: pattern(),
        },
        Instr::MatchBranch {
            object: 1,
            pattern: pattern(),
            then_pc: 2,
            else_pc: 3,
        },
        Instr::Closure {
            dst: 0,
            code: 0,
            captures: vec![],
        },
        Instr::Apply {
            dst: 0,
            function: 1,
            argument: 2,
        },
        Instr::TailApply {
            dst: 0,
            function: 1,
            argument: 2,
        },
        Instr::Call {
            dst: 0,
            code: 0,
            args: vec![],
        },
        Instr::TailCall {
            dst: 0,
            code: 0,
            args: vec![],
        },
        Instr::Global { dst: 0, global: 0 },
        Instr::Dictionary {
            dst: 0,
            entries: vec![(0, 1, true)],
        },
        Instr::Method {
            dst: 0,
            dictionary: 1,
            field: 0,
        },
        Instr::Structure {
            dst: 0,
            object: 1,
            expected: 2,
        },
        Instr::VarMake { dst: 0, src: 1 },
        Instr::VarGet { dst: 0, var: 1 },
        Instr::VarSet {
            dst: 0,
            var: 1,
            value: 2,
        },
        Instr::ReadCell { dst: 0, var: 1 },
        Instr::WriteCell { var: 1, value: 2 },
        Instr::UpdateCell {
            var: 1,
            op: BinOp::Concat,
            right: ValueSource::Immediate(Immediate::Unit),
        },
        Instr::Loop {
            dst: 0,
            id: 0,
            code: 0,
            args: vec![],
        },
        Instr::LoopExit {
            id: 0,
            value: Some(1),
        },
        Instr::FunctionBoundary {
            dst: 0,
            code: 0,
            args: vec![],
        },
        Instr::UnwrapOption { dst: 0, option: 1 },
        Instr::Try {
            dst: 0,
            body: 1,
            selector: 2,
        },
        Instr::Handle {
            dst: 0,
            body: 1,
            operations: vec![CompiledHandlerOp {
                op_id: 0,
                class: OpClass::Control,
                dicts: 0,
                arity: 1,
                function: 2,
            }],
            ret: None,
            errors: Some(3),
        },
        Instr::Perform {
            dst: 0,
            op_id: 0,
            dicts: vec![],
            args: vec![1],
        },
        Instr::ScopeRun { dst: 0, body: 1 },
        Instr::ScopeCurrent { dst: 0, unit: 1 },
        Instr::ScopeAddFinalizer { dst: 0, task: 1 },
        Instr::ScopeAddFinalizerExit { dst: 0, func: 1 },
        Instr::ScopeAddClose { dst: 0, func: 1 },
        Instr::AcquireRelease {
            dst: 0,
            acquire: 1,
            release: 2,
        },
        Instr::Bracket {
            dst: 0,
            acquire: 1,
            use_fn: 2,
            release: 3,
        },
        Instr::Uninterruptible { dst: 0, task: 1 },
        Instr::Task {
            dst: 0,
            code: 0,
            captures: vec![],
        },
        Instr::Await { dst: 0, task: 1 },
        Instr::Within {
            dst: 0,
            owner: 1,
            code: 0,
            args: vec![],
        },
        Instr::WithOwnerEvidence {
            dst: 0,
            owner: 1,
            code: 0,
            args: vec![],
        },
        Instr::GenerateStrict {
            dst: 0,
            code: 0,
            args: vec![],
        },
        Instr::GenerateLazy {
            dst: 0,
            code: 0,
            captures: vec![],
            limit: None,
        },
        Instr::Yield { dst: 0, value: 1 },
        Instr::SeqOpen { dst: 0, source: 1 },
        Instr::SeqNext {
            dst: 0,
            iterator: 1,
        },
        Instr::SeqOfList { dst: 0, list: 1 },
        Instr::SeqToList { dst: 0, seq: 1 },
        Instr::RefMake { dst: 0, src: 1 },
        Instr::RefGet { dst: 0, cell: 1 },
        Instr::RefSet {
            dst: 0,
            cell: 1,
            value: 2,
        },
        Instr::RefModify {
            dst: 0,
            cell: 1,
            func: 2,
        },
        Instr::RefSame {
            dst: 0,
            left: 1,
            right: 2,
        },
        Instr::ArenaMake { dst: 0, unit: 1 },
        Instr::ArenaAlloc {
            dst: 0,
            arena: 1,
            value: 2,
        },
        Instr::ArenaGet { dst: 0, view: 1 },
        Instr::LazyMake {
            dst: 0,
            task: 1,
            local: true,
        },
        Instr::LazyForce { dst: 0, lazy: 1 },
        Instr::EffectExit { dst: 0, task: 1 },
        Instr::EffectCatchDefect {
            dst: 0,
            handler: 1,
            task: 2,
        },
        Instr::LayerSucceed {
            dst: 0,
            tag: 1,
            implementation: 2,
        },
        Instr::LayerMerge {
            dst: 0,
            left: 1,
            right: 2,
        },
        Instr::LayerRun {
            dst: 0,
            layer: 1,
            body: 2,
        },
        Instr::AsyncOp {
            dst: 0,
            op: AsyncIntrinsic::FiberSpawn,
            args: vec![1],
        },
        Instr::LayerOp {
            dst: 0,
            op: LayerIntrinsic::ContextEmpty,
            args: vec![],
        },
        Instr::Recovery {
            dst: 0,
            selected: None,
        },
        Instr::FromResult { dst: 0, src: 1 },
        Instr::Raise { src: 1 },
        Instr::Die { src: 1 },
        Instr::FailureRethrow { src: 1 },
        Instr::MatchFail,
        Instr::Return { value: 1 },
        Instr::ReturnUnit,
        Instr::Branch {
            condition: 1,
            then_pc: 2,
            else_pc: 3,
        },
        Instr::CompareBranch {
            op: BinOp::Lt,
            left: slot,
            right: slot,
            then_pc: 2,
            else_pc: 3,
        },
    ];
    for sample in &samples {
        // Adding an `Instr` variant fails to compile here until it has a sample above.
        match sample {
            Instr::Literal { .. }
            | Instr::String { .. }
            | Instr::BigInt { .. }
            | Instr::Label { .. }
            | Instr::ServiceTag { .. }
            | Instr::ReadOwnerEvidence { .. }
            | Instr::Dup { .. }
            | Instr::Drop { .. }
            | Instr::Binary { .. }
            | Instr::Compute { .. }
            | Instr::Not { .. }
            | Instr::Neg { .. }
            | Instr::Primitive { .. }
            | Instr::StringPredicate { .. }
            | Instr::HostIntrinsic { .. }
            | Instr::HostService { .. }
            | Instr::Cli { .. }
            | Instr::Construct { .. }
            | Instr::DropReuse { .. }
            | Instr::Reuse { .. }
            | Instr::ReuseRecord { .. }
            | Instr::BoxAggregate { .. }
            | Instr::UnboxBorrow { .. }
            | Instr::UnboxConsume { .. }
            | Instr::Project { .. }
            | Instr::ProjectOwned { .. }
            | Instr::Record { .. }
            | Instr::Field { .. }
            | Instr::FieldSlot { .. }
            | Instr::Update { .. }
            | Instr::Match { .. }
            | Instr::MatchFlag { .. }
            | Instr::MatchBranch { .. }
            | Instr::Closure { .. }
            | Instr::Apply { .. }
            | Instr::TailApply { .. }
            | Instr::Call { .. }
            | Instr::TailCall { .. }
            | Instr::Global { .. }
            | Instr::Dictionary { .. }
            | Instr::Method { .. }
            | Instr::Structure { .. }
            | Instr::VarMake { .. }
            | Instr::VarGet { .. }
            | Instr::VarSet { .. }
            | Instr::ReadCell { .. }
            | Instr::WriteCell { .. }
            | Instr::UpdateCell { .. }
            | Instr::Loop { .. }
            | Instr::LoopExit { .. }
            | Instr::FunctionBoundary { .. }
            | Instr::UnwrapOption { .. }
            | Instr::Try { .. }
            | Instr::Handle { .. }
            | Instr::Perform { .. }
            | Instr::ScopeRun { .. }
            | Instr::ScopeCurrent { .. }
            | Instr::ScopeAddFinalizer { .. }
            | Instr::ScopeAddFinalizerExit { .. }
            | Instr::ScopeAddClose { .. }
            | Instr::AcquireRelease { .. }
            | Instr::Bracket { .. }
            | Instr::Uninterruptible { .. }
            | Instr::Task { .. }
            | Instr::Await { .. }
            | Instr::Within { .. }
            | Instr::WithOwnerEvidence { .. }
            | Instr::GenerateStrict { .. }
            | Instr::GenerateLazy { .. }
            | Instr::Yield { .. }
            | Instr::SeqOpen { .. }
            | Instr::SeqNext { .. }
            | Instr::SeqOfList { .. }
            | Instr::SeqToList { .. }
            | Instr::RefMake { .. }
            | Instr::RefGet { .. }
            | Instr::RefSet { .. }
            | Instr::RefModify { .. }
            | Instr::RefSame { .. }
            | Instr::ArenaMake { .. }
            | Instr::ArenaAlloc { .. }
            | Instr::ArenaGet { .. }
            | Instr::LazyMake { .. }
            | Instr::LazyForce { .. }
            | Instr::EffectExit { .. }
            | Instr::EffectCatchDefect { .. }
            | Instr::LayerSucceed { .. }
            | Instr::LayerMerge { .. }
            | Instr::LayerRun { .. }
            | Instr::AsyncOp { .. }
            | Instr::LayerOp { .. }
            | Instr::Recovery { .. }
            | Instr::FromResult { .. }
            | Instr::Raise { .. }
            | Instr::Die { .. }
            | Instr::FailureRethrow { .. }
            | Instr::MatchFail
            | Instr::Return { .. }
            | Instr::ReturnUnit
            | Instr::Branch { .. }
            | Instr::CompareBranch { .. } => {}
            // a host call outside the Lean bytecode model, which no
            // certificate holds: plain preparation refuses it
            Instr::NativeFfi { .. } => {}
            #[cfg(feature = "vm-plugins")]
            Instr::Plugin { .. } => {}
        }
    }
    samples
}

#[test]
fn every_instruction_has_a_lean_bytecode_constructor() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../formal/Formal/Bytecode/Syntax.lean");
    let source = fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    let lean = lean_constructors(&source, "BInstr");
    let image = image();
    let mut ids = LeanIds::default();
    let used: BTreeSet<String> = samples()
        .iter()
        .map(|sample| {
            let rendered = instr(&mut ids, &image, sample);
            let ctor = rendered
                .strip_prefix('.')
                .and_then(|r| r.split_whitespace().next())
                .unwrap_or_else(|| panic!("unexpected rendering {rendered}"))
                .to_owned();
            assert!(
                lean.contains(&ctor),
                "{sample:?} renders as missing BInstr.{ctor}"
            );
            ctor
        })
        .collect();
    assert_eq!(
        used, lean,
        "every BInstr constructor stands for a tier 1 instruction"
    );
}
