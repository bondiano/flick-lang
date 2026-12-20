//! Exhaustive mapping from `flick_ir::memory` IR constructs to Lean `RuleName` (#979).

use flick_core::ir::memory::{Exit, Instruction, Intrinsic, Operation};

use super::LeanRule;

/// Exhaustive mapping from every `flick_ir::memory::Intrinsic` variant to its Lean rule.
#[must_use]
pub const fn lean_rule_for_intrinsic(kind: Intrinsic) -> LeanRule {
    match kind {
        Intrinsic::RefMake => LeanRule::IntrinsicRefMake,
        Intrinsic::RefGet => LeanRule::IntrinsicRefGet,
        Intrinsic::RefSet => LeanRule::IntrinsicRefSet,
        Intrinsic::RefModify => LeanRule::IntrinsicRefModify,
        Intrinsic::RefSame => LeanRule::IntrinsicRefSame,
        Intrinsic::ScopeRun => LeanRule::IntrinsicScopeRun,
        Intrinsic::ScopeCurrent => LeanRule::IntrinsicScopeCurrent,
        Intrinsic::ScopeAddFinalizer => LeanRule::IntrinsicScopeAddFinalizer,
        Intrinsic::ScopeAddFinalizerExit => LeanRule::IntrinsicScopeAddFinalizerExit,
        Intrinsic::ScopeAddClose => LeanRule::IntrinsicScopeAddClose,
        Intrinsic::AcquireRelease => LeanRule::IntrinsicAcquireRelease,
        Intrinsic::Bracket => LeanRule::IntrinsicBracket,
        Intrinsic::Uninterruptible => LeanRule::IntrinsicUninterruptible,
        Intrinsic::ArenaMake => LeanRule::IntrinsicArenaMake,
        Intrinsic::ArenaAlloc => LeanRule::IntrinsicArenaAlloc,
        Intrinsic::ArenaGet => LeanRule::IntrinsicArenaGet,
        Intrinsic::Raise => LeanRule::IntrinsicRaise,
        Intrinsic::Try => LeanRule::IntrinsicTry,
        Intrinsic::FromResult => LeanRule::IntrinsicFromResult,
        Intrinsic::MatchFail => LeanRule::IntrinsicMatchFail,
        Intrinsic::EffectExit => LeanRule::IntrinsicEffectExit,
        Intrinsic::EffectDie => LeanRule::IntrinsicEffectDie,
        Intrinsic::EffectCatchDefect => LeanRule::IntrinsicEffectCatchDefect,
        Intrinsic::FailureRethrow => LeanRule::IntrinsicFailureRethrow,
        Intrinsic::LazyMake | Intrinsic::LazyMakeLocal => LeanRule::IntrinsicLazyMake,
        Intrinsic::LazyForce => LeanRule::IntrinsicLazyForce,
        Intrinsic::LayerSucceed => LeanRule::IntrinsicLayerSucceed,
        Intrinsic::LayerRun => LeanRule::IntrinsicLayerRun,
        Intrinsic::LayerMerge => LeanRule::IntrinsicLayerMerge,
        Intrinsic::LocalArray(_)
        | Intrinsic::Arena(_)
        | Intrinsic::Async(_)
        | Intrinsic::Layer(_)
        | Intrinsic::Queue(_)
        | Intrinsic::ListSortBy
        | Intrinsic::ListCallback(_) => LeanRule::OpIntrinsic,
        Intrinsic::PrintLine
        | Intrinsic::Host(_)
        | Intrinsic::HostService(_)
        | Intrinsic::Cli(_) => LeanRule::HostCall,
        Intrinsic::Show
        | Intrinsic::StringStartsWith
        | Intrinsic::StringIncludes
        | Intrinsic::PrimitiveCompare
        | Intrinsic::PrimitiveHash
        | Intrinsic::IntUnsafeDiv
        | Intrinsic::IntUnsafeRem
        | Intrinsic::StringLength
        | Intrinsic::NumberToFloat
        | Intrinsic::FloatMin
        | Intrinsic::FloatMax
        | Intrinsic::ArrayToList
        | Intrinsic::ToBigInt
        | Intrinsic::ListRange
        | Intrinsic::RecordGet
        | Intrinsic::RecordExtend
        | Intrinsic::RecordRemove
        | Intrinsic::RecordProject
        | Intrinsic::RecordMergeDisjoint
        | Intrinsic::RecordOverlay
        | Intrinsic::RecordLabels
        | Intrinsic::SeqOfList
        | Intrinsic::SeqToList
        | Intrinsic::ExitIsSuccess
        | Intrinsic::ExitIsFailure
        | Intrinsic::ExitHasInterrupts
        | Intrinsic::Int(_)
        | Intrinsic::FixedWidth(_)
        | Intrinsic::Float(_)
        | Intrinsic::BigInt(_)
        | Intrinsic::String(_)
        | Intrinsic::List(_)
        | Intrinsic::Record(_)
        | Intrinsic::Debug(_)
        | Intrinsic::Bytes(_)
        | Intrinsic::Hash(_)
        | Intrinsic::Hamt(_)
        | Intrinsic::Json(_)
        | Intrinsic::BigDecimal(_)
        | Intrinsic::RegExp(_)
        | Intrinsic::Duration(_)
        | Intrinsic::Outcome(_)
        | Intrinsic::Gen(_)
        | Intrinsic::Schema(_)
        | Intrinsic::JsonSchema(_)
        | Intrinsic::Path(_)
        | Intrinsic::DateTime(_)
        | Intrinsic::Cron(_)
        | Intrinsic::Graph(_)
        | Intrinsic::Crypto(_)
        | Intrinsic::Config(_)
        | Intrinsic::Arbitrary(_) => LeanRule::IntrinsicPure,
    }
}

/// Exhaustive mapping from every `flick_ir::memory::Operation` variant (all 49) to its Lean rule.
#[must_use]
pub const fn lean_rule_for_operation(op: &Operation) -> LeanRule {
    match op {
        Operation::Literal(_) => LeanRule::OpLiteral,
        Operation::Construct { .. } => LeanRule::OpConstruct,
        Operation::ConstructWithDicts { .. } => LeanRule::OpConstructWithDicts,
        Operation::Project { .. } => LeanRule::OpProject,
        Operation::Record { .. } => LeanRule::OpRecord,
        Operation::Field { .. } | Operation::FieldSlot { .. } => LeanRule::OpField,
        Operation::Match { .. } => LeanRule::OpMatch,
        Operation::Update { .. } => LeanRule::OpUpdate,
        Operation::Closure { .. } => LeanRule::OpClosure,
        Operation::Task { .. } => LeanRule::OpTask,
        Operation::Await(_) => LeanRule::OpAwait,
        Operation::Apply { .. } => LeanRule::OpApply,
        Operation::Call { .. } => LeanRule::OpCall,
        Operation::Within { .. } => LeanRule::OpWithin,
        Operation::ReadOwnerEvidence => LeanRule::OpReadOwnerEvidence,
        Operation::WithOwnerEvidence { .. } => LeanRule::OpWithOwnerEvidence,
        Operation::Global(_) => LeanRule::OpGlobal,
        Operation::Binary { .. } => LeanRule::OpBinary,
        Operation::Not(_) => LeanRule::OpNot,
        Operation::Neg { .. } => LeanRule::OpNeg,
        Operation::Intrinsic { kind, .. } => lean_rule_for_intrinsic(*kind),
        Operation::DropReuse(_) => LeanRule::OpDropReuse,
        Operation::Reuse { .. } => LeanRule::OpReuse,
        Operation::ReuseWithDicts { .. } => LeanRule::OpReuseWithDicts,
        Operation::ReuseRecord { .. } => LeanRule::OpReuseRecord,
        Operation::BoxAggregate { .. } => LeanRule::OpBoxAggregate,
        Operation::UnboxBorrow { .. } => LeanRule::OpUnboxBorrow,
        Operation::UnboxConsume { .. } => LeanRule::OpUnboxConsume,
        Operation::Handle { .. } => LeanRule::OpHandle,
        Operation::Perform { .. } => LeanRule::OpPerform,
        Operation::ServiceTag(_) => LeanRule::OpServiceTag,
        Operation::Dictionary { .. } => LeanRule::OpDictionary,
        Operation::Method { .. } => LeanRule::OpMethod,
        Operation::Structure { .. } => LeanRule::OpStructure,
        Operation::RecoveryResult { .. } => LeanRule::OpRecoveryResult,
        Operation::VarMake(_) => LeanRule::OpVarMake,
        Operation::VarGet(_) => LeanRule::OpVarGet,
        Operation::VarSet { .. } => LeanRule::OpVarSet,
        Operation::Loop { .. } => LeanRule::OpLoop,
        Operation::LoopExit { .. } => LeanRule::OpLoopExit,
        Operation::FunctionBoundary { .. } => LeanRule::OpFunctionBoundary,
        Operation::UnwrapOption(_) => LeanRule::OpUnwrapOption,
        Operation::GenerateStrict { .. } => LeanRule::OpGenerateStrict,
        Operation::GenerateLazy { .. } => LeanRule::OpGenerateLazy,
        Operation::Yield(_) => LeanRule::OpYield,
        Operation::SeqOpen(_) => LeanRule::OpSeqOpen,
        Operation::SeqNext(_) => LeanRule::OpSeqNext,
        Operation::Label(_) => LeanRule::OpLabel,
        Operation::ForeignCall { .. } => LeanRule::OpForeignCall,
    }
}

/// Exhaustive mapping from `flick_ir::memory::Instruction` to its Lean rule.
#[must_use]
pub const fn lean_rule_for_instruction(instr: &Instruction) -> LeanRule {
    match instr {
        Instruction::Let { value, .. } => lean_rule_for_operation(value),
        Instruction::Dup(_) => LeanRule::InstrDup,
        Instruction::Drop(_) => LeanRule::InstrDrop,
    }
}

/// Exhaustive mapping from `flick_ir::memory::Exit` to its Lean rule.
#[must_use]
pub const fn lean_rule_for_exit(exit: &Exit, branch_taken: bool) -> LeanRule {
    match exit {
        Exit::Return(_) => LeanRule::ExitReturn,
        Exit::Branch { .. } => {
            if branch_taken {
                LeanRule::ExitBranchTrue
            } else {
                LeanRule::ExitBranchFalse
            }
        }
    }
}
