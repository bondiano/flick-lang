//! Path-sensitive ownership checking for `Dup`, `Discard`, `Once`, mutable
//! storage reads, and effect continuations (`OWN-02`, `OWN-05`, `OWN-09`, `OWN-15`).

mod borrow;
#[cfg(test)]
mod borrow_syntax_tests;
mod control_flow;
mod generalize;
mod lends;
mod loans;
mod paths;
mod settle;
#[cfg(test)]
mod tests;
mod usage;

use self::paths::FrozenView;
use crate::source::Span;
use crate::types::ty::Type;
use crate::types::typing::Range;

pub(in crate::types) use borrow::ActiveBorrow;
pub(in crate::types) use control_flow::LiveObligation;
pub(in crate::types) use lends::ForeignLoan;
pub use lends::Lends;

/// Move state of one local binding along the current control-flow path.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::types) enum MoveState {
    Live,
    Moved(Span),
    MaybeMoved(Span),
    /// Lent from `span` to `lender`.
    Borrowed {
        span: Span,
        exclusive: bool,
        lender: Lender,
    },
}

impl MoveState {
    /// Whether the binding still owns its value: a foreign call gives back
    /// what it borrows.
    pub(in crate::types) fn owns(self) -> bool {
        matches!(
            self,
            Self::Live
                | Self::Borrowed {
                    lender: Lender::ForeignCall,
                    ..
                }
        )
    }
}

/// What a loan lends to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::types) enum Lender {
    Callback,
    /// The callback that borrows the slot of a lease.
    Lease,
    ForeignCall,
}

/// Why a second or forbidden use triggered `FLICK-T106`, or `FLICK-T119` for
/// a use of a lent owner (`FLICK-T135` for a lease).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::types) enum MoveErrorReason {
    Moved,
    Loop,
    Lent(Lender),
    ErrdeferRace,
    CompetingCleanup,
    AsPatternAlias,
}

/// Saved ownership state across a control-flow split or join.
#[derive(Debug, Clone)]
pub(in crate::types) struct OwnershipSnapshot {
    pub states: Vec<MoveState>,
    pub diverged: bool,
}

/// Why a value was implicitly discarded, for `FLICK-T107` diagnostics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::types) enum DiscardReason {
    ScopeExit,
    WildcardPattern,
    OmittedRecordFields,
    OmittedLetElse,
    OverwriteMut,
    OverwriteStorageField,
    BranchJoin,
    ProjectRecord,
    EarlyExit,
    LazyCapture,
    /// Lent to a foreign call and kept by no binding.
    Lent,
}

/// How an effect handler violated live ownership obligations (`FLICK-T110`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::types) enum ResumeViolation {
    DuplicateResume(Span, Span),
    DropResume,
    AbortLive,
}

/// Deferred ownership permission check settled once metas and classes resolve.
#[derive(Debug, Clone)]
pub(in crate::types) enum OwnershipCheck {
    UseAfterMove {
        name: String,
        ty: Type,
        bound_at: Option<Span>,
        first_move: Span,
        second_use: Span,
        reason: MoveErrorReason,
        givens: Vec<Type>,
    },
    UnconsumedLinear {
        name: Option<String>,
        ty: Type,
        bound_at: Option<Span>,
        exit_span: Span,
        reason: DiscardReason,
        other_branch_move: Option<Span>,
        givens: Vec<Type>,
    },
    OnceClosureAsReusable {
        name: String,
        ty: Type,
        bound_at: Option<Span>,
        closure_span: Span,
        use_span: Span,
        givens: Vec<Type>,
    },
    SharedStorageRead {
        field: String,
        ty: Type,
        span: Span,
        givens: Vec<Type>,
    },
    ContinuationViolation {
        name: String,
        ty: Type,
        bound_at: Option<Span>,
        arm_span: Span,
        op_span: Span,
        kind: ResumeViolation,
        givens: Vec<Type>,
    },
}

/// Active closure / function boundary tracking outer captures.
#[derive(Debug, Clone)]
#[allow(clippy::struct_excessive_bools)]
pub(in crate::types) struct ClosureFrame {
    pub outer_mark: usize,
    pub saved_outer: Vec<MoveState>,
    pub saved_diverged: bool,
    pub captured: Vec<(usize, Span)>,
    pub expected_once: bool,
    pub has_expected_reusable: bool,
    pub sync_borrow: bool,
}

/// Active loop boundary tracking loop-carried moves, breaks and continues.
#[derive(Debug, Clone)]
pub(in crate::types) struct LoopOwnershipFrame {
    pub outer_mark: usize,
    pub before: OwnershipSnapshot,
    pub breaks: Vec<OwnershipSnapshot>,
    pub continues: Vec<(OwnershipSnapshot, Span)>,
    pub moved_outer: Vec<(usize, Span)>,
}

/// Active `try` body tracking live locals crossing handled control/abort ops.
#[derive(Debug, Clone)]
pub(in crate::types) struct TryFrame {
    pub mark: usize,
    pub apart_floor: usize,
    pub before: Vec<MoveState>,
    pub live_at_op: Vec<LiveObligation>,
}

/// Active `control` arm tracking `resume` cardinality against live obligations.
#[derive(Debug, Clone)]
pub(in crate::types) struct ResumeFrame {
    pub resume_idx: usize,
    pub obligations: Vec<LiveObligation>,
    pub duplicate: Option<(Span, Span)>,
}

/// Per-item ownership checking state stored inside [`super::ItemCx`].
#[derive(Debug, Clone, Default)]
#[allow(clippy::struct_excessive_bools)]
pub(in crate::types) struct State {
    pub states: Vec<MoveState>,
    pub diverged: bool,
    pub checks: Vec<OwnershipCheck>,
    pub closures: Vec<ClosureFrame>,
    pub loops: Vec<LoopOwnershipFrame>,
    pub try_frames: Vec<TryFrame>,
    pub resume_frames: Vec<ResumeFrame>,
    /// Active `errdefer` captures per scope: `(local_idx, errdefer_span, scope_idx)`.
    pub errdefer_guards: Vec<(usize, Span, usize)>,
    /// Temporarily permits reading a local already under a shared borrow (nested `borrow_read`).
    pub allowing_shared_borrow: Option<usize>,
    /// True while checking the immediate synchronous callback of `borrow_owned`/`borrow_read`.
    pub in_borrow_callback: bool,
    /// Each callback loan's region name and where the loan starts: the call
    /// up to its receiver.
    /// `true` marks a lease's loan of its slot.
    pub loans: Vec<(String, Span, bool)>,
    /// The range of a field path lent by the loan whose receiver is being
    /// checked.
    pub lending_path: Option<(u32, u32)>,
    /// The views frozen by the exclusive loans of their fields, innermost last.
    pub frozen: Vec<FrozenView>,
    /// The name applied last, with the number of arguments written.
    pub callee: Option<(Range, usize)>,
    /// The application that is the stage of the pipe being checked.
    pub piped: Option<Range>,
    /// What the call of `callee` lends, until its application takes it.
    pub lent: Option<ForeignLoan>,
    /// Set by `check_value` when unwrapping `Once` for an immediate lambda, `task`, or `lazy`.
    pub expecting_once: bool,
    /// `Owned` payloads instantiated from schemes, checked at settlement.
    pub owned_forms: Vec<(Type, Span)>,
    /// True while checking a binding body so unsigned generalization may relax
    /// unconstrained type variables to `Linear` / `Affine`.
    pub in_body: bool,
}
