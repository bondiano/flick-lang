//! Target-independent conservative suspension analysis (`#2529`) and switchable
//! closed pure scalar tail-resume elimination (`#2530`) over [`TypedMemoryProgram`].
//!
//! This module analyzes pre-register Memory IR without making target-specific
//! physical frame-layout decisions, populating [`TypedMemoryProgram::suspension_sites`]
//! and optionally rewriting proven single-shot closed pure scalar tail-resume
//! `Perform` sites into direct pure scalar `Call`s.

mod analyze;
mod arm;
mod arm_blocks;
mod graph;
mod liveness;
mod tail_resume;
mod tail_resume_cleanup;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_conserv;

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::memory::{CodeId, Local, SuspensionClass, TypedMemoryProgram};

pub use analyze::{analyze, analyze_incremental};
pub use arm::PureScalarArm;
pub use tail_resume::rewrite_tail_resumes;

/// Configuration bounds for conservative suspension analysis (`#2529`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SuspensionConfig {
    /// Maximum number of handler/perform sites eligible for specialization.
    pub max_specialization_sites: usize,
    /// Maximum instruction count allowed in a candidate pure scalar handler arm.
    pub max_arm_instructions: usize,
    /// Maximum allowed ratio (`rewritten_instructions <= original * ratio + 64`).
    pub max_code_growth_ratio: usize,
}

impl Default for SuspensionConfig {
    fn default() -> Self {
        Self {
            max_specialization_sites: 256,
            max_arm_instructions: 64,
            max_code_growth_ratio: 4,
        }
    }
}

/// Configuration for the switchable closed pure scalar tail-resume pass (`#2530`).
///
/// Keeping `enabled` separate from range specialization and suspension analysis
/// allows measuring effect-handler elimination in isolation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TailResumeConfig {
    /// When `false`, analysis runs and records decisions without rewriting IR.
    pub enabled: bool,
    pub analysis: SuspensionConfig,
}

impl Default for TailResumeConfig {
    fn default() -> Self {
        Self {
            enabled: true,
            analysis: SuspensionConfig::default(),
        }
    }
}

/// Explicit evidence explaining why a call, `Apply`, `Await`, or `Perform` site
/// received its [`SuspensionClass`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DecisionReason {
    /// Direct static call to a provably synchronous function.
    DirectPureCall { callee: CodeId },
    /// Closed covering handler arm whose sole action is a pure total scalar tail resume.
    ClosedPureScalarTailResume {
        handle_code: CodeId,
        handle_site: usize,
        arm_code: CodeId,
        effect: String,
        op: String,
    },
    /// Site directly performs an effect whose covering handler is unknown or may suspend.
    DirectPerform { effect: String, op: String },
    /// Direct call whose callee transitively may suspend or perform an unhandled effect.
    TransitiveSuspension { callee: CodeId },
    /// Operation forwards past an enclosing handler that does not cover it.
    ForwardedOperation { effect: String, op: String },
    /// Operation is shadowed by an inner handler whose arm cannot be eliminated.
    ShadowedOperation { effect: String, op: String },
    /// Enclosing handler carries a return clause (`ret: Some(_)`).
    HandlerHasReturnClause,
    /// Enclosing handler carries an error handler (`errors: Some(_)`).
    HandlerHasErrorClause,
    /// Dynamic cleanup or scope boundary sits between handler and perform or inside arm.
    CleanupBoundaryPresent,
    /// Candidate `Control` arm does not resume on all paths.
    ArmMissingResume,
    /// Candidate `Control` arm performs work after `resume`.
    ArmWorkAfterResume,
    /// Candidate `Control` arm duplicates, drops, or escapes `resume`.
    ArmMultipleOrEscapingResume,
    /// Candidate arm contains non-scalar, allocating, or potentially effectful operations.
    ArmEffectfulOrNonScalar,
    /// Candidate arm captures non-trivial or non-scalar state, or exceeds instruction budget.
    ArmUnsupportedCapturesOrSize,
    /// Higher-order `Apply` on a value whose target closure is statically unknown.
    UnknownHigherOrderApply,
    /// External host callback or foreign call that may complete synchronously or later.
    UnknownHostCallback,
    /// Explicit async suspension point (`Await`, `Yield`, or async intrinsic).
    AsyncSuspensionPoint,
    /// Perform occurs under multiple distinct handlers or without a covering handler.
    AmbiguousOrMissingHandler { effect: String, op: String },
}

/// Complete analysis record for one classified instruction site.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SiteDecision {
    pub code: CodeId,
    pub site: usize,
    pub class: SuspensionClass,
    pub reason: DecisionReason,
    pub live_locals: Vec<Local>,
    pub unwind_targets: Vec<usize>,
}

/// Per-function fixed-point summary over the Memory IR call graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionSummary {
    pub code: CodeId,
    /// Whether executing this function can suspend internally or propagate a suspension.
    pub may_suspend: bool,
    /// Effect operations performed inside this function that are not closed by an inner `Handle`.
    pub unhandled_effects: BTreeSet<(String, String)>,
    /// Whether this function executes any unknown higher-order or host call.
    pub has_unknown_call: bool,
    /// Whether this function introduces a cleanup or scope-finalizer boundary.
    pub has_cleanup_boundary: bool,
    /// Direct static callees (`Call`, `Loop`, `Within`, `FunctionBoundary`, known `Apply`).
    pub direct_callees: BTreeSet<CodeId>,
    /// Deterministic structural fingerprint used for incremental invalidation.
    pub content_hash: u64,
}

/// Proven closed pure scalar tail-resume rewrite target discovered by [`analyze`].
#[derive(Debug, Clone, PartialEq)]
pub struct TailResumeCandidate {
    /// Function containing the `Perform` (or saturated `Perform`-wrapper `Apply`) site.
    pub site_code: CodeId,
    /// Pre-order instruction index of the site in `site_code`.
    pub site_index: usize,
    /// Whether the site is a direct `Operation::Perform` or a saturated `Apply` of a wrapper closure.
    pub via_wrapper_apply: bool,
    /// Enclosing function containing the covering `Operation::Handle`.
    pub handle_code: CodeId,
    /// Pre-order instruction index of the covering `Operation::Handle` in `handle_code`.
    pub handle_site: usize,
    /// Recognized pure total scalar handler arm.
    pub arm: PureScalarArm,
}

/// Full output of conservative suspension analysis (`#2529`).
#[derive(Debug, Clone, Default, PartialEq)]
pub struct SuspensionReport {
    pub summaries: BTreeMap<CodeId, FunctionSummary>,
    pub decisions: BTreeMap<(CodeId, usize), SiteDecision>,
    pub tail_resume_candidates: Vec<TailResumeCandidate>,
    /// Functions whose summaries were invalidated during an incremental update.
    pub invalidated_codes: BTreeSet<CodeId>,
    /// Wall-clock analysis time in microseconds.
    pub elapsed_micros: u64,
}

/// Metrics recorded by [`rewrite_tail_resumes`] (`#2530`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct RewriteMetrics {
    pub rewritten_performs: usize,
    pub eliminated_handles: usize,
    pub synthesized_helpers: usize,
    pub original_instructions: usize,
    pub rewritten_instructions: usize,
    pub elapsed_micros: u64,
}

/// Persistent incremental invalidation cache for [`analyze_incremental`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct IncrementalCache {
    pub(crate) hashes: BTreeMap<CodeId, u64>,
    pub(crate) callers_of: BTreeMap<CodeId, BTreeSet<CodeId>>,
    pub(crate) last_summaries: BTreeMap<CodeId, FunctionSummary>,
}

impl IncrementalCache {
    /// Clears all cached summaries and reverse dependency edges.
    pub fn clear(&mut self) {
        self.hashes.clear();
        self.callers_of.clear();
        self.last_summaries.clear();
    }
}

/// Runs suspension analysis followed by optional closed pure scalar tail-resume
/// rewriting, ensuring [`TypedMemoryProgram::suspension_sites`] matches the final IR.
pub fn optimize_typed_memory(
    typed: &mut TypedMemoryProgram,
    config: &TailResumeConfig,
) -> (SuspensionReport, RewriteMetrics) {
    rewrite_tail_resumes(typed, config)
}
