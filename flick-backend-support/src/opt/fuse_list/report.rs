//! Structured optimization report and skip reasons for pipeline fusion (`#2561`).
//!
//! Zero allocation when reporting is disabled (`None`). When enabled, every
//! admitted loop selection and every declined candidate pipeline records its
//! producer family, stage names, and structured outcome in deterministic order.

use std::collections::BTreeMap;
use std::fmt;

use flick_ir::Span;
use serde_json::{Map, Value as JsonValue, json};

/// Producer family of a recognized pipeline candidate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PipelineProducerKind {
    ListRange,
    ListZip,
    ListZipWith,
    ListGenerated,
    ListValue,
    OwnedArray,
    OwnedArraySlice,
    Bytes,
    SeqRange,
    SeqFrom,
    SeqList,
    SeqBytes,
    SeqUnfold,
    SeqSingle,
    SeqGenerated,
    SeqValue,
}

impl PipelineProducerKind {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ListRange => "list_range",
            Self::ListZip => "list_zip",
            Self::ListZipWith => "list_zip_with",
            Self::ListGenerated => "list_generated",
            Self::ListValue => "list_value",
            Self::OwnedArray => "owned_array",
            Self::OwnedArraySlice => "owned_array_slice",
            Self::Bytes => "bytes",
            Self::SeqRange => "seq_range",
            Self::SeqFrom => "seq_from",
            Self::SeqList => "seq_list",
            Self::SeqBytes => "seq_bytes",
            Self::SeqUnfold => "seq_unfold",
            Self::SeqSingle => "seq_single",
            Self::SeqGenerated => "seq_generated",
            Self::SeqValue => "seq_value",
        }
    }
}

impl fmt::Display for PipelineProducerKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Concrete scalar or traversal loop form emitted for an admitted pipeline.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FusedLoopKind {
    /// Counted integer index loop (`start..until` or `start..=end`).
    ScalarIndexLoop,
    /// Two-input counted index loop (`0..min(len_a, len_b)`).
    TwoInputIndexLoop,
    /// Allocation-free byte-view loop (`0..Bytes.length` using `Bytes.get_proven`).
    BytesScalarLoop,
    /// Contiguous `OwnedArray` / `Slice` loop (`0..raw_slice_length` using `raw_slice_get`).
    OwnedArrayScalarLoop,
    /// Stateful iterator loop (`Seq.unfold`, `Seq.from`, or singleton iterator).
    IteratorStateLoop,
    /// Single-pass `Each` traversal over an existing collection.
    CollectionEachLoop,
    /// Inlined generator (`Generate`) loop.
    GeneratorLoop,
    /// Single-pass shared loop feeding multiple folds over one producer (`#2478`).
    SharedMultiFoldLoop,
}

impl FusedLoopKind {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ScalarIndexLoop => "scalar_index_loop",
            Self::TwoInputIndexLoop => "two_input_index_loop",
            Self::BytesScalarLoop => "bytes_scalar_loop",
            Self::OwnedArrayScalarLoop => "owned_array_scalar_loop",
            Self::IteratorStateLoop => "iterator_state_loop",
            Self::CollectionEachLoop => "collection_each_loop",
            Self::GeneratorLoop => "generator_loop",
            Self::SharedMultiFoldLoop => "shared_multi_fold_loop",
        }
    }
}

impl fmt::Display for FusedLoopKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Structured reason why a candidate pipeline was declined from fusion.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FusionSkipReason {
    /// Visible mutation between producer and consumer or inside a callback.
    VisibleMutation,
    /// Potential aliasing across a mutable view (`OwnedArray`, `Slice`, or `Local.Array`).
    AliasedMutableView,
    /// Interleaving stages would alter first observable exception, trap, or divergence order.
    ChangedFailureOrder,
    /// Callback or pipeline stage carries an unresolved runtime or sync effect.
    UnresolvedEffect,
    /// Callback is not proven total where stage reordering or short-circuiting requires totality.
    NonTotalCallback,
    /// Intermediate collection is consumed more than once and must stay materialized.
    MultiConsumerMaterialized,
    /// Iterator has a cleanup/disposal protocol, sync service capture, or opaque lifecycle.
    IteratorCleanupProtocol,
    /// Fusing across multiple yield sites would exceed the code-duplication budget.
    UnboundedCodeDuplication,
    /// Deferred by pass mode (`DeferKnownLists` or `MultiStepRange` fast path).
    DeferredByMode,
    /// Candidate has too few stages to eliminate an intermediate allocation.
    InsufficientStages,
    /// Non-droppable piped (`|>`) argument evaluation order prevents safe reordering.
    ArgumentEvaluationOrder,
}

impl FusionSkipReason {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::VisibleMutation => "visible_mutation",
            Self::AliasedMutableView => "aliased_mutable_view",
            Self::ChangedFailureOrder => "changed_failure_order",
            Self::UnresolvedEffect => "unresolved_effect",
            Self::NonTotalCallback => "non_total_callback",
            Self::MultiConsumerMaterialized => "multi_consumer_materialized",
            Self::IteratorCleanupProtocol => "iterator_cleanup_protocol",
            Self::UnboundedCodeDuplication => "unbounded_code_duplication",
            Self::DeferredByMode => "deferred_by_mode",
            Self::InsufficientStages => "insufficient_stages",
            Self::ArgumentEvaluationOrder => "argument_evaluation_order",
        }
    }
}

impl fmt::Display for FusionSkipReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Outcome of a single pipeline fusion decision.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FusionOutcome {
    Fused(FusedLoopKind),
    Skipped(FusionSkipReason),
}

impl FusionOutcome {
    #[must_use]
    pub const fn kind_str(self) -> &'static str {
        match self {
            Self::Fused(_) => "fused",
            Self::Skipped(_) => "skipped",
        }
    }

    #[must_use]
    pub const fn detail_str(self) -> &'static str {
        match self {
            Self::Fused(loop_kind) => loop_kind.as_str(),
            Self::Skipped(reason) => reason.as_str(),
        }
    }
}

/// Per-site pipeline fusion record stored in [`FusionReport`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FusionDecision {
    pub span: Span,
    pub producer: PipelineProducerKind,
    pub stages: Vec<String>,
    pub outcome: FusionOutcome,
}

/// Deterministic pipeline fusion summary aggregated across optimization passes.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FusionReport {
    pub fused_count: u64,
    pub skipped_count: u64,
    pub by_loop_kind: BTreeMap<FusedLoopKind, u64>,
    pub by_skip_reason: BTreeMap<FusionSkipReason, u64>,
    pub decisions: Vec<FusionDecision>,
}

impl FusionReport {
    /// Records an admitted pipeline fusion and its selected loop shape.
    pub fn record_fused(
        &mut self,
        span: Span,
        producer: PipelineProducerKind,
        stages: Vec<String>,
        loop_kind: FusedLoopKind,
    ) {
        self.clear_stale_skips(span, producer);
        self.fused_count = self.fused_count.saturating_add(1);
        let entry = self.by_loop_kind.entry(loop_kind).or_insert(0);
        *entry = entry.saturating_add(1);
        self.decisions.push(FusionDecision {
            span,
            producer,
            stages,
            outcome: FusionOutcome::Fused(loop_kind),
        });
    }

    fn clear_stale_skips(&mut self, span: Span, producer: PipelineProducerKind) {
        let mut removed = Vec::new();
        self.decisions.retain(|d| {
            if d.span == span
                && d.producer == producer
                && let FusionOutcome::Skipped(reason) = d.outcome
            {
                removed.push(reason);
                return false;
            }
            true
        });
        for reason in removed {
            self.skipped_count = self.skipped_count.saturating_sub(1);
            if let Some(count) = self.by_skip_reason.get_mut(&reason) {
                *count = count.saturating_sub(1);
                if *count == 0 {
                    self.by_skip_reason.remove(&reason);
                }
            }
        }
    }

    /// Records a declined pipeline candidate, deduplicating identical skip sites
    /// across optimizer rounds.
    pub fn record_skipped(
        &mut self,
        span: Span,
        producer: PipelineProducerKind,
        stages: Vec<String>,
        reason: FusionSkipReason,
    ) {
        let outcome = FusionOutcome::Skipped(reason);
        if self.decisions.iter().any(|d| {
            d.span == span && d.producer == producer && d.outcome == outcome && d.stages == stages
        }) {
            return;
        }
        self.skipped_count = self.skipped_count.saturating_add(1);
        let entry = self.by_skip_reason.entry(reason).or_insert(0);
        *entry = entry.saturating_add(1);
        self.decisions.push(FusionDecision {
            span,
            producer,
            stages,
            outcome,
        });
    }

    /// Merges only admitted (`Fused`) decisions from `other` into `self`.
    pub fn merge_fused(&mut self, other: Self) {
        for d in other.decisions {
            if let FusionOutcome::Fused(kind) = d.outcome {
                self.record_fused(d.span, d.producer, d.stages, kind);
            }
        }
    }

    /// Merges another report into `self` while preserving decision order.
    pub fn merge(&mut self, other: Self) {
        for d in other.decisions {
            match d.outcome {
                FusionOutcome::Fused(kind) => {
                    self.record_fused(d.span, d.producer, d.stages, kind);
                }
                FusionOutcome::Skipped(reason) => {
                    self.record_skipped(d.span, d.producer, d.stages, reason);
                }
            }
        }
    }

    /// Number of admitted pipelines using `loop_kind`.
    #[must_use]
    pub fn loop_count(&self, loop_kind: FusedLoopKind) -> u64 {
        self.by_loop_kind.get(&loop_kind).copied().unwrap_or(0)
    }

    /// Number of declined pipelines attributed to `reason`.
    #[must_use]
    pub fn reason_count(&self, reason: FusionSkipReason) -> u64 {
        self.by_skip_reason.get(&reason).copied().unwrap_or(0)
    }

    /// Serializes the fusion report to deterministic JSON.
    #[must_use]
    pub fn to_json(&self) -> JsonValue {
        let mut by_loop = Map::new();
        for (kind, count) in &self.by_loop_kind {
            by_loop.insert(kind.as_str().to_owned(), json!(count));
        }
        let mut by_reason = Map::new();
        for (reason, count) in &self.by_skip_reason {
            by_reason.insert(reason.as_str().to_owned(), json!(count));
        }
        let decisions: Vec<JsonValue> = self
            .decisions
            .iter()
            .map(|d| {
                json!({
                    "file": d.span.file.index(),
                    "start": d.span.start,
                    "end": d.span.end,
                    "producer": d.producer.as_str(),
                    "stages": d.stages,
                    "outcome": d.outcome.kind_str(),
                    "detail": d.outcome.detail_str(),
                })
            })
            .collect();
        json!({
            "fused_count": self.fused_count,
            "skipped_count": self.skipped_count,
            "by_loop_kind": by_loop,
            "by_skip_reason": by_reason,
            "decisions": decisions,
        })
    }
}
