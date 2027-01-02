//! Shared IR fusion for `List`, `OwnedArray`/`Slice`, `Bytes`, and `Seq`
//! iterator pipelines into single-pass allocation-free scalar loops
//! (`#1053`, `#2120`, `#2478`, `#2561`).
//!
//! Strict stages (`List`, `Bytes.to_list`, `OwnedArray`) fuse only when
//! interleaving callbacks cannot alter observable mutation, aliasing, cleanup,
//! or first failure (`prefix_total || step_total`, and `prefix_total` before
//! short-circuit stages). Lazy `Seq` stages interleave per element by
//! definition and fuse into strict consumers when pure and free of cleanup or
//! sync-reader protocols.

mod driver_seq;
mod driver_views;
mod lets;
mod plan;
mod producers;
mod recognize;
mod report;
mod rewrite;
mod rewrite_driver;
mod rewrite_emit;
mod safety;
mod shared;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_pipelines;
#[cfg(test)]
mod tests_safety;
#[cfg(test)]
mod tests_shared;
#[cfg(test)]
mod tests_zip;
mod zip;
mod zip_emit;

pub use report::{
    FusedLoopKind, FusionDecision, FusionOutcome, FusionReport, FusionSkipReason,
    PipelineProducerKind,
};

use super::walk::droppable;
use crate::Known;
use crate::ir::{Dict, Expr, ExprKind, Lang, Span, TypeRef};

use lets::fuse_block_lets_with_report;
use plan::{Producer, classify_producer, segment_end, select_segment};
use producers::{PipelineEval, match_effectful_pipeline_call, match_seq_step};
pub(super) use recognize::some_ctor;
use recognize::{match_any_step, match_step, step_elem_out_ty};
use rewrite::{emit_fused_segment, wrap_step_expr};
use safety::{ExprSafety, classify_expr_safety, classify_lambda1_safety, classify_lambda2_safety};
use shared::fuse_shared_with_report;

/// Controls which chains fuse in a given pass:
/// - `DeferKnownLists`: defers statically known lists (`[…]`, literal
///   `List.range`, or static `Bytes`) so `#808` can fold them first.
/// - `All`: fuses every eligible chain (including single-step `List.range`,
///   `Bytes`, `OwnedArray`, and `Seq` pipelines).
/// - `MultiStepRange`: requires `len >= 2` steps for `List.range` / `List.zip`
///   chains so single-step `range -> op` keeps the VM's native `ListRange` +
///   `ListCallback` fast path while multi-stage pipelines and `Bytes` /
///   `OwnedArray` / `Seq` pipelines fuse into one loop.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FuseMode {
    DeferKnownLists,
    All,
    MultiStepRange,
}

/// Fuses eligible pipelines throughout `e` top-down, including single-use
/// `let` chains in blocks. Returns whether `e` changed.
pub fn fuse(e: &mut Expr, fresh: &mut usize, lang: &Known<'_>) -> bool {
    fuse_with_report(e, fresh, lang, FuseMode::All, None)
}

/// Like [`fuse`], parameterized by [`FuseMode`].
pub fn fuse_with(e: &mut Expr, fresh: &mut usize, lang: &Known<'_>, mode: FuseMode) -> bool {
    fuse_with_report(e, fresh, lang, mode, None)
}

/// Like [`fuse_with`], optionally recording admitted loops and structured skip
/// reasons into `report`.
///
/// Visits `e` in pre-order using an explicit heap stack so long inlined `let`
/// chains never overflow component stacks.
pub fn fuse_with_report(
    e: &mut Expr,
    fresh: &mut usize,
    lang: &Known<'_>,
    mode: FuseMode,
    mut report: Option<&mut FusionReport>,
) -> bool {
    let mut changed = false;
    let mut pending = vec![e];
    let mut children = Vec::new();
    while let Some(e) = pending.pop() {
        changed |= fuse_here(e, fresh, lang, mode, report.as_deref_mut());
        e.each_child_mut(&mut |c| children.push(c));
        pending.extend(children.drain(..).rev());
    }
    changed
}

/// Fuses the pipelines rooted at `e` itself until none is left.
fn fuse_here(
    e: &mut Expr,
    fresh: &mut usize,
    lang: &Known<'_>,
    mode: FuseMode,
    mut report: Option<&mut FusionReport>,
) -> bool {
    let mut changed = false;
    loop {
        if let ExprKind::Block(stmts, result) = &mut e.kind
            && (fuse_block_lets_with_report(stmts, result, lang, report.as_deref_mut())
                || fuse_shared_with_report(stmts, result, fresh, lang, mode, report.as_deref_mut()))
        {
            changed = true;
            continue;
        }
        if fuse_chain(e, fresh, lang, mode, report.as_deref_mut()) {
            changed = true;
            continue;
        }
        break;
    }
    changed
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum StepKind {
    Map,
    Filter,
    FilterMap,
    Take,
    TakeWhile,
    FoldLeft,
    Length,
    Sum,
    All,
    Any,
    CountBy,
    Find,
    First,
    SeqToList,
}

impl StepKind {
    pub(super) fn is_consumer(self) -> bool {
        matches!(
            self,
            Self::FoldLeft
                | Self::Length
                | Self::Sum
                | Self::All
                | Self::Any
                | Self::CountBy
                | Self::Find
                | Self::First
                | Self::SeqToList
        )
    }

    pub(super) fn is_short_circuit(self) -> bool {
        matches!(
            self,
            Self::Take | Self::TakeWhile | Self::All | Self::Any | Self::Find | Self::First
        )
    }

    pub(super) const fn as_str(self) -> &'static str {
        match self {
            Self::Map => "map",
            Self::Filter => "filter",
            Self::FilterMap => "filter_map",
            Self::Take => "take",
            Self::TakeWhile => "take_while",
            Self::FoldLeft => "fold_left",
            Self::Length => "length",
            Self::Sum => "sum",
            Self::All => "all",
            Self::Any => "any",
            Self::CountBy => "count_by",
            Self::Find => "find",
            Self::First => "first",
            Self::SeqToList => "to_list",
        }
    }
}

pub(super) struct Step {
    pub(super) kind: StepKind,
    pub(super) args: Vec<Expr>,
    pub(super) sum_dict: Option<Dict>,
    pub(super) arg_first: bool,
    pub(super) is_seq: bool,
    pub(super) span: Span,
    pub(super) out_ty: Option<TypeRef>,
    pub(super) elem_out_ty: Option<TypeRef>,
}

impl Step {
    fn safety(&self, lang: &Known<'_>) -> ExprSafety {
        match self.kind {
            StepKind::Map
            | StepKind::Filter
            | StepKind::FilterMap
            | StepKind::TakeWhile
            | StepKind::All
            | StepKind::Any
            | StepKind::CountBy
            | StepKind::Find => classify_lambda1_safety(&self.args[0], lang),
            StepKind::Take => classify_expr_safety(&self.args[0], lang),
            StepKind::Length | StepKind::First | StepKind::SeqToList => ExprSafety::Total,
            StepKind::FoldLeft => classify_lambda2_safety(&self.args[0], lang),
            StepKind::Sum => {
                let is_canonical = self.sum_dict.as_ref().is_some_and(|d| {
                    matches!(
                        d,
                        Dict::Instance { module, .. }
                            if lang.get(Lang::Instances).is_some_and(|(m, _)| m == module)
                    )
                });
                if is_canonical {
                    ExprSafety::Total
                } else {
                    ExprSafety::PartialPure
                }
            }
        }
    }

    pub(super) fn arg_first_safe(&self) -> bool {
        !self.arg_first || self.args.iter().all(droppable)
    }
}

fn collect_chain_steps<'a>(
    e: &'a Expr,
    lang: &Known<'_>,
) -> (Vec<Step>, &'a Expr, PipelineEval, Option<FusionSkipReason>) {
    let mut rev_steps: Vec<Step> = Vec::new();
    let mut cur: &Expr = e;
    let mut in_seq = false;
    let mut arg_order_skip = None;

    loop {
        let matched = if rev_steps.is_empty() {
            match_any_step(cur, lang)
        } else if in_seq {
            match_seq_step(cur, lang)
        } else if let Some(m) = match_step(cur, lang) {
            Some(m)
        } else {
            match_seq_step(cur, lang).filter(|m| m.kind == StepKind::SeqToList)
        };
        let Some(m) = matched else {
            break;
        };
        if !rev_steps.is_empty() && m.kind.is_consumer() && m.kind != StepKind::SeqToList {
            break;
        }
        if rev_steps.is_empty() {
            in_seq = m.is_seq;
        } else if m.kind == StepKind::SeqToList {
            in_seq = true;
        }
        let elem_out_ty = if m.kind.is_consumer() {
            None
        } else {
            step_elem_out_ty(cur.ty.as_ref(), m.is_seq, lang)
        };
        let step = Step {
            kind: m.kind,
            args: m.args.into_iter().cloned().collect(),
            sum_dict: m.sum_dict,
            arg_first: m.arg_first,
            is_seq: m.is_seq,
            span: cur.span,
            out_ty: cur.ty.clone(),
            elem_out_ty,
        };
        if !step.arg_first_safe() {
            arg_order_skip = Some(FusionSkipReason::ArgumentEvaluationOrder);
            break;
        }
        rev_steps.push(step);
        cur = m.inner;
    }
    rev_steps.reverse();
    let eval = if rev_steps.last().is_some_and(|s| s.is_seq) {
        PipelineEval::Lazy
    } else {
        PipelineEval::Strict
    };
    (rev_steps, cur, eval, arg_order_skip)
}

fn step_names(steps: &[Step]) -> Vec<String> {
    steps.iter().map(|s| s.kind.as_str().to_owned()).collect()
}

fn fuse_chain(
    e: &mut Expr,
    fresh: &mut usize,
    lang: &Known<'_>,
    mode: FuseMode,
    report: Option<&mut FusionReport>,
) -> bool {
    let (steps, cur, eval, arg_order_skip) = collect_chain_steps(e, lang);
    if steps.is_empty() {
        if let Some(rep) = report {
            if let Some(reason) = arg_order_skip {
                rep.record_skipped(e.span, PipelineProducerKind::ListValue, Vec::new(), reason);
            } else if let Some((pk, stage, reason)) = match_effectful_pipeline_call(e, lang) {
                rep.record_skipped(e.span, pk, vec![stage.to_owned()], reason);
            }
        }
        return false;
    }
    let first_is_seq = steps[0].is_seq;
    let (producer, prefix_safety, from_known) = classify_producer(cur, first_is_seq, lang);
    let prod_kind = producer.producer_kind(eval);
    if eval == PipelineEval::Lazy && !steps.last().is_some_and(|s| s.kind.is_consumer()) {
        return false;
    }
    if mode == FuseMode::DeferKnownLists && producer.is_known_static(lang) {
        if let Some(rep) = report {
            rep.record_skipped(
                e.span,
                prod_kind,
                step_names(&steps),
                FusionSkipReason::DeferredByMode,
            );
        }
        return false;
    }
    let selected = select_segment(
        producer,
        prefix_safety,
        from_known,
        eval,
        &steps,
        lang,
        mode,
    );
    let (producer, start_idx, end_idx) = match selected {
        Ok(sel) => sel,
        Err(reason) => {
            if let Some(rep) = report {
                let candidate = steps.len() >= 2
                    || from_known
                    || matches!(prod_kind, PipelineProducerKind::SeqValue);
                if candidate {
                    rep.record_skipped(e.span, prod_kind, step_names(&steps), reason);
                }
            }
            return false;
        }
    };

    let loop_kind = producer.loop_kind();
    let fused_stage_names = step_names(&steps[start_idx..end_idx]);
    let mut iter = steps.into_iter().skip(start_idx);
    let fused_steps: Vec<Step> = iter.by_ref().take(end_idx - start_idx).collect();
    let tail_steps: Vec<Step> = iter.collect();

    if let Some(rep) = report {
        rep.record_fused(e.span, prod_kind, fused_stage_names, loop_kind);
    }

    let mut fused_expr = emit_fused_segment(producer, fused_steps, fresh, lang);
    for tail in tail_steps {
        fused_expr = wrap_step_expr(fused_expr, tail, lang);
    }
    *e = fused_expr;
    true
}
