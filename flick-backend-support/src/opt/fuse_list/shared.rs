//! Two folds over one `let` producer in one loop (`#2478`, `#2561`):
//! `let ys = List.map f xs; (List.sum ys, List.count_by p ys)` computes each
//! element once, hands it to both accumulators, and builds no `ys`.
//!
//! When a `let` producer has multiple consumers that cannot safely share a
//! loop (e.g. >2 consumers, non-fold consumer, intervening mutation/aliasing,
//! or conflicting partial callbacks), the intermediate stays materialized and
//! a structured skip reason is recorded in [`FusionReport`].

use std::vec::IntoIter;

use super::lets::{collect_block_uses, stmt_target_mut, stmt_target_ref};
use super::producers::PipelineEval;
use super::recognize::match_step;
use super::report::{FusedLoopKind, FusionReport, FusionSkipReason, PipelineProducerKind};
use super::rewrite::emit_shared_segment;
use super::safety::classify_intervening_hazard;
use super::{
    FuseMode, Producer, Step, StepKind, classify_producer, collect_chain_steps, segment_end,
};
use crate::Known;
use crate::ir::{BinOp, Expr, ExprKind, Pat, Stmt};
use crate::opt::walk::{droppable, total};

/// Fuses the first producer of a block that two folds share, recording fused
/// or materialized multi-consumer decisions in `report`.
pub(super) fn fuse_shared_with_report(
    stmts: &mut Vec<Stmt>,
    result: &mut Expr,
    fresh: &mut usize,
    lang: &Known<'_>,
    mode: FuseMode,
    mut report: Option<&mut FusionReport>,
) -> bool {
    let (uses, _) = collect_block_uses(stmts, result, lang);
    for (at, use_info) in uses.iter().enumerate() {
        let Some((count, last)) = *use_info else {
            continue;
        };
        if count < 2 {
            continue;
        }
        let Stmt::Let {
            pat: Pat::Bind(name),
            value,
            ..
        } = &stmts[at]
        else {
            continue;
        };
        let span = value.span;
        if mode == FuseMode::MultiStepRange {
            if let Some(rep) = report.as_deref_mut() {
                let prod_kind = producer_kind_of_let(value, lang);
                let reason = if count == 2
                    && shared_list(stmts, result, at, last, lang, FuseMode::All).is_ok()
                {
                    FusionSkipReason::DeferredByMode
                } else {
                    FusionSkipReason::MultiConsumerMaterialized
                };
                rep.record_skipped(span, prod_kind, vec!["shared_consumers".to_owned()], reason);
            }
            continue;
        }
        if count > 2 {
            if let Some(rep) = report.as_deref_mut() {
                rep.record_skipped(
                    span,
                    producer_kind_of_let(value, lang),
                    vec!["shared_consumers".to_owned()],
                    FusionSkipReason::MultiConsumerMaterialized,
                );
            }
            continue;
        }
        match shared_list(stmts, result, at, last, lang, mode) {
            Ok(shared) => {
                let prod_kind = shared.producer.producer_kind(PipelineEval::Strict);
                let stages: Vec<String> = shared
                    .steps
                    .iter()
                    .map(|s| s.kind.as_str().to_owned())
                    .collect();
                if let Some(rep) = report.as_deref_mut() {
                    rep.record_fused(span, prod_kind, stages, FusedLoopKind::SharedMultiFoldLoop);
                }
                let (run, results) =
                    emit_shared_segment(shared.producer, shared.steps, fresh, lang);
                let mut results = results.into_iter();
                let targets = stmts[at + 1..].iter_mut().filter_map(stmt_target_mut);
                for target in targets.chain([result]) {
                    replace_folds(target, &shared.name, lang, &mut results);
                }
                stmts.splice(at..=at, run);
                return true;
            }
            Err((prod_kind, reason)) => {
                if let Some(rep) = report.as_deref_mut() {
                    let _ = name;
                    rep.record_skipped(
                        span,
                        prod_kind,
                        vec!["shared_consumers".to_owned()],
                        reason,
                    );
                }
            }
        }
    }
    false
}

fn producer_kind_of_let(value: &Expr, lang: &Known<'_>) -> PipelineProducerKind {
    let (steps, source, eval, _) = collect_chain_steps(value, lang);
    let first_is_seq = steps.first().is_some_and(|s| s.is_seq);
    let (producer, _, _) = classify_producer(source, first_is_seq, lang);
    producer.producer_kind(eval)
}

struct Shared {
    name: String,
    producer: Producer,
    /// The steps that make the list, then the two folds.
    steps: Vec<Step>,
}

/// The list the statement `at` binds, if one loop can run its two uses. The
/// second of them is in the statement `last`, or in `result` after them all.
fn shared_list(
    stmts: &[Stmt],
    result: &Expr,
    at: usize,
    last: usize,
    lang: &Known<'_>,
    mode: FuseMode,
) -> Result<Shared, (PipelineProducerKind, FusionSkipReason)> {
    let Stmt::Let {
        pat: Pat::Bind(name),
        value,
        ..
    } = &stmts[at]
    else {
        return Err((
            PipelineProducerKind::ListValue,
            FusionSkipReason::MultiConsumerMaterialized,
        ));
    };
    let (mut steps, source, eval, _) = collect_chain_steps(value, lang);
    let first_is_seq = steps.first().is_some_and(|s| s.is_seq);
    let (producer, source_safety, generated) = classify_producer(source, first_is_seq, lang);
    let prod_kind = producer.producer_kind(eval);
    if eval == PipelineEval::Lazy || steps.iter().any(|step| step.kind.is_consumer()) {
        return Err((prod_kind, FusionSkipReason::MultiConsumerMaterialized));
    }

    let mut folds = Folds {
        name,
        lang,
        found: Vec::new(),
    };
    let mut bound = Vec::new();
    for (offset, stmt) in stmts[at + 1..last].iter().enumerate() {
        let unobserved = match stmt {
            Stmt::Let { pat, value, .. } => {
                pat.binders(&mut bound);
                pat.irrefutable() && folds.run_first(value)
            }
            Stmt::Var { name, value, .. } => {
                bound.push(name);
                folds.run_first(value)
            }
            Stmt::Fun { name, .. } => {
                bound.push(name);
                true
            }
            Stmt::Assign(_, value) | Stmt::Expr(value) => folds.run_first(value),
        };
        if !unobserved {
            let hazard =
                classify_intervening_hazard(&stmts[at + 1 + offset..=at + 1 + offset], lang);
            return Err((prod_kind, hazard));
        }
    }
    let Some(end) = stmts.get(last).map_or(Some(result), stmt_target_ref) else {
        return Err((prod_kind, FusionSkipReason::MultiConsumerMaterialized));
    };
    if !folds.run_first(end) || folds.found.len() != 2 {
        return Err((prod_kind, FusionSkipReason::MultiConsumerMaterialized));
    }
    // The folds move above the statements between, so they cannot read them.
    let mut arguments = folds.found.iter().flat_map(|fold| &fold.args);
    if arguments.any(|arg| bound.iter().any(|name| arg.uses(name) > 0)) {
        return Err((prod_kind, FusionSkipReason::MultiConsumerMaterialized));
    }

    if mode == FuseMode::DeferKnownLists && producer.is_known_static(lang) {
        return Err((prod_kind, FusionSkipReason::DeferredByMode));
    }
    steps.extend(folds.found);
    let (end_idx, block_reason) = segment_end(&producer, &steps, 0, generated, source_safety, lang);
    if end_idx == steps.len() {
        Ok(Shared {
            name: name.clone(),
            producer,
            steps,
        })
    } else {
        Err((
            prod_kind,
            block_reason.unwrap_or(FusionSkipReason::MultiConsumerMaterialized),
        ))
    }
}

/// The folds over the list `name`, in the order they run.
struct Folds<'a> {
    name: &'a str,
    lang: &'a Known<'a>,
    found: Vec<Step>,
}

impl Folds<'_> {
    /// Collects the folds of `e` until there are two. Returns `false` if
    /// something that can be observed may run before the second.
    fn run_first(&mut self, e: &Expr) -> bool {
        if self.found.len() == 2 {
            return true;
        }
        if is_fold_over(e, self.name, self.lang) {
            self.found.extend(collect_chain_steps(e, self.lang).0);
            return true;
        }
        if e.uses(self.name) == 0 {
            return droppable(e);
        }
        match &e.kind {
            ExprKind::Tuple(items) | ExprKind::List(items) => {
                items.iter().all(|item| self.run_first(item))
            }
            ExprKind::Record(fields) => fields.iter().all(|(_, value)| self.run_first(value)),
            ExprKind::Field(inner, _) | ExprKind::Not(inner) | ExprKind::Neg(_, inner) => {
                self.run_first(inner)
            }
            ExprKind::Binary(op, left, right) if !matches!(op, BinOp::And | BinOp::Or) => {
                self.run_first(left)
                    && self.run_first(right)
                    && (total(*op) || self.found.len() == 2)
            }
            // The call runs after its argument, and after both folds.
            ExprKind::App { func, arg, .. } => {
                func.uses(self.name) == 0
                    && droppable(func)
                    && self.run_first(arg)
                    && self.found.len() == 2
            }
            _ => false,
        }
    }
}

/// Whether `e` reads the whole list `name` into one value, and its arguments
/// may be evaluated at any time.
fn is_fold_over(e: &Expr, name: &str, lang: &Known<'_>) -> bool {
    match_step(e, lang).is_some_and(|step| {
        matches!(
            step.kind,
            StepKind::Sum | StepKind::Length | StepKind::CountBy | StepKind::FoldLeft
        ) && matches!(&step.inner.kind, ExprKind::Local(list) if list == name)
            && (step.args.iter()).all(|arg| droppable(arg) && arg.uses(name) == 0)
    })
}

/// Puts `results` in the place of the folds over `name`, in their order.
fn replace_folds(e: &mut Expr, name: &str, lang: &Known<'_>, results: &mut IntoIter<Expr>) {
    if results.as_slice().is_empty() {
        return;
    }
    if is_fold_over(e, name, lang) {
        *e = results.next().expect("two results for two folds");
        return;
    }
    e.each_child_mut(&mut |child| replace_folds(child, name, lang, results));
}
