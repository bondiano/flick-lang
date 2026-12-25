//! Shared IR fusion for `List` combinator chains outside `for`:
//! `List.{range, map, filter, filter_map, take, fold_left, length, sum, all, any, count_by}`
//! and single-use `let` bindings chaining them, or one `let` list two folds share.
//!
//! Two adjacent steps fuse only when interleaving their callbacks cannot
//! change which exception or divergence the program observes (`prefix_total ||
//! step_total`, and short-circuit steps `take`/`all`/`any` additionally require
//! `prefix_total` so an earlier failing element is never skipped).

mod lets;
mod recognize;
mod rewrite;
mod rewrite_driver;
mod rewrite_emit;
mod shared;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_shared;
#[cfg(test)]
mod tests_zip;
mod zip;
mod zip_emit;

use super::walk::droppable;
use crate::Known;
use crate::ir::{Dict, Expr, ExprKind, Lang, Span, TypeRef};

use lets::fuse_block_lets;
pub(super) use recognize::some_ctor;
use recognize::{
    can_lower_sum, generated_total_ok, is_fusable_gen, is_fusable_take_gen, lambda1_total,
    lambda2_total_with, list_elem_ty, match_range, match_step,
};
use rewrite::{emit_fused_segment, wrap_step_expr, wrap_unfused_step};
use shared::fuse_shared;
use zip::{ZipMatch, ZipWithMatch, match_zip, match_zip_with};

/// Controls which chains fuse in a given pass:
/// - `DeferKnownLists`: defers statically known lists (`[…]` or literal
///   `List.range`) so `#808`'s compile-time evaluator can fold them first.
/// - `All`: fuses every eligible chain (including single-step `List.range`).
/// - `MultiStepRange`: requires `len >= 2` steps for `List.range` chains so
///   single-step `range -> op` keeps the VM's native `ListRange` + `ListCallback`
///   fast path while multi-stage pipelines fuse into one loop. A list two
///   folds share is built: the loop is slower than its fast paths unless a
///   release build has optimized it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FuseMode {
    DeferKnownLists,
    All,
    MultiStepRange,
}

/// Fuses `List` combinator chains throughout `e` top-down, including
/// single-use `let` chains in blocks. Returns whether `e` changed.
pub fn fuse(e: &mut Expr, fresh: &mut usize, lang: &Known<'_>) -> bool {
    fuse_with(e, fresh, lang, FuseMode::All)
}

/// Like [`fuse`], parameterized by [`FuseMode`].
///
/// Visits `e` in pre-order, each node's children in evaluation order, with a
/// stack of its own: single-use lets inlined into one expression nest it as
/// deep as the chain is long, deeper than a component's stack allows.
pub fn fuse_with(e: &mut Expr, fresh: &mut usize, lang: &Known<'_>, mode: FuseMode) -> bool {
    let mut changed = false;
    let mut pending = vec![e];
    let mut children = Vec::new();
    while let Some(e) = pending.pop() {
        changed |= fuse_here(e, fresh, lang, mode);
        e.each_child_mut(&mut |c| children.push(c));
        pending.extend(children.drain(..).rev());
    }
    changed
}

/// Fuses the chains rooted at `e` itself until none is left.
fn fuse_here(e: &mut Expr, fresh: &mut usize, lang: &Known<'_>, mode: FuseMode) -> bool {
    let mut changed = false;
    loop {
        if let ExprKind::Block(stmts, result) = &mut e.kind
            && (fuse_block_lets(stmts, result, lang)
                || fuse_shared(stmts, result, fresh, lang, mode))
        {
            changed = true;
            continue;
        }
        if fuse_chain(e, fresh, lang, mode) {
            changed = true;
            continue;
        }
        break;
    }
    changed
}

enum Producer {
    Range { start: Box<Expr>, until: Box<Expr> },
    Zip(Box<ZipMatch>),
    ZipWith(Box<ZipWithMatch>),
    Gen(Expr),
    Other(Expr),
}

fn is_static_list_expr(e: &Expr, lang: &Known<'_>) -> bool {
    if matches!(e.kind, ExprKind::List(_)) {
        return true;
    }
    match_range(e, lang).is_some_and(|(s, u)| {
        matches!(s.kind, ExprKind::Lit(_)) && matches!(u.kind, ExprKind::Lit(_))
    })
}

impl Producer {
    fn is_known_static(&self, lang: &Known<'_>) -> bool {
        match self {
            Self::Range { start, until } => {
                matches!(start.kind, ExprKind::Lit(_)) && matches!(until.kind, ExprKind::Lit(_))
            }
            Self::Zip(z) => {
                is_static_list_expr(&z.left, lang) && is_static_list_expr(&z.right, lang)
            }
            Self::ZipWith(zw) => {
                is_static_list_expr(&zw.left, lang) && is_static_list_expr(&zw.right, lang)
            }
            Self::Other(e) => matches!(e.kind, ExprKind::List(_)),
            Self::Gen(_) => false,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum StepKind {
    Map,
    Filter,
    FilterMap,
    Take,
    FoldLeft,
    Length,
    Sum,
    All,
    Any,
    CountBy,
}

impl StepKind {
    pub(super) fn is_consumer(self) -> bool {
        matches!(
            self,
            Self::FoldLeft | Self::Length | Self::Sum | Self::All | Self::Any | Self::CountBy
        )
    }

    pub(super) fn is_short_circuit(self) -> bool {
        matches!(self, Self::Take | Self::All | Self::Any)
    }
}

pub(super) struct Step {
    pub(super) kind: StepKind,
    pub(super) args: Vec<Expr>,
    pub(super) sum_dict: Option<Dict>,
    pub(super) arg_first: bool,
    pub(super) span: Span,
    pub(super) out_ty: Option<TypeRef>,
    pub(super) elem_out_ty: Option<TypeRef>,
}

impl Step {
    pub(super) fn is_total(&self, lang: &Known<'_>) -> bool {
        match self.kind {
            StepKind::Map
            | StepKind::Filter
            | StepKind::FilterMap
            | StepKind::All
            | StepKind::Any
            | StepKind::CountBy => lambda1_total(&self.args[0]),
            StepKind::Take | StepKind::Length => true,
            StepKind::FoldLeft => lambda2_total_with(&self.args[0], lang),
            StepKind::Sum => self.sum_dict.as_ref().is_some_and(|d| {
                matches!(
                    d,
                    Dict::Instance { module, .. }
                        if lang.get(Lang::Instances).is_some_and(|(m, _)| m == module)
                )
            }),
        }
    }

    pub(super) fn arg_first_safe(&self) -> bool {
        !self.arg_first || self.args.iter().all(droppable)
    }
}

fn collect_chain_steps<'a>(e: &'a Expr, lang: &Known<'_>) -> (Vec<Step>, &'a Expr) {
    let mut rev_steps = Vec::new();
    let mut cur: &Expr = e;
    while let Some(m) = match_step(cur, lang) {
        if !rev_steps.is_empty() && m.kind.is_consumer() {
            break;
        }
        let elem_out_ty = if m.kind.is_consumer() {
            None
        } else {
            list_elem_ty(cur.ty.as_ref(), lang)
        };
        let step = Step {
            kind: m.kind,
            args: m.args.into_iter().cloned().collect(),
            sum_dict: m.sum_dict,
            arg_first: m.arg_first,
            span: cur.span,
            out_ty: cur.ty.clone(),
            elem_out_ty,
        };
        if !step.arg_first_safe() {
            break;
        }
        rev_steps.push(step);
        cur = m.inner;
    }
    rev_steps.reverse();
    (rev_steps, cur)
}

fn classify_producer(cur: &Expr, lang: &Known<'_>) -> (Producer, bool, bool) {
    if let Some((start, until)) = match_range(cur, lang) {
        (
            Producer::Range {
                start: Box::new(start),
                until: Box::new(until),
            },
            true,
            true,
        )
    } else if let Some(z) = match_zip(cur, lang) {
        (Producer::Zip(Box::new(z)), true, true)
    } else if let Some(zw) = match_zip_with(cur, lang) {
        let total = lambda2_total_with(&zw.func, lang);
        (Producer::ZipWith(Box::new(zw)), total, true)
    } else if is_fusable_gen(cur) {
        let gt = generated_total_ok(cur);
        (Producer::Gen(cur.clone()), gt, true)
    } else {
        (Producer::Other(cur.clone()), true, false)
    }
}

fn segment_end(
    producer: &Producer,
    steps: &[Step],
    start_idx: usize,
    cur_from_rg: bool,
    prefix_total: bool,
    lang: &Known<'_>,
) -> usize {
    let mut p_total = if cur_from_rg { prefix_total } else { true };
    let mut k = start_idx;
    let mut gen_short_ok = true;
    while k < steps.len() {
        let step = &steps[k];
        let s_total = step.is_total(lang);
        let ok = if cur_from_rg || k > start_idx {
            if step.kind.is_short_circuit() {
                let gen_ok = !cur_from_rg
                    || !matches!(producer, Producer::Gen(g) if !is_fusable_take_gen(g));
                if !gen_ok {
                    gen_short_ok = false;
                }
                p_total && gen_ok && gen_short_ok
            } else {
                p_total || s_total
            }
        } else {
            true
        };
        if !ok {
            break;
        }
        if step.kind == StepKind::FilterMap && some_ctor(lang, step.elem_out_ty.as_ref()).is_none()
        {
            break;
        }
        if step.kind == StepKind::Sum && !can_lower_sum(step, lang) {
            break;
        }
        p_total = p_total && s_total;
        k += 1;
    }
    k
}

fn select_segment(
    mut producer: Producer,
    mut prefix_total: bool,
    from_range_or_gen: bool,
    steps: &[Step],
    lang: &Known<'_>,
    mode: FuseMode,
) -> Option<(Producer, usize, usize)> {
    let mut start_idx = 0usize;
    loop {
        let cur_from_rg = start_idx == 0 && from_range_or_gen;
        let end_idx = segment_end(&producer, steps, start_idx, cur_from_rg, prefix_total, lang);
        let len = end_idx - start_idx;
        let enough = if cur_from_rg {
            match &producer {
                Producer::Range { .. } => {
                    let skip_single =
                        mode == FuseMode::MultiStepRange || steps[start_idx].kind == StepKind::Map;
                    if skip_single { len >= 2 } else { len >= 1 }
                }
                Producer::Zip(_) => {
                    if mode == FuseMode::MultiStepRange {
                        len >= 2
                    } else {
                        len >= 2 || (len == 1 && steps[start_idx].kind.is_consumer())
                    }
                }
                Producer::ZipWith(_) => {
                    len >= 2 || (len == 1 && steps[start_idx].kind.is_consumer())
                }
                Producer::Gen(_) => len >= 1,
                Producer::Other(_) => len >= 2,
            }
        } else {
            len >= 2
        };
        if enough {
            return Some((producer, start_idx, end_idx));
        }
        if start_idx + 1 >= steps.len() {
            return None;
        }
        producer = wrap_unfused_step(producer, &steps[start_idx], lang);
        prefix_total = true;
        start_idx += 1;
    }
}

fn fuse_chain(e: &mut Expr, fresh: &mut usize, lang: &Known<'_>, mode: FuseMode) -> bool {
    let (steps, cur) = collect_chain_steps(e, lang);
    if steps.is_empty() {
        return false;
    }
    let (producer, prefix_total, from_range_or_gen) = classify_producer(cur, lang);
    if mode == FuseMode::DeferKnownLists && producer.is_known_static(lang) {
        return false;
    }
    let Some((producer, start_idx, end_idx)) = select_segment(
        producer,
        prefix_total,
        from_range_or_gen,
        &steps,
        lang,
        mode,
    ) else {
        return false;
    };

    let mut iter = steps.into_iter().skip(start_idx);
    let fused_steps: Vec<Step> = iter.by_ref().take(end_idx - start_idx).collect();
    let tail_steps: Vec<Step> = iter.collect();

    let mut fused_expr = emit_fused_segment(producer, fused_steps, fresh, lang);
    for tail in tail_steps {
        fused_expr = wrap_step_expr(fused_expr, tail, lang);
    }
    *e = fused_expr;
    true
}
