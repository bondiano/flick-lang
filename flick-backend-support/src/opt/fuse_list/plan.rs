//! Producer classification, static-input deferral, and soundness-gated
//! segment selection for pipeline fusion (`#1053`, `#2120`, `#2478`, `#2561`).

use super::producers::{
    BytesMatch, ListInitMatch, OwnedArrayMatch, PipelineEval, SeqFromMatch, SeqRangeMatch,
    SeqSingleMatch, SeqUnfoldMatch, match_bytes_to_list, match_bytes_to_seq, match_list_initialize,
    match_owned_array_producer, match_seq_empty, match_seq_from, match_seq_of_list,
    match_seq_range, match_seq_singleton, match_seq_unfold,
};
use super::recognize::{
    can_lower_sum, generated_total_ok, is_fusable_gen, is_fusable_lazy_gen, is_fusable_take_gen,
    match_range, option_inner_ty, some_ctor,
};
use super::report::{FusedLoopKind, FusionSkipReason, PipelineProducerKind};
use super::rewrite::wrap_unfused_step;
use super::safety::{
    ExprSafety, classify_expr_safety, classify_lambda1_safety, classify_lambda2_safety,
    exceeds_duplication_budget,
};
use super::zip::{ZipMatch, ZipWithMatch, match_zip, match_zip_with};
use super::{FuseMode, Step, StepKind};
use crate::Known;
use crate::ir::{Expr, ExprKind};

pub(super) enum Producer {
    Range { start: Box<Expr>, until: Box<Expr> },
    ListInit(Box<ListInitMatch>),
    Zip(Box<ZipMatch>),
    ZipWith(Box<ZipWithMatch>),
    Bytes(Box<BytesMatch>),
    OwnedArray(Box<OwnedArrayMatch>),
    SeqRangeInclusive(Box<SeqRangeMatch>),
    SeqFrom(Box<SeqFromMatch>),
    SeqUnfold(Box<SeqUnfoldMatch>),
    Single(Box<SeqSingleMatch>),
    Empty(Expr),
    OpaqueSeq(Expr),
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

fn is_static_bytes_expr(e: &Expr, lang: &Known<'_>) -> bool {
    if matches!(e.kind, ExprKind::Lit(_)) {
        return true;
    }
    let (head, args) = e.pure_spine();
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return false;
    };
    if module == "Bytes" && lang.builtin("Bytes") && args.len() == 1 {
        return match name.as_str() {
            "from_list" => is_static_list_expr(args[0], lang),
            "encode_utf8" | "from_string" => matches!(args[0].kind, ExprKind::Lit(_)),
            _ => false,
        };
    }
    false
}

impl Producer {
    pub(super) fn is_known_static(&self, lang: &Known<'_>) -> bool {
        match self {
            Self::Range { start, until } => {
                matches!(start.kind, ExprKind::Lit(_)) && matches!(until.kind, ExprKind::Lit(_))
            }
            Self::SeqRangeInclusive(rm) => {
                matches!(rm.start.kind, ExprKind::Lit(_))
                    && matches!(rm.until.kind, ExprKind::Lit(_))
            }
            Self::Zip(z) => {
                is_static_list_expr(&z.left, lang) && is_static_list_expr(&z.right, lang)
            }
            Self::ZipWith(zw) => {
                is_static_list_expr(&zw.left, lang) && is_static_list_expr(&zw.right, lang)
            }
            Self::Bytes(bm) => is_static_bytes_expr(&bm.source, lang),
            Self::Other(e) => matches!(e.kind, ExprKind::List(_)),
            Self::ListInit(_)
            | Self::OwnedArray(_)
            | Self::SeqFrom(_)
            | Self::SeqUnfold(_)
            | Self::Single(_)
            | Self::Empty(_)
            | Self::OpaqueSeq(_)
            | Self::Gen(_) => false,
        }
    }

    pub(super) fn producer_kind(&self, eval: PipelineEval) -> PipelineProducerKind {
        match self {
            Self::Range { .. } => {
                if eval == PipelineEval::Lazy {
                    PipelineProducerKind::SeqRange
                } else {
                    PipelineProducerKind::ListRange
                }
            }
            Self::ListInit(_) => PipelineProducerKind::ListGenerated,
            Self::Zip(_) => PipelineProducerKind::ListZip,
            Self::ZipWith(_) => PipelineProducerKind::ListZipWith,
            Self::Bytes(bm) => {
                if bm.is_seq {
                    PipelineProducerKind::SeqBytes
                } else {
                    PipelineProducerKind::Bytes
                }
            }
            Self::OwnedArray(oa) => {
                if oa.is_slice {
                    PipelineProducerKind::OwnedArraySlice
                } else {
                    PipelineProducerKind::OwnedArray
                }
            }
            Self::SeqRangeInclusive(_) => PipelineProducerKind::SeqRange,
            Self::SeqFrom(_) => PipelineProducerKind::SeqFrom,
            Self::SeqUnfold(_) => PipelineProducerKind::SeqUnfold,
            Self::Single(_) | Self::Empty(_) => PipelineProducerKind::SeqSingle,
            Self::OpaqueSeq(_) => PipelineProducerKind::SeqValue,
            Self::Gen(_) => {
                if eval == PipelineEval::Lazy {
                    PipelineProducerKind::SeqGenerated
                } else {
                    PipelineProducerKind::ListGenerated
                }
            }
            Self::Other(_) => {
                if eval == PipelineEval::Lazy {
                    PipelineProducerKind::SeqList
                } else {
                    PipelineProducerKind::ListValue
                }
            }
        }
    }

    pub(super) fn loop_kind(&self) -> FusedLoopKind {
        match self {
            Self::Range { .. } | Self::ListInit(_) | Self::SeqRangeInclusive(_) => {
                FusedLoopKind::ScalarIndexLoop
            }
            Self::Zip(_) | Self::ZipWith(_) => FusedLoopKind::TwoInputIndexLoop,
            Self::Bytes(_) => FusedLoopKind::BytesScalarLoop,
            Self::OwnedArray(_) => FusedLoopKind::OwnedArrayScalarLoop,
            Self::SeqFrom(_) | Self::SeqUnfold(_) | Self::Single(_) | Self::Empty(_) => {
                FusedLoopKind::IteratorStateLoop
            }
            Self::Gen(_) => FusedLoopKind::GeneratorLoop,
            Self::Other(_) | Self::OpaqueSeq(_) => FusedLoopKind::CollectionEachLoop,
        }
    }
}

pub(super) fn classify_producer(
    cur: &Expr,
    first_is_seq: bool,
    lang: &Known<'_>,
) -> (Producer, ExprSafety, bool) {
    if first_is_seq {
        classify_seq_producer(cur, lang)
    } else {
        classify_list_producer(cur, lang)
    }
}

pub(super) fn classify_seq_producer(cur: &Expr, lang: &Known<'_>) -> (Producer, ExprSafety, bool) {
    if let Some(rm) = match_seq_range(cur, lang) {
        if rm.inclusive {
            (
                Producer::SeqRangeInclusive(Box::new(rm)),
                ExprSafety::Total,
                true,
            )
        } else {
            (
                Producer::Range {
                    start: Box::new(rm.start),
                    until: Box::new(rm.until),
                },
                ExprSafety::Total,
                true,
            )
        }
    } else if let Some(fm) = match_seq_from(cur, lang) {
        (Producer::SeqFrom(Box::new(fm)), ExprSafety::Total, true)
    } else if let Some(bm) = match_bytes_to_seq(cur, lang) {
        (Producer::Bytes(Box::new(bm)), ExprSafety::Total, true)
    } else if let Some(list_expr) = match_seq_of_list(cur, lang) {
        let (prod, safety, _) = classify_list_producer(list_expr, lang);
        (prod, safety, true)
    } else if match_seq_empty(cur, lang) {
        (Producer::Empty(cur.clone()), ExprSafety::Total, true)
    } else if let Some(sm) = match_seq_singleton(cur, lang) {
        (Producer::Single(Box::new(sm)), ExprSafety::Total, true)
    } else if let Some(um) = match_seq_unfold(cur, lang) {
        let safety = classify_lambda1_safety(&um.step, lang);
        (Producer::SeqUnfold(Box::new(um)), safety, true)
    } else if is_fusable_lazy_gen(cur) {
        let safety = gen_safety(cur, lang);
        (Producer::Gen(cur.clone()), safety, true)
    } else {
        (
            Producer::OpaqueSeq(cur.clone()),
            ExprSafety::IteratorCleanup,
            false,
        )
    }
}

pub(super) fn classify_list_producer(cur: &Expr, lang: &Known<'_>) -> (Producer, ExprSafety, bool) {
    if let Some((start, until)) = match_range(cur, lang) {
        (
            Producer::Range {
                start: Box::new(start),
                until: Box::new(until),
            },
            ExprSafety::Total,
            true,
        )
    } else if let Some(im) = match_list_initialize(cur, lang) {
        let safety =
            classify_lambda1_safety(&im.func, lang).max(classify_expr_safety(&im.count, lang));
        (Producer::ListInit(Box::new(im)), safety, true)
    } else if let Some(z) = match_zip(cur, lang) {
        (Producer::Zip(Box::new(z)), ExprSafety::Total, true)
    } else if let Some(zw) = match_zip_with(cur, lang) {
        let safety = classify_lambda2_safety(&zw.func, lang);
        (Producer::ZipWith(Box::new(zw)), safety, true)
    } else if let Some(bm) = match_bytes_to_list(cur, lang) {
        (Producer::Bytes(Box::new(bm)), ExprSafety::Total, true)
    } else if let Some(oa) = match_owned_array_producer(cur, lang) {
        (Producer::OwnedArray(Box::new(oa)), ExprSafety::Total, true)
    } else if is_fusable_gen(cur) {
        let safety = gen_safety(cur, lang);
        (Producer::Gen(cur.clone()), safety, true)
    } else if matches!(&cur.kind, ExprKind::Generate { sync: true, .. }) {
        (
            Producer::Other(cur.clone()),
            ExprSafety::IteratorCleanup,
            false,
        )
    } else {
        (Producer::Other(cur.clone()), ExprSafety::Total, false)
    }
}

fn gen_safety(cur: &Expr, lang: &Known<'_>) -> ExprSafety {
    if generated_total_ok(cur, lang) {
        return ExprSafety::Total;
    }
    let ExprKind::Generate { body, .. } = &cur.kind else {
        unreachable!("gen_safety only called on Generate")
    };
    classify_expr_safety(body, lang).max(ExprSafety::PartialPure)
}

pub(super) fn segment_end(
    producer: &Producer,
    steps: &[Step],
    start_idx: usize,
    cur_from_rg: bool,
    prefix_safety: ExprSafety,
    lang: &Known<'_>,
) -> (usize, Option<FusionSkipReason>) {
    if cur_from_rg && !prefix_safety.is_pure() {
        return (start_idx, prefix_safety.to_skip_reason());
    }
    if matches!(producer, Producer::OpaqueSeq(_)) {
        return (start_idx, Some(FusionSkipReason::IteratorCleanupProtocol));
    }

    let mut p_total = if cur_from_rg {
        prefix_safety.is_total()
    } else {
        true
    };
    let mut k = start_idx;
    let mut gen_short_ok = true;
    let mut block_reason = None;

    while k < steps.len() {
        let step = &steps[k];
        let step_safety = step.safety(lang);
        if !step_safety.is_pure() {
            block_reason = step_safety.to_skip_reason();
            break;
        }
        let s_total = step_safety.is_total();
        if step.is_seq {
            if step.kind.is_short_circuit()
                && cur_from_rg
                && matches!(producer, Producer::Gen(g) if !is_fusable_take_gen(g))
            {
                block_reason = Some(FusionSkipReason::ChangedFailureOrder);
                break;
            }
        } else if cur_from_rg || k > start_idx {
            if step.kind.is_short_circuit() {
                let gen_ok = !cur_from_rg
                    || !matches!(producer, Producer::Gen(g) if !is_fusable_take_gen(g));
                if !gen_ok {
                    gen_short_ok = false;
                }
                if !(gen_ok && gen_short_ok) {
                    block_reason = Some(FusionSkipReason::ChangedFailureOrder);
                    break;
                }
                if !p_total {
                    block_reason = Some(FusionSkipReason::NonTotalCallback);
                    break;
                }
            } else if !(p_total || s_total) {
                block_reason = Some(FusionSkipReason::ChangedFailureOrder);
                break;
            }
        }
        if step.kind == StepKind::FilterMap && some_ctor(lang, step.elem_out_ty.as_ref()).is_none()
        {
            break;
        }
        if matches!(step.kind, StepKind::Find | StepKind::First)
            && some_ctor(lang, option_inner_ty(step.out_ty.as_ref(), lang).as_ref()).is_none()
        {
            break;
        }
        if step.kind == StepKind::Sum && !can_lower_sum(step, lang) {
            break;
        }
        p_total = p_total && s_total;
        k += 1;
    }
    if cur_from_rg
        && k > start_idx
        && let Producer::Gen(g) = producer
    {
        let step_args: Vec<&Expr> = steps[start_idx..k]
            .iter()
            .flat_map(|s| s.args.iter())
            .collect();
        if exceeds_duplication_budget(g, &step_args) {
            return (start_idx, Some(FusionSkipReason::UnboundedCodeDuplication));
        }
    }
    (k, block_reason)
}

pub(super) fn select_segment(
    mut producer: Producer,
    mut prefix_safety: ExprSafety,
    from_known: bool,
    eval: PipelineEval,
    steps: &[Step],
    lang: &Known<'_>,
    mode: FuseMode,
) -> Result<(Producer, usize, usize), FusionSkipReason> {
    let mut start_idx = 0usize;
    let mut last_reason = FusionSkipReason::InsufficientStages;
    loop {
        let cur_from_rg = start_idx == 0 && from_known;
        let (end_idx, block_reason) = segment_end(
            &producer,
            steps,
            start_idx,
            cur_from_rg,
            prefix_safety,
            lang,
        );
        if let Some(reason) = block_reason {
            last_reason = reason;
        }
        let len = end_idx - start_idx;
        let lazy_ok = if eval == PipelineEval::Lazy {
            len > 0 && steps[end_idx - 1].kind.is_consumer()
        } else {
            true
        };
        let seq_from_ok = !cur_from_rg
            || !matches!(producer, Producer::SeqFrom(_))
            || steps[start_idx..end_idx]
                .iter()
                .any(|s| s.kind.is_short_circuit());

        let (enough, mode_skip) = if !lazy_ok || !seq_from_ok || len == 0 {
            (false, false)
        } else if cur_from_rg {
            segment_enough(&producer, &steps[start_idx], len, mode)
        } else {
            (len >= 2, false)
        };
        if enough {
            return Ok((producer, start_idx, end_idx));
        }
        if mode_skip {
            last_reason = FusionSkipReason::DeferredByMode;
        }
        if eval == PipelineEval::Lazy || start_idx + 1 >= steps.len() {
            return Err(last_reason);
        }
        producer = wrap_unfused_step(producer, &steps[start_idx], lang);
        prefix_safety = ExprSafety::Total;
        start_idx += 1;
    }
}

fn segment_enough(producer: &Producer, first: &Step, len: usize, mode: FuseMode) -> (bool, bool) {
    match producer {
        Producer::Range { .. } => {
            if first.is_seq {
                (len >= 1, false)
            } else {
                let skip_single = mode == FuseMode::MultiStepRange || first.kind == StepKind::Map;
                let ok = if skip_single { len >= 2 } else { len >= 1 };
                (ok, !ok && len == 1 && mode == FuseMode::MultiStepRange)
            }
        }
        Producer::Zip(_) => {
            let ok = if mode == FuseMode::MultiStepRange {
                len >= 2
            } else {
                len >= 2 || (len == 1 && first.kind.is_consumer())
            };
            (
                ok,
                !ok && len == 1 && first.kind.is_consumer() && mode == FuseMode::MultiStepRange,
            )
        }
        Producer::ZipWith(_) => (len >= 2 || (len == 1 && first.kind.is_consumer()), false),
        Producer::ListInit(_)
        | Producer::Bytes(_)
        | Producer::OwnedArray(_)
        | Producer::SeqRangeInclusive(_)
        | Producer::SeqFrom(_)
        | Producer::SeqUnfold(_)
        | Producer::Single(_)
        | Producer::Empty(_)
        | Producer::Gen(_) => (len >= 1, false),
        Producer::Other(_) => (if first.is_seq { len >= 1 } else { len >= 2 }, false),
        Producer::OpaqueSeq(_) => (false, false),
    }
}
