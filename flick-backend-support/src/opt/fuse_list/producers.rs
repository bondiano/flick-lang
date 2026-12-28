//! Extended producer and stage recognition for `Bytes`, `OwnedArray`/`Slice`,
//! `List.take_while`, and lazy `Seq` iterator pipelines (`#2561`).
//!
//! All stdlib recognizers check `lang.builtin(module)` or `lang.is(...)` so a
//! user module that shadows `Bytes`, `OwnedArray`, `Seq`, or `List` is never
//! rewritten.

use std::mem;

use super::recognize::{MatchedStep, is_named_lang, list_elem_ty};
use super::report::{FusionSkipReason, PipelineProducerKind};
use super::{Step, StepKind};
use crate::Known;
use crate::ir::{Dict, Expr, ExprKind, IrType, Lang, Stage, TypeRef};

/// Evaluation discipline of a matched pipeline chain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum PipelineEval {
    /// Eager collection pipeline (`List`, `Bytes.to_list`, `OwnedArray.into_list`,
    /// `OwnedArray.slice_to_list`): intermediate stages complete before the next
    /// stage observes element 0.
    Strict,
    /// Lazy pull-based iterator pipeline (`Seq`): stages interleave per element
    /// by definition and short-circuit immediately on `take` / `take_while` /
    /// `any` / `all` / `find` / `first`.
    Lazy,
}

/// Matched `Bytes` producer (`Bytes.to_list bs`, `Bytes.bytes_to_seq bs`, or
/// `Collections.to_seq bs` resolved to `Bytes`).
pub(super) struct BytesMatch {
    pub(super) source: Expr,
    pub(super) orig: Expr,
    pub(super) is_seq: bool,
}

/// Matched `OwnedArray` or borrowed `OwnedArray.Slice` producer
/// (`OwnedArray.into_list arr`, `OwnedArray.slice_to_list sl`).
pub(super) struct OwnedArrayMatch {
    pub(super) source: Expr,
    pub(super) orig: Expr,
    pub(super) elem_ty: Option<TypeRef>,
    pub(super) region_ty: Option<TypeRef>,
    pub(super) stage: Stage,
    pub(super) is_slice: bool,
}

/// Matched `Seq.range` / `Seq.range_to` producer.
pub(super) struct SeqRangeMatch {
    pub(super) start: Expr,
    pub(super) until: Expr,
    pub(super) inclusive: bool,
    pub(super) orig: Expr,
}

/// Matched `Seq.from` infinite ascending integer producer.
pub(super) struct SeqFromMatch {
    pub(super) start: Expr,
    pub(super) orig: Expr,
}

/// Matched `Seq.unfold step seed` stateful iterator producer.
pub(super) struct SeqUnfoldMatch {
    pub(super) step: Expr,
    pub(super) seed: Expr,
    pub(super) elem_ty: Option<TypeRef>,
    pub(super) state_ty: Option<TypeRef>,
    pub(super) orig: Expr,
}

/// Matched `List.initialize n f` producer (`0..n` mapped through `f`).
pub(super) struct ListInitMatch {
    pub(super) count: Expr,
    pub(super) func: Expr,
    pub(super) orig: Expr,
}

/// Matched `Seq.singleton elem` producer.
pub(super) struct SeqSingleMatch {
    pub(super) elem: Expr,
    pub(super) orig: Expr,
}

/// Recognizes `List.Core.initialize n f` or `List.initialize n f` when built-in.
pub(super) fn match_list_initialize(e: &Expr, lang: &Known<'_>) -> Option<ListInitMatch> {
    let (head, args) = e.pure_spine();
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    if matches!(module.as_str(), "List" | "List.Core")
        && lang.builtin(module)
        && name == "initialize"
        && args.len() == 2
    {
        return Some(ListInitMatch {
            count: args[0].clone(),
            func: args[1].clone(),
            orig: e.clone(),
        });
    }
    None
}

/// Recognizes `Bytes.to_list bs` (strict `List Int` producer) when `Bytes` is
/// canonical and both `Bytes.length` and `Bytes.get_proven` roles are present.
pub(super) fn match_bytes_to_list(e: &Expr, lang: &Known<'_>) -> Option<BytesMatch> {
    if !bytes_fusion_ready(lang) {
        return None;
    }
    let ExprKind::App {
        func,
        arg,
        stage: Stage::Pure,
        ..
    } = &e.kind
    else {
        return None;
    };
    let ExprKind::Global { module, name, .. } = &func.kind else {
        return None;
    };
    if module == "Bytes" && lang.builtin("Bytes") && name == "to_list" {
        return Some(BytesMatch {
            source: (**arg).clone(),
            orig: e.clone(),
            is_seq: false,
        });
    }
    None
}

/// Recognizes `Bytes.bytes_to_seq bs` or `Collections.ToSeq(Bytes).to_seq bs`.
pub(super) fn match_bytes_to_seq(e: &Expr, lang: &Known<'_>) -> Option<BytesMatch> {
    if !bytes_fusion_ready(lang) {
        return None;
    }
    let ExprKind::App {
        func,
        arg,
        stage: Stage::Pure,
        ..
    } = &e.kind
    else {
        return None;
    };
    let is_bytes_seq = match &func.kind {
        ExprKind::Global { module, name, .. } => {
            module == "Bytes" && lang.builtin("Bytes") && name == "bytes_to_seq"
        }
        ExprKind::Method {
            dict: Dict::Instance { module, .. },
            name,
            ..
        } => module == "Bytes" && lang.builtin("Bytes") && name == "to_seq",
        _ => false,
    };
    is_bytes_seq.then(|| BytesMatch {
        source: (**arg).clone(),
        orig: e.clone(),
        is_seq: true,
    })
}

pub(super) fn bytes_fusion_ready(lang: &Known<'_>) -> bool {
    lang.builtin("Bytes")
        && lang.get(Lang::BytesLength).is_some()
        && lang.get(Lang::BytesGetProven).is_some()
}

/// Recognizes `OwnedArray.into_list arr` / `OwnedArray.slice_to_list sl` (and
/// their `raw_*` internals) when `OwnedArray` and `OwnedArray.Core` are canonical.
pub(super) fn match_owned_array_producer(e: &Expr, lang: &Known<'_>) -> Option<OwnedArrayMatch> {
    if !(lang.builtin("OwnedArray") && lang.builtin("OwnedArray.Core")) {
        return None;
    }
    let ExprKind::App {
        func, arg, stage, ..
    } = &e.kind
    else {
        return None;
    };
    let head = match &func.kind {
        ExprKind::Dicts(inner, _) => &**inner,
        _ => &**func,
    };
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    if !matches!(module.as_str(), "OwnedArray" | "OwnedArray.Core") {
        return None;
    }
    let is_slice = match name.as_str() {
        "into_list" | "raw_into_list" => false,
        "slice_to_list" | "raw_slice_to_list" => true,
        _ => return None,
    };
    let (region_ty, arg_elem_ty) = owned_array_arg_types(arg.ty.as_ref(), is_slice);
    let elem_ty = list_elem_ty(e.ty.as_ref(), lang).or(arg_elem_ty);
    if !is_slice && elem_ty.as_ref().is_some_and(is_affine_elem_ty) {
        return None;
    }
    Some(OwnedArrayMatch {
        source: (**arg).clone(),
        orig: e.clone(),
        elem_ty,
        region_ty,
        stage: *stage,
        is_slice,
    })
}

fn is_affine_elem_ty(ty: &TypeRef) -> bool {
    match &**ty {
        IrType::Named { name, args, .. } => {
            matches!(name.as_str(), "Owned" | "OwnedArray" | "Slice")
                || args.iter().any(is_affine_elem_ty)
        }
        IrType::Tuple(xs) => xs.iter().any(is_affine_elem_ty),
        IrType::Record { fields, .. } => fields.iter().any(|(_, t)| is_affine_elem_ty(t)),
        _ => false,
    }
}

fn owned_array_arg_types(
    arg_ty: Option<&TypeRef>,
    is_slice: bool,
) -> (Option<TypeRef>, Option<TypeRef>) {
    let Some(ty) = arg_ty else {
        return (None, None);
    };
    match &**ty {
        IrType::Named { args, .. } if is_slice && args.len() == 2 => {
            (Some(args[0].clone()), Some(args[1].clone()))
        }
        IrType::Named { args, .. } if args.len() == 1 => (None, Some(args[0].clone())),
        _ => (None, None),
    }
}

/// Recognizes `List.Slice.take_while p xs`.
pub(super) fn match_list_take_while<'a>(e: &'a Expr, lang: &Known<'_>) -> Option<MatchedStep<'a>> {
    if !lang.builtin("List.Slice") {
        return None;
    }
    let ExprKind::App {
        func,
        arg: list_arg,
        stage: Stage::Pure,
        arg_first,
    } = &e.kind
    else {
        return None;
    };
    let (head, args) = func.pure_spine();
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    if matches!(module.as_str(), "List" | "List.Slice")
        && lang.builtin(module)
        && name == "take_while"
        && args.len() == 1
    {
        return Some(MatchedStep {
            kind: StepKind::TakeWhile,
            args,
            sum_dict: None,
            arg_first: *arg_first,
            inner: list_arg,
            is_seq: false,
        });
    }
    None
}

/// Recognizes pure `Seq` combinator steps and strict `Seq` consumers.
pub(super) fn match_seq_step<'a>(e: &'a Expr, lang: &Known<'_>) -> Option<MatchedStep<'a>> {
    let ExprKind::App {
        func,
        arg: seq_arg,
        stage: Stage::Pure,
        arg_first,
    } = &e.kind
    else {
        return None;
    };
    let (head, mut args) = func.pure_spine();
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    let seq_builtin = module == "Seq" && lang.builtin("Seq");
    let kind = if (lang.is(Lang::SeqCollect, module, name)
        || lang.is(Lang::SeqToList, module, name))
        && args.is_empty()
    {
        StepKind::SeqToList
    } else if lang.is(Lang::SeqMap, module, name) && args.len() == 1 {
        StepKind::Map
    } else if lang.is(Lang::SeqFilter, module, name) && args.len() == 1 {
        StepKind::Filter
    } else if lang.is(Lang::SeqTake, module, name) && args.len() == 1 {
        StepKind::Take
    } else if seq_builtin {
        match (name.as_str(), args.len()) {
            ("filter_map", 1) => StepKind::FilterMap,
            ("take_while", 1) => StepKind::TakeWhile,
            ("fold_pure", 2) => StepKind::FoldLeft,
            ("any", 1) => StepKind::Any,
            ("all", 1) => StepKind::All,
            ("find", 1) => StepKind::Find,
            ("first", 0) => StepKind::First,
            _ => return None,
        }
    } else {
        return None;
    };
    if matches!(kind, StepKind::FilterMap | StepKind::Find | StepKind::First)
        && (lang.get(Lang::Option).is_none()
            || lang.get(Lang::Some).is_none()
            || lang.get(Lang::None).is_none())
    {
        return None;
    }
    Some(MatchedStep {
        kind,
        args: mem::take(&mut args),
        sum_dict: None,
        arg_first: *arg_first,
        inner: seq_arg,
        is_seq: true,
    })
}

/// Recognizes an effectful `List` or `Seq` pipeline call that must be declined
/// with [`FusionSkipReason::UnresolvedEffect`] so it appears in the report.
pub(super) fn match_effectful_pipeline_call(
    e: &Expr,
    lang: &Known<'_>,
) -> Option<(PipelineProducerKind, &'static str, FusionSkipReason)> {
    let ExprKind::App { func, stage, .. } = &e.kind else {
        return None;
    };
    let mut head = func.as_ref();
    while let ExprKind::App { func: inner, .. } = &head.kind {
        head = inner;
    }
    let head = match &head.kind {
        ExprKind::Dicts(inner, _) => inner.as_ref(),
        _ => head,
    };
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    if module == "Seq"
        && lang.builtin("Seq")
        && matches!(
            name.as_str(),
            "fold" | "fold_effect" | "each" | "each_effect"
        )
    {
        let stage_name = match name.as_str() {
            "fold" | "fold_effect" => "seq_fold_effect",
            _ => "seq_each_effect",
        };
        return Some((
            PipelineProducerKind::SeqValue,
            stage_name,
            FusionSkipReason::UnresolvedEffect,
        ));
    }
    if matches!(module.as_str(), "List" | "List.Core")
        && lang.builtin(module)
        && *stage != Stage::Pure
        && matches!(
            name.as_str(),
            "map"
                | "map_effect"
                | "filter"
                | "filter_map"
                | "fold_left"
                | "fold_effect"
                | "each"
                | "each_effect"
        )
    {
        let stage_name = match name.as_str() {
            "map" | "map_effect" => "list_map_effect",
            "filter" => "list_filter_effect",
            "filter_map" => "list_filter_map_effect",
            "each" | "each_effect" => "list_each_effect",
            _ => "list_fold_effect",
        };
        return Some((
            PipelineProducerKind::ListValue,
            stage_name,
            FusionSkipReason::UnresolvedEffect,
        ));
    }
    None
}

/// Recognizes `Seq.range` / `Seq.range_to` (or `Flick.Seq.range` / `range_to`).
pub(super) fn match_seq_range(e: &Expr, lang: &Known<'_>) -> Option<SeqRangeMatch> {
    let (head, args) = e.pure_spine();
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let seq_builtin = module == "Seq" && lang.builtin("Seq");
    let inclusive = if lang.is(Lang::SeqRange, module, name) || (seq_builtin && name == "range") {
        false
    } else if lang.is(Lang::SeqRangeTo, module, name) || (seq_builtin && name == "range_to") {
        true
    } else {
        return None;
    };
    Some(SeqRangeMatch {
        start: args[0].clone(),
        until: args[1].clone(),
        inclusive,
        orig: e.clone(),
    })
}

/// Recognizes `Seq.from start` or `Flick.Seq.from start`.
pub(super) fn match_seq_from(e: &Expr, lang: &Known<'_>) -> Option<SeqFromMatch> {
    let (head, args) = e.pure_spine();
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    let is_from = lang.is(Lang::SeqFrom, module, name)
        || (module == "Seq" && lang.builtin("Seq") && name == "from");
    is_from.then(|| SeqFromMatch {
        start: args[0].clone(),
        orig: e.clone(),
    })
}

/// Recognizes `Seq.of_list xs`.
pub(super) fn match_seq_of_list<'a>(e: &'a Expr, lang: &Known<'_>) -> Option<&'a Expr> {
    if !lang.builtin("Seq") {
        return None;
    }
    let (head, args) = e.pure_spine();
    if let ExprKind::Global { module, name, .. } = &head.kind
        && module == "Seq"
        && name == "of_list"
        && args.len() == 1
    {
        Some(args[0])
    } else {
        None
    }
}

/// Recognizes `Seq.empty`.
pub(super) fn match_seq_empty(e: &Expr, lang: &Known<'_>) -> bool {
    lang.builtin("Seq")
        && matches!(&e.kind, ExprKind::Global { module, name, .. } if module == "Seq" && name == "empty")
}

/// Recognizes `Seq.singleton x`.
pub(super) fn match_seq_singleton(e: &Expr, lang: &Known<'_>) -> Option<SeqSingleMatch> {
    if !lang.builtin("Seq") {
        return None;
    }
    let (head, args) = e.pure_spine();
    if let ExprKind::Global { module, name, .. } = &head.kind
        && module == "Seq"
        && name == "singleton"
        && args.len() == 1
    {
        Some(SeqSingleMatch {
            elem: args[0].clone(),
            orig: e.clone(),
        })
    } else {
        None
    }
}

/// Recognizes `Seq.unfold step seed` when `Option` and `Some` roles are available.
pub(super) fn match_seq_unfold(e: &Expr, lang: &Known<'_>) -> Option<SeqUnfoldMatch> {
    if !lang.builtin("Seq") || lang.get(Lang::Option).is_none() || lang.get(Lang::Some).is_none() {
        return None;
    }
    let (head, args) = e.pure_spine();
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    if module == "Seq" && name == "unfold" && args.len() == 2 {
        let elem_ty = seq_elem_ty(e.ty.as_ref(), lang);
        let state_ty = args[1].ty.clone();
        Some(SeqUnfoldMatch {
            step: args[0].clone(),
            seed: args[1].clone(),
            elem_ty,
            state_ty,
            orig: e.clone(),
        })
    } else {
        None
    }
}

/// Extracts the element type `T` from `Seq T`.
pub(super) fn seq_elem_ty(seq_ty: Option<&TypeRef>, lang: &Known<'_>) -> Option<TypeRef> {
    let ty = seq_ty?;
    if !is_named_lang(ty, Lang::Seq, lang) {
        return None;
    }
    match &**ty {
        IrType::Named { args, .. } if !args.is_empty() => args.last().cloned(),
        _ => None,
    }
}

/// Re-wraps an unfused `List.Slice.take_while` or `Seq.*` step back into its
/// canonical stdlib call expression.
pub(super) fn wrap_ext_step_expr(inner: Expr, step: Step, lang: &Known<'_>) -> Expr {
    let (module, name): (&str, &str) = if step.is_seq {
        match step.kind {
            StepKind::Map => lang.get(Lang::SeqMap).unwrap_or(("Seq", "map")),
            StepKind::Filter => lang.get(Lang::SeqFilter).unwrap_or(("Seq", "filter")),
            StepKind::FilterMap => ("Seq", "filter_map"),
            StepKind::Take => lang.get(Lang::SeqTake).unwrap_or(("Seq", "take")),
            StepKind::TakeWhile => ("Seq", "take_while"),
            StepKind::FoldLeft => ("Seq", "fold_pure"),
            StepKind::Any => ("Seq", "any"),
            StepKind::All => ("Seq", "all"),
            StepKind::Find => ("Seq", "find"),
            StepKind::First => ("Seq", "first"),
            StepKind::SeqToList => lang
                .get(Lang::SeqCollect)
                .or_else(|| lang.get(Lang::SeqToList))
                .unwrap_or(("Seq", "to_list")),
            _ => unreachable!("non-Seq step marked is_seq"),
        }
    } else {
        match step.kind {
            StepKind::TakeWhile => ("List.Slice", "take_while"),
            _ => unreachable!("wrap_ext_step_expr only handles extended steps"),
        }
    };
    let mut head = Expr::new(
        ExprKind::Global {
            module: module.to_owned(),
            name: name.to_owned(),
            type_args: Vec::new(),
        },
        step.span,
    );
    for arg in step.args {
        head = Expr::new(
            ExprKind::App {
                func: Box::new(head),
                arg: Box::new(arg),
                stage: Stage::Pure,
                arg_first: false,
            },
            step.span,
        );
    }
    Expr::with_ty(
        ExprKind::App {
            func: Box::new(head),
            arg: Box::new(inner),
            stage: Stage::Pure,
            arg_first: step.arg_first,
        },
        step.span,
        step.out_ty,
    )
}

/// Whether `e` is a fusable `Bytes`, `OwnedArray`, or `Seq` prefix for `let`
/// absorption in `lets.rs`.
pub(super) fn is_fusable_ext_prefix(e: &Expr, lang: &Known<'_>) -> bool {
    match_list_initialize(e, lang).is_some()
        || match_bytes_to_list(e, lang).is_some()
        || match_bytes_to_seq(e, lang).is_some()
        || match_owned_array_producer(e, lang).is_some()
        || match_seq_step(e, lang).is_some()
        || match_seq_range(e, lang).is_some()
        || match_seq_from(e, lang).is_some()
        || match_seq_of_list(e, lang).is_some()
        || match_seq_singleton(e, lang).is_some()
        || match_seq_unfold(e, lang).is_some()
        || match_seq_empty(e, lang)
        || matches!(
            &e.kind,
            ExprKind::Generate {
                strict: false,
                sync: false,
                limit: None,
                ..
            }
        )
}
