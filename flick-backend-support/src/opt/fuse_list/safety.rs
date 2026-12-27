//! Callback purity, totality, aliasing, mutation, iterator cleanup, and code
//! duplication proofs for pipeline fusion (`#2561`).
//!
//! A pure Flick type signature does **not** establish totality: pure code may
//! diverge via recursion, trap via `Int.unsafe_div` / `BigInt` division or
//! negative power, fail a guarded match, or read/mutate an enclosing `var` or
//! storage slot. This module classifies expressions along an explicit safety
//! lattice so fusion preserves exact evaluation, mutation, cleanup, and first-
//! failure semantics.

use super::recognize::two_param_irrefutable;
use super::report::FusionSkipReason;
use super::zip::is_total_binary_global;
use crate::Known;
use crate::ir::{
    Arith, Arm, BinOp, Expr, ExprKind, Lang, Lit, Num, Stage, Stmt, StorageExpr, StorageOp,
};
use crate::opt::fuse::yields;
use crate::opt::walk::{applied, size};

/// Maximum duplicated AST node cost (`yields * step_nodes`) permitted when
/// inlining pipeline steps into a multi-yield `Generate` body.
pub(super) const MAX_DUPLICATED_STEP_NODES: usize = 256;

/// Ordered safety classification for an expression or callback body.
///
/// Higher variants represent stronger hazards that supersede weaker ones when
/// combining subexpressions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum ExprSafety {
    /// Proven pure and total: cannot mutate, perform effects, trap, or diverge.
    Total = 0,
    /// Pure (no effects, no visible mutation, no iterator cleanup), but not
    /// proven total (may diverge, trap, or fail on some inputs).
    PartialPure = 1,
    /// Performs an unresolved runtime or sync effect (`Stage != Pure`,
    /// `Perform`, `Await`, `Task`, `Lift`).
    UnresolvedEffect = 2,
    /// Participates in an explicit cleanup/disposal/sync-reader protocol
    /// (`Handle`, `Within`, `Scope.*`, `Generate { sync: true }`).
    IteratorCleanup = 3,
    /// Reads or writes mutable state visible outside the callback (outer `var`,
    /// `Ref`, `Atomic`, or non-array storage mutation).
    VisibleMutation = 4,
    /// Mutates or aliases a mutable contiguous view (`OwnedArray`, `Slice`,
    /// `Local.Array`, or `StorageOp::ArrayStore`).
    AliasedMutableView = 5,
}

impl ExprSafety {
    pub(super) const fn is_total(self) -> bool {
        matches!(self, Self::Total)
    }

    pub(super) const fn is_pure(self) -> bool {
        matches!(self, Self::Total | Self::PartialPure)
    }

    pub(super) const fn to_skip_reason(self) -> Option<FusionSkipReason> {
        match self {
            Self::Total => None,
            Self::PartialPure => Some(FusionSkipReason::NonTotalCallback),
            Self::UnresolvedEffect => Some(FusionSkipReason::UnresolvedEffect),
            Self::IteratorCleanup => Some(FusionSkipReason::IteratorCleanupProtocol),
            Self::VisibleMutation => Some(FusionSkipReason::VisibleMutation),
            Self::AliasedMutableView => Some(FusionSkipReason::AliasedMutableView),
        }
    }
}

/// Classifies the purity, mutation, aliasing, cleanup, and totality properties
/// of `expr` under `lang`.
pub(super) fn classify_expr_safety(expr: &Expr, lang: &Known<'_>) -> ExprSafety {
    let mut local_vars = Vec::new();
    classify_inner(expr, &mut local_vars, lang)
}

/// Classifies a 1-argument pipeline callback (`map`, `filter`, `filter_map`,
/// `take_while`, `any`, `all`, `count_by`, `find`, `unfold`).
pub(super) fn classify_lambda1_safety(f: &Expr, lang: &Known<'_>) -> ExprSafety {
    match &f.kind {
        ExprKind::Lambda { params, body } if params.len() == 1 => {
            if params[0].stage != Stage::Pure {
                return ExprSafety::UnresolvedEffect;
            }
            let body_safety = classify_expr_safety(body, lang);
            if params[0].pat.irrefutable() {
                body_safety
            } else {
                body_safety.max(ExprSafety::PartialPure)
            }
        }
        ExprKind::Global { module, name, .. } => {
            if let Some(hazard) = global_hazard(module, name, lang) {
                return hazard;
            }
            if is_total_unary_global(module, name, lang) {
                ExprSafety::Total
            } else {
                ExprSafety::PartialPure
            }
        }
        _ => classify_expr_safety(f, lang).max(ExprSafety::PartialPure),
    }
}

/// Classifies a 2-argument pipeline callback (`fold_left`, `Seq.fold`, `zip_with`).
pub(super) fn classify_lambda2_safety(f: &Expr, lang: &Known<'_>) -> ExprSafety {
    if let Some((_, _, body)) = two_param_irrefutable(f) {
        return classify_expr_safety(body, lang);
    }
    if let ExprKind::Lambda { params, body } = &f.kind {
        if params.iter().any(|p| p.stage != Stage::Pure) {
            return ExprSafety::UnresolvedEffect;
        }
        return classify_expr_safety(body, lang).max(ExprSafety::PartialPure);
    }
    if let ExprKind::Global { module, name, .. } = &f.kind {
        if let Some(hazard) = global_hazard(module, name, lang) {
            return hazard;
        }
        if is_total_binary_global(f, lang) {
            return ExprSafety::Total;
        }
        return ExprSafety::PartialPure;
    }
    classify_expr_safety(f, lang).max(ExprSafety::PartialPure)
}

/// Classifies intervening block statements between a producer `let` and its
/// consumer to explain why absorption across them was refused.
pub(super) fn classify_intervening_hazard(stmts: &[Stmt], lang: &Known<'_>) -> FusionSkipReason {
    let mut worst = ExprSafety::Total;
    for stmt in stmts {
        let s = match stmt {
            Stmt::Assign(_, value) | Stmt::Var { value, .. } => {
                classify_expr_safety(value, lang).max(ExprSafety::VisibleMutation)
            }
            Stmt::Let { pat, value, .. } => {
                let v = classify_expr_safety(value, lang);
                if pat.irrefutable() {
                    v
                } else {
                    v.max(ExprSafety::PartialPure)
                }
            }
            Stmt::Expr(value) => classify_expr_safety(value, lang),
            Stmt::Fun { .. } => ExprSafety::PartialPure,
        };
        worst = worst.max(s);
    }
    worst
        .to_skip_reason()
        .unwrap_or(FusionSkipReason::ChangedFailureOrder)
}

/// Checks whether fusing `step_args` into a `Generate` body would duplicate
/// code beyond [`MAX_DUPLICATED_STEP_NODES`].
pub(super) fn exceeds_duplication_budget(gen_expr: &Expr, step_args: &[&Expr]) -> bool {
    let ExprKind::Generate { body, .. } = &gen_expr.kind else {
        return false;
    };
    let yield_count = yields(body);
    if yield_count <= 1 {
        return false;
    }
    let step_nodes: usize = step_args.iter().map(|e| size(e)).sum();
    yield_count.saturating_mul(step_nodes) > MAX_DUPLICATED_STEP_NODES
}

/// Whether `module.name` is a canonical mutable-view mutation (`OwnedArray` /
/// `Slice` / `Local.Array`).
pub(super) fn is_mutating_view_global(module: &str, name: &str, lang: &Known<'_>) -> bool {
    if matches!(module, "OwnedArray" | "OwnedArray.Core")
        && lang.builtin(module)
        && matches!(
            name,
            "set"
                | "raw_set"
                | "swap"
                | "raw_swap"
                | "slice_set"
                | "raw_slice_set"
                | "slice_swap"
                | "raw_slice_swap_owned"
                | "slice_update"
                | "parallel_chunks"
                | "try_parallel_chunks"
        )
    {
        return true;
    }
    if lang.is(Lang::LocalArraySet, module, name) {
        return true;
    }
    module == "Local.Array" && lang.builtin(module) && matches!(name, "set" | "swap" | "fill")
}

fn is_mutating_state_global(module: &str, name: &str, lang: &Known<'_>) -> bool {
    if module == "Ref" && lang.builtin(module) && matches!(name, "set" | "modify" | "get") {
        return true;
    }
    if module == "Atomic"
        && lang.builtin(module)
        && matches!(
            name,
            "store"
                | "store_field"
                | "fetch_add"
                | "fetch_add_field"
                | "fetch_sub"
                | "fetch_sub_field"
                | "swap"
                | "compare_exchange"
        )
    {
        return true;
    }
    false
}

fn is_cleanup_protocol_global(module: &str, name: &str, lang: &Known<'_>) -> bool {
    lang.is(Lang::ScopeRun, module, name)
        || lang.is(Lang::ScopeCurrent, module, name)
        || (module == "Scope"
            && lang.builtin(module)
            && matches!(name, "defer" | "add_finalizer" | "acquire_release" | "run"))
        || (module == "Effect"
            && lang.builtin(module)
            && matches!(name, "ensuring" | "acquire_release" | "on_interrupt"))
}

fn global_hazard(module: &str, name: &str, lang: &Known<'_>) -> Option<ExprSafety> {
    if is_mutating_view_global(module, name, lang) {
        return Some(ExprSafety::AliasedMutableView);
    }
    if is_mutating_state_global(module, name, lang) {
        return Some(ExprSafety::VisibleMutation);
    }
    if is_cleanup_protocol_global(module, name, lang) {
        return Some(ExprSafety::IteratorCleanup);
    }
    None
}

fn is_total_unary_global(module: &str, name: &str, lang: &Known<'_>) -> bool {
    lang.is(Lang::BytesLength, module, name)
        || lang.is(Lang::ListLength, module, name)
        || (module == "String" && lang.builtin("String") && name == "length")
}

fn is_total_binop(op: BinOp, rhs: &Expr) -> bool {
    match op {
        BinOp::Arith(Arith::Pow, Num::BigInt) => false,
        BinOp::Arith(Arith::Div | Arith::Rem, Num::BigInt) => {
            matches!(&rhs.kind, ExprKind::Lit(Lit::BigInt(s)) if s != "0")
        }
        _ => true,
    }
}

fn classify_inner(e: &Expr, local_vars: &mut Vec<String>, lang: &Known<'_>) -> ExprSafety {
    match &e.kind {
        ExprKind::Lit(_)
        | ExprKind::Local(_)
        | ExprKind::Con(_)
        | ExprKind::Label(_)
        | ExprKind::ServiceTag(_)
        | ExprKind::Lambda { .. }
        | ExprKind::Generate {
            strict: false,
            sync: false,
            limit: None,
            ..
        } => ExprSafety::Total,
        ExprKind::Global { module, name, .. } => {
            global_hazard(module, name, lang).unwrap_or(ExprSafety::Total)
        }
        ExprKind::Var(name) => {
            if local_vars.iter().any(|v| v == name) {
                ExprSafety::PartialPure
            } else {
                ExprSafety::VisibleMutation
            }
        }
        ExprKind::Generate { sync: true, .. } | ExprKind::Handle(_) | ExprKind::Within(..) => {
            ExprSafety::IteratorCleanup
        }
        ExprKind::Generate { body, limit, .. } => {
            let mut s = classify_inner(body, local_vars, lang).max(ExprSafety::PartialPure);
            if let Some(lim) = limit {
                s = s.max(classify_inner(lim, local_vars, lang));
            }
            s
        }
        ExprKind::Task(_) => ExprSafety::PartialPure,
        ExprKind::Perform { .. } | ExprKind::Await(_) | ExprKind::Lift(..) => {
            ExprSafety::UnresolvedEffect
        }
        ExprKind::Storage(st) => classify_storage_safety(st, local_vars, lang),
        ExprKind::Tuple(items) | ExprKind::List(items) => {
            items.iter().fold(ExprSafety::Total, |acc, item| {
                acc.max(classify_inner(item, local_vars, lang))
            })
        }
        ExprKind::Record(fields) => fields.iter().fold(ExprSafety::Total, |acc, (_, v)| {
            acc.max(classify_inner(v, local_vars, lang))
        }),
        ExprKind::Update(base, fields) => fields
            .iter()
            .fold(classify_inner(base, local_vars, lang), |acc, (_, v)| {
                acc.max(classify_inner(v, local_vars, lang))
            }),
        ExprKind::Field(inner, _) | ExprKind::Not(inner) | ExprKind::Neg(_, inner) => {
            classify_inner(inner, local_vars, lang)
        }
        ExprKind::Binary(op, l, r) => {
            let base = if is_total_binop(*op, r) {
                ExprSafety::Total
            } else {
                ExprSafety::PartialPure
            };
            base.max(classify_inner(l, local_vars, lang))
                .max(classify_inner(r, local_vars, lang))
        }
        ExprKind::If(c, t, f) => classify_inner(c, local_vars, lang)
            .max(classify_inner(t, local_vars, lang))
            .max(classify_inner(f, local_vars, lang)),
        ExprKind::Match(scrut, arms) => classify_match_safety(scrut, arms, local_vars, lang),
        ExprKind::Block(stmts, tail) => classify_block_safety(stmts, tail, local_vars, lang),
        ExprKind::App { .. } => classify_app_safety(e, local_vars, lang),
        _ => {
            let mut s = ExprSafety::PartialPure;
            e.each_child(&mut |c| {
                s = s.max(classify_inner(c, local_vars, lang));
            });
            s
        }
    }
}

fn classify_storage_safety(
    st: &StorageExpr,
    local_vars: &mut Vec<String>,
    lang: &Known<'_>,
) -> ExprSafety {
    let mut s = match &st.op {
        StorageOp::ArrayStore { .. }
        | StorageOp::ArrayLoad { .. }
        | StorageOp::ArrayMake { .. }
        | StorageOp::Borrow { .. }
        | StorageOp::Region { .. }
        | StorageOp::RegionParam { .. } => ExprSafety::AliasedMutableView,
        StorageOp::AtOnce => ExprSafety::Total,
        _ => ExprSafety::VisibleMutation,
    };
    for op in &st.operands {
        s = s.max(classify_inner(op, local_vars, lang));
    }
    s
}

fn classify_match_safety(
    scrut: &Expr,
    arms: &[Arm],
    local_vars: &mut Vec<String>,
    lang: &Known<'_>,
) -> ExprSafety {
    let mut s = classify_inner(scrut, local_vars, lang);
    let has_guards = arms.iter().any(|a| a.guard.is_some());
    let has_fallback = arms
        .iter()
        .any(|a| a.guard.is_none() && a.pat.irrefutable());
    if arms.is_empty() || (has_guards && !has_fallback) {
        s = s.max(ExprSafety::PartialPure);
    }
    for arm in arms {
        if let Some(g) = &arm.guard {
            s = s.max(classify_inner(g, local_vars, lang));
        }
        s = s.max(classify_inner(&arm.body, local_vars, lang));
    }
    s
}

fn classify_block_safety(
    stmts: &[Stmt],
    tail: &Expr,
    local_vars: &mut Vec<String>,
    lang: &Known<'_>,
) -> ExprSafety {
    let mark = local_vars.len();
    let mut s = ExprSafety::Total;
    for stmt in stmts {
        match stmt {
            Stmt::Let { pat, value, .. } => {
                s = s.max(classify_inner(value, local_vars, lang));
                if !pat.irrefutable() {
                    s = s.max(ExprSafety::PartialPure);
                }
            }
            Stmt::Var { name, value, .. } => {
                s = s
                    .max(classify_inner(value, local_vars, lang))
                    .max(ExprSafety::PartialPure);
                local_vars.push(name.clone());
            }
            Stmt::Assign(name, value) => {
                let hazard = if local_vars.iter().any(|v| v == name) {
                    ExprSafety::PartialPure
                } else {
                    ExprSafety::VisibleMutation
                };
                s = s.max(classify_inner(value, local_vars, lang)).max(hazard);
            }
            Stmt::Expr(value) | Stmt::Fun { value, .. } => {
                s = s
                    .max(classify_inner(value, local_vars, lang))
                    .max(ExprSafety::PartialPure);
            }
        }
    }
    s = s.max(classify_inner(tail, local_vars, lang));
    local_vars.truncate(mark);
    s
}

fn classify_app_safety(e: &Expr, local_vars: &mut Vec<String>, lang: &Known<'_>) -> ExprSafety {
    let mut has_non_pure_stage = false;
    let mut args = Vec::new();
    let mut cur = e;
    while let ExprKind::App {
        func, arg, stage, ..
    } = &cur.kind
    {
        if *stage != Stage::Pure {
            has_non_pure_stage = true;
        }
        args.push(&**arg);
        cur = func;
    }
    args.reverse();
    let head = match &cur.kind {
        ExprKind::Dicts(inner, _) => &**inner,
        _ => cur,
    };

    let mut arg_safety = ExprSafety::Total;
    for arg in &args {
        arg_safety = arg_safety.max(classify_inner(arg, local_vars, lang));
    }

    if let ExprKind::Global { module, name, .. } = &head.kind {
        if let Some(hazard) = global_hazard(module, name, lang) {
            return arg_safety.max(hazard);
        }
        if has_non_pure_stage {
            return arg_safety.max(ExprSafety::UnresolvedEffect);
        }
        if args.len() == 1 && is_total_unary_global(module, name, lang) {
            return arg_safety;
        }
        if args.len() == 2 && is_total_binary_global(head, lang) {
            return arg_safety;
        }
        return arg_safety.max(ExprSafety::PartialPure);
    }

    if has_non_pure_stage {
        return arg_safety
            .max(classify_inner(head, local_vars, lang))
            .max(ExprSafety::UnresolvedEffect);
    }

    if applied(e).is_some() {
        return arg_safety;
    }

    arg_safety
        .max(classify_inner(head, local_vars, lang))
        .max(ExprSafety::PartialPure)
}
