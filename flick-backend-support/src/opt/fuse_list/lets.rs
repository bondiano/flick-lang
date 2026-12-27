//! Single-use `let` chain absorption inside blocks so `let ys = List.map …;
//! List.filter … ys` (as well as `Bytes`, `OwnedArray`/`Slice`, and `Seq`
//! chains) fuses without ever absorbing multi-use bindings or reordering
//! observable mutation, aliasing, or effects (`#1053`, `#2561`).

use std::collections::HashMap;
use std::mem;

use super::plan::{classify_list_producer, classify_producer, classify_seq_producer};
use super::producers::{PipelineEval, is_fusable_ext_prefix};
use super::recognize::{is_fusable_gen, is_fusable_take_gen, match_any_step, match_range};
use super::report::{FusionReport, FusionSkipReason, PipelineProducerKind};
use super::safety::{ExprSafety, classify_intervening_hazard};
use super::zip::{match_zip, match_zip_with};
use super::{Step, collect_chain_steps};
use crate::Known;
use crate::ir::{BinOp, Expr, ExprKind, Lit, Pat, Stmt};
use crate::opt::walk::{droppable, each_strict_use, each_use, total};

struct ChainInfo {
    initial_safety: ExprSafety,
    step_safeties: Vec<ExprSafety>,
    eval: PipelineEval,
    producer: PipelineProducerKind,
}

fn classify_prefix_chain(e: &Expr, lang: &Known<'_>) -> Option<ChainInfo> {
    let (steps, cur, eval, _) = collect_chain_steps(e, lang);
    if !steps.is_empty() {
        let first_is_seq = steps[0].is_seq;
        let (prod, initial_safety, _) = classify_producer(cur, first_is_seq, lang);
        let step_safeties = steps.iter().map(|s| s.safety(lang)).collect();
        return Some(ChainInfo {
            initial_safety,
            step_safeties,
            eval,
            producer: prod.producer_kind(eval),
        });
    }
    let (list_prod, list_safety, list_known) = classify_list_producer(e, lang);
    if list_known {
        return Some(ChainInfo {
            initial_safety: list_safety,
            step_safeties: Vec::new(),
            eval: PipelineEval::Strict,
            producer: list_prod.producer_kind(PipelineEval::Strict),
        });
    }
    let (seq_prod, seq_safety, seq_known) = classify_seq_producer(e, lang);
    if seq_known {
        return Some(ChainInfo {
            initial_safety: seq_safety,
            step_safeties: Vec::new(),
            eval: PipelineEval::Lazy,
            producer: seq_prod.producer_kind(PipelineEval::Lazy),
        });
    }
    None
}

fn can_bridge(
    prefix: &ChainInfo,
    step_safety: ExprSafety,
    short_circuit: bool,
    consumer_is_seq: bool,
) -> Result<(), FusionSkipReason> {
    let prefix_safety = prefix
        .step_safeties
        .iter()
        .copied()
        .fold(prefix.initial_safety, ExprSafety::max);
    if !prefix_safety.is_pure() {
        return Err(prefix_safety
            .to_skip_reason()
            .unwrap_or(FusionSkipReason::UnresolvedEffect));
    }
    if !step_safety.is_pure() {
        return Err(step_safety
            .to_skip_reason()
            .unwrap_or(FusionSkipReason::UnresolvedEffect));
    }
    if prefix.eval == PipelineEval::Lazy && consumer_is_seq {
        return Ok(());
    }
    let prefix_total = prefix_safety.is_total();
    let step_total = step_safety.is_total();
    if short_circuit {
        if prefix_total {
            Ok(())
        } else {
            Err(FusionSkipReason::NonTotalCallback)
        }
    } else if prefix_total || step_total {
        Ok(())
    } else {
        Err(FusionSkipReason::ChangedFailureOrder)
    }
}

fn expr_assigns(e: &Expr, var: &str) -> bool {
    let mut found = false;
    if let ExprKind::Block(stmts, _) = &e.kind {
        for s in stmts {
            if let Stmt::Assign(name, _) = s
                && name == var
            {
                return true;
            }
        }
    }
    e.each_child(&mut |c| found |= expr_assigns(c, var));
    found
}

/// Whether `prefix` can safely be evaluated before `value` without reordering
/// observable effects or reading a `let mut` variable assigned inside `value`.
fn safe_before_value(prefix: &Expr, value: &Expr) -> bool {
    if droppable(prefix) {
        return true;
    }
    match &prefix.kind {
        ExprKind::Var(v) => !expr_assigns(value, v),
        ExprKind::Tuple(xs) | ExprKind::List(xs) => xs.iter().all(|x| safe_before_value(x, value)),
        ExprKind::Record(fs) => fs.iter().all(|(_, x)| safe_before_value(x, value)),
        ExprKind::Field(inner, _) | ExprKind::Not(inner) | ExprKind::Neg(_, inner) => {
            safe_before_value(inner, value)
        }
        ExprKind::Binary(op, l, r) => {
            total(*op) && safe_before_value(l, value) && safe_before_value(r, value)
        }
        _ => false,
    }
}

fn find_chain_target<'a>(
    name: &str,
    value: &Expr,
    expr: &'a Expr,
    lang: &Known<'_>,
) -> Option<&'a Expr> {
    if match_any_step(expr, lang).is_some() {
        return Some(expr);
    }
    match &expr.kind {
        ExprKind::Binary(op, lhs, rhs) => {
            if lhs.uses(name) > 0 && rhs.uses(name) == 0 {
                find_chain_target(name, value, lhs, lang)
            } else if !matches!(op, BinOp::And | BinOp::Or)
                && lhs.uses(name) == 0
                && rhs.uses(name) > 0
                && safe_before_value(lhs, value)
            {
                find_chain_target(name, value, rhs, lang)
            } else {
                None
            }
        }
        ExprKind::Not(inner) | ExprKind::Neg(_, inner) | ExprKind::Field(inner, _) => {
            find_chain_target(name, value, inner, lang)
        }
        ExprKind::App {
            func,
            arg,
            arg_first: false,
            ..
        } if func.uses(name) == 0 && arg.uses(name) > 0 && safe_before_value(func, value) => {
            find_chain_target(name, value, arg, lang)
        }
        _ => None,
    }
}

fn try_absorb_let_into(
    name: &str,
    value: &Expr,
    target: &Expr,
    lang: &Known<'_>,
) -> Result<(), Option<(PipelineProducerKind, FusionSkipReason)>> {
    let Some(prefix) = classify_prefix_chain(value, lang) else {
        return Err(None);
    };
    let Some(mut cur) = find_chain_target(name, value, target, lang) else {
        return Err(None);
    };
    let first_consumer: Option<(ExprSafety, bool, bool)> = loop {
        let Some(m) = match_any_step(cur, lang) else {
            return Err(None);
        };
        if m.args.iter().any(|a| a.uses(name) > 0) {
            return Err(None);
        }
        if !m.arg_first && !m.args.iter().all(|a| droppable(a)) {
            return Err(Some((
                prefix.producer,
                FusionSkipReason::ArgumentEvaluationOrder,
            )));
        }
        let step = Step {
            kind: m.kind,
            args: m.args.into_iter().cloned().collect(),
            sum_dict: m.sum_dict,
            arg_first: m.arg_first,
            is_seq: m.is_seq,
            span: cur.span,
            out_ty: cur.ty.clone(),
            elem_out_ty: None,
        };
        if !step.arg_first_safe() {
            return Err(Some((
                prefix.producer,
                FusionSkipReason::ArgumentEvaluationOrder,
            )));
        }
        let sig = (step.safety(lang), m.kind.is_short_circuit(), m.is_seq);
        if matches!(&m.inner.kind, ExprKind::Local(l) if l == name) {
            break Some(sig);
        }
        cur = m.inner;
    };
    let Some((step_safety, short_circuit, consumer_is_seq)) = first_consumer else {
        return Err(None);
    };
    if short_circuit
        && matches!(&value.kind, ExprKind::Generate { .. } if !is_fusable_take_gen(value))
    {
        return Err(Some((
            prefix.producer,
            FusionSkipReason::ChangedFailureOrder,
        )));
    }
    can_bridge(&prefix, step_safety, short_circuit, consumer_is_seq)
        .map_err(|reason| Some((prefix.producer, reason)))
}

fn substitute_local(e: &mut Expr, name: &str, replacement: &mut Option<Expr>) {
    if let ExprKind::Local(l) = &e.kind
        && l == name
        && let Some(rep) = replacement.take()
    {
        *e = rep;
        return;
    }
    e.each_child_mut(&mut |c| substitute_local(c, name, replacement));
}

pub(super) fn stmt_target_ref(stmt: &Stmt) -> Option<&Expr> {
    match stmt {
        Stmt::Let { value, .. }
        | Stmt::Var { value, .. }
        | Stmt::Assign(_, value)
        | Stmt::Expr(value) => Some(value),
        Stmt::Fun { .. } => None,
    }
}

pub(super) fn stmt_target_mut(stmt: &mut Stmt) -> Option<&mut Expr> {
    match stmt {
        Stmt::Let { value, .. }
        | Stmt::Var { value, .. }
        | Stmt::Assign(_, value)
        | Stmt::Expr(value) => Some(value),
        Stmt::Fun { .. } => None,
    }
}

fn stmt_value_ref(stmt: &Stmt) -> &Expr {
    match stmt {
        Stmt::Let { value, .. }
        | Stmt::Var { value, .. }
        | Stmt::Assign(_, value)
        | Stmt::Expr(value)
        | Stmt::Fun { value, .. } => value,
    }
}

pub(super) fn is_fusable_prefix(e: &Expr, lang: &Known<'_>) -> bool {
    match_range(e, lang).is_some()
        || match_zip(e, lang).is_some()
        || match_zip_with(e, lang).is_some()
        || is_fusable_gen(e)
        || match_any_step(e, lang).is_some()
        || is_fusable_ext_prefix(e, lang)
}

fn count_strict_uses(e: &Expr, name: &str) -> usize {
    let mut n = 0;
    each_strict_use(e, &mut |used| {
        if used == name {
            n += 1;
        }
    });
    n
}

pub(super) type BlockUses = (Vec<Option<(usize, usize)>>, Vec<usize>);

pub(super) fn collect_block_uses(stmts: &[Stmt], result: &Expr, lang: &Known<'_>) -> BlockUses {
    let n = stmts.len();
    let mut def_uses: Vec<Option<(usize, usize)>> = vec![None; n];
    let mut non_drop_prefix: Vec<usize> = Vec::with_capacity(n + 1);
    non_drop_prefix.push(0);
    let mut active_def: HashMap<&str, usize> = HashMap::new();
    let mut bound: Vec<&str> = Vec::new();

    for (idx, stmt) in stmts.iter().enumerate() {
        let prev = non_drop_prefix[idx];
        let is_drop_let = matches!(
            stmt,
            Stmt::Let { pat, value, .. } if pat.irrefutable() && droppable(value)
        );
        non_drop_prefix.push(prev + usize::from(!is_drop_let));

        if let Stmt::Fun { name, .. } = stmt {
            active_def.remove(name.as_str());
        }
        each_use(stmt_value_ref(stmt), &mut |used| {
            if let Some(&def_idx) = active_def.get(used)
                && let Some((count, consumer)) = &mut def_uses[def_idx]
            {
                *count += 1;
                *consumer = idx;
            }
        });
        match stmt {
            Stmt::Let {
                pat: Pat::Bind(name),
                value,
                ..
            } => {
                if is_fusable_prefix(value, lang) {
                    def_uses[idx] = Some((0, 0));
                    active_def.insert(name.as_str(), idx);
                } else {
                    active_def.remove(name.as_str());
                }
            }
            Stmt::Let { pat, .. } => {
                bound.clear();
                pat.binders(&mut bound);
                for name in &bound {
                    active_def.remove(name);
                }
            }
            Stmt::Var { name, .. } => {
                active_def.remove(name.as_str());
            }
            Stmt::Fun { .. } | Stmt::Assign(..) | Stmt::Expr(_) => {}
        }
    }
    each_use(result, &mut |used| {
        if let Some(&def_idx) = active_def.get(used)
            && let Some((count, consumer)) = &mut def_uses[def_idx]
        {
            *count += 1;
            *consumer = n;
        }
    });
    (def_uses, non_drop_prefix)
}

pub(super) fn fuse_block_lets_with_report(
    stmts: &mut Vec<Stmt>,
    result: &mut Expr,
    lang: &Known<'_>,
    mut report: Option<&mut FusionReport>,
) -> bool {
    if !stmts.iter().any(|s| {
        matches!(
            s,
            Stmt::Let {
                pat: Pat::Bind(_),
                value,
                ..
            } if is_fusable_prefix(value, lang)
        )
    }) {
        return false;
    }

    let n = stmts.len();
    let (def_uses, non_drop_prefix) = collect_block_uses(stmts, result, lang);
    let mut changed = false;
    let mut removed = vec![false; n];
    for i in 0..n {
        let Some((1, c_idx)) = def_uses[i] else {
            continue;
        };
        let Stmt::Let {
            pat: Pat::Bind(name),
            value,
            ..
        } = &stmts[i]
        else {
            continue;
        };
        let name = name.clone();
        let target_opt = if c_idx == n {
            Some(&*result)
        } else {
            stmt_target_ref(&stmts[c_idx])
        };
        let Some(target_expr) = target_opt else {
            continue;
        };
        if non_drop_prefix[c_idx] != non_drop_prefix[i + 1] {
            if let Some(rep) = report.as_deref_mut()
                && find_chain_target(&name, value, target_expr, lang).is_some()
                && let Some(info) = classify_prefix_chain(value, lang)
            {
                let reason = classify_intervening_hazard(&stmts[i + 1..c_idx], lang);
                rep.record_skipped(
                    value.span,
                    info.producer,
                    vec!["let_bridge".to_owned()],
                    reason,
                );
            }
            continue;
        }
        if count_strict_uses(target_expr, &name) != 1 {
            continue;
        }
        match try_absorb_let_into(&name, value, target_expr, lang) {
            Ok(()) => {}
            Err(Some((prod, reason))) => {
                if let Some(rep) = report.as_deref_mut() {
                    rep.record_skipped(value.span, prod, vec!["let_bridge".to_owned()], reason);
                }
                continue;
            }
            Err(None) => continue,
        }
        let span = value.span;
        let Stmt::Let { value: prod, .. } = mem::replace(
            &mut stmts[i],
            Stmt::Expr(Expr::new(ExprKind::Lit(Lit::Unit), span)),
        ) else {
            unreachable!("matched Stmt::Let above");
        };
        let mut rep = Some(prod);
        if c_idx == n {
            substitute_local(result, &name, &mut rep);
        } else if let Some(target_expr) = stmt_target_mut(&mut stmts[c_idx]) {
            substitute_local(target_expr, &name, &mut rep);
        }
        removed[i] = true;
        changed = true;
    }

    if changed {
        let mut idx = 0;
        stmts.retain(|_| {
            let keep = !removed[idx];
            idx += 1;
            keep
        });
    }
    changed
}
