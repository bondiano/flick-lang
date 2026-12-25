//! Single-use `let` chain absorption inside blocks so `let ys = List.map …;
//! List.filter … ys` fuses without ever absorbing multi-use bindings or
//! reordering effects.

use std::collections::HashMap;
use std::mem;

use super::Step;
use super::recognize::{
    generated_total_ok, is_fusable_gen, is_fusable_take_gen, lambda2_total_with, match_range,
    match_step,
};
use super::zip::{match_zip, match_zip_with};
use crate::Known;
use crate::ir::{BinOp, Expr, ExprKind, Lit, Pat, Stmt};
use crate::opt::walk::{droppable, each_strict_use, each_use, total};

struct ChainInfo {
    initial_total: bool,
    step_totals: Vec<bool>,
}

fn inspect_chain(e: &Expr, lang: &Known<'_>) -> Option<ChainInfo> {
    let mut rev_steps = Vec::new();
    let mut cur = e;
    while let Some(m) = match_step(cur, lang) {
        if !rev_steps.is_empty() && m.kind.is_consumer() {
            break;
        }
        let st = Step {
            kind: m.kind,
            args: m.args.into_iter().cloned().collect(),
            sum_dict: m.sum_dict,
            arg_first: m.arg_first,
            span: cur.span,
            out_ty: cur.ty.clone(),
            elem_out_ty: None,
        };
        if !st.arg_first_safe() {
            break;
        }
        rev_steps.push(st.is_total(lang));
        cur = m.inner;
    }
    if rev_steps.is_empty() {
        return None;
    }
    rev_steps.reverse();
    let initial_total = if match_range(cur, lang).is_some() || match_zip(cur, lang).is_some() {
        true
    } else if let Some(zw) = match_zip_with(cur, lang) {
        lambda2_total_with(&zw.func, lang)
    } else if is_fusable_gen(cur) {
        generated_total_ok(cur)
    } else {
        true
    };
    Some(ChainInfo {
        initial_total,
        step_totals: rev_steps,
    })
}

fn can_bridge(prefix: &ChainInfo, first_consumer: (bool, bool)) -> bool {
    let prefix_total = prefix
        .step_totals
        .iter()
        .fold(prefix.initial_total, |acc, st| acc && *st);
    let (step_total, short_circuit) = first_consumer;
    if short_circuit {
        prefix_total
    } else {
        prefix_total || step_total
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
    if match_step(expr, lang).is_some() {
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

fn can_absorb_let_into(name: &str, value: &Expr, target: &Expr, lang: &Known<'_>) -> bool {
    let prefix = if match_range(value, lang).is_some() || match_zip(value, lang).is_some() {
        ChainInfo {
            initial_total: true,
            step_totals: Vec::new(),
        }
    } else if let Some(zw) = match_zip_with(value, lang) {
        ChainInfo {
            initial_total: lambda2_total_with(&zw.func, lang),
            step_totals: Vec::new(),
        }
    } else if is_fusable_gen(value) {
        ChainInfo {
            initial_total: generated_total_ok(value),
            step_totals: Vec::new(),
        }
    } else if let Some(info) = inspect_chain(value, lang) {
        info
    } else {
        return false;
    };

    let Some(mut cur) = find_chain_target(name, value, target, lang) else {
        return false;
    };
    let first_consumer: Option<(bool, bool)> = loop {
        let Some(m) = match_step(cur, lang) else {
            return false;
        };
        if m.args.iter().any(|a| a.uses(name) > 0) {
            return false;
        }
        if !m.arg_first && !m.args.iter().all(|a| droppable(a)) {
            return false;
        }
        let step = Step {
            kind: m.kind,
            args: m.args.into_iter().cloned().collect(),
            sum_dict: m.sum_dict,
            arg_first: m.arg_first,
            span: cur.span,
            out_ty: cur.ty.clone(),
            elem_out_ty: None,
        };
        if !step.arg_first_safe() {
            return false;
        }
        let sig = (step.is_total(lang), m.kind.is_short_circuit());
        if matches!(&m.inner.kind, ExprKind::Local(l) if l == name) {
            break Some(sig);
        }
        cur = m.inner;
    };
    let Some(sig) = first_consumer else {
        return false;
    };
    if sig.1 && matches!(&value.kind, ExprKind::Generate { .. } if !is_fusable_take_gen(value)) {
        return false;
    }
    can_bridge(&prefix, sig)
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

fn is_fusable_prefix(e: &Expr, lang: &Known<'_>) -> bool {
    match_range(e, lang).is_some()
        || match_zip(e, lang).is_some()
        || match_zip_with(e, lang).is_some()
        || is_fusable_gen(e)
        || match_step(e, lang).is_some()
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

pub(super) fn fuse_block_lets(stmts: &mut Vec<Stmt>, result: &mut Expr, lang: &Known<'_>) -> bool {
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
        if non_drop_prefix[c_idx] != non_drop_prefix[i + 1] {
            continue;
        }
        let Stmt::Let {
            pat: Pat::Bind(name),
            value,
            ..
        } = &stmts[i]
        else {
            continue;
        };
        let name = name.clone();
        let (strict_ok, bridge_ok) = if c_idx == n {
            (
                count_strict_uses(result, &name) == 1,
                can_absorb_let_into(&name, value, result, lang),
            )
        } else if let Some(target_expr) = stmt_target_ref(&stmts[c_idx]) {
            (
                count_strict_uses(target_expr, &name) == 1,
                can_absorb_let_into(&name, value, target_expr, lang),
            )
        } else {
            (false, false)
        };
        if !strict_ok || !bridge_ok {
            continue;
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
