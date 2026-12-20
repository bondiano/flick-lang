//! Type and use analysis for `unbox_option`: the closed primitive option
//! element types, and the block uses that let a boxed list stay unboxed.

use std::collections::HashMap;

use super::call::{pure_call_parts, uncurriable_lambda};
use super::inline_loops::{can_inline_loop_body, is_total_expr};
use super::names;
use crate::codegen::Known;
use crate::ir::{Expr, ExprKind, Pat, Stmt as IrStmt};
use flick_ir::{IrType, Lang};

fn is_non_null_prim_type(ty: &IrType, lang: &Known<'_>) -> bool {
    let IrType::Named { module, name, args } = ty else {
        return false;
    };
    if !args.is_empty() {
        return false;
    }
    [
        Lang::Int,
        Lang::Int8,
        Lang::Int16,
        Lang::Int64,
        Lang::UInt8,
        Lang::UInt16,
        Lang::UInt32,
        Lang::UInt64,
        Lang::Float,
        Lang::Float32,
        Lang::Bool,
        Lang::String,
        Lang::BigInt,
    ]
    .into_iter()
    .any(|role| lang.is(role, module, name))
}

pub(super) fn is_list_of_option_prim(ty: &IrType, lang: &Known<'_>) -> bool {
    let IrType::Named { module, name, args } = ty else {
        return false;
    };
    if !lang.is(Lang::List, module, name) || args.len() != 1 {
        return false;
    }
    let IrType::Named {
        module: opt_m,
        name: opt_n,
        args: opt_args,
    } = &*args[0]
    else {
        return false;
    };
    lang.is(Lang::Option, opt_m, opt_n)
        && opt_args.len() == 1
        && is_non_null_prim_type(&opt_args[0], lang)
}

pub(super) fn ends_in_option(
    e: &Expr,
    lang: &Known<'_>,
    passthrough: Option<&str>,
    cur_module: &str,
    hoisted_somes: &HashMap<String, Expr>,
) -> bool {
    match &e.kind {
        ExprKind::Block(_, tail) => {
            ends_in_option(tail, lang, passthrough, cur_module, hoisted_somes)
        }
        ExprKind::If(_, t, f) => {
            ends_in_option(t, lang, passthrough, cur_module, hoisted_somes)
                && ends_in_option(f, lang, passthrough, cur_module, hoisted_somes)
        }
        ExprKind::Match(scrut, arms) => {
            let ok_scrut =
                matches!(&scrut.kind, ExprKind::Local(l) if passthrough == Some(l.as_str()));
            ok_scrut
                && arms.len() == 2
                && arms.iter().all(|a| {
                    a.guard.is_none()
                        && (matches!(&a.pat, Pat::Wild)
                            || matches!(&a.pat, Pat::Con(c, args) if args.is_empty() && names::native(lang, c) == Some(names::Native::None))
                            || matches!(&a.pat, Pat::Con(c, args) if args.len() == 1 && names::native(lang, c) == Some(names::Native::Some) && matches!(args[0], Pat::Bind(_) | Pat::Wild)))
                        && ends_in_option(&a.body, lang, passthrough, cur_module, hoisted_somes)
                })
        }
        ExprKind::Con(c) => names::native(lang, c) == Some(names::Native::None),
        ExprKind::App { func, .. } => {
            matches!(&func.kind, ExprKind::Con(c) if names::native(lang, c) == Some(names::Native::Some))
        }
        ExprKind::Global { module, name, .. } => {
            module == cur_module && hoisted_somes.contains_key(name)
        }
        ExprKind::Local(l) => passthrough == Some(l.as_str()),
        _ => false,
    }
}

pub(super) fn only_unboxed_list_uses(
    stmts: &[IrStmt],
    result: &Expr,
    name: &str,
    lang: &Known<'_>,
    cur_module: &str,
    hoisted_somes: &HashMap<String, Expr>,
) -> bool {
    for stmt in stmts {
        match stmt {
            IrStmt::Let { pat, value, .. } => {
                if !check_list_expr(value, name, lang, cur_module, hoisted_somes) {
                    return false;
                }
                let mut binders = Vec::new();
                pat.binders(&mut binders);
                if binders.contains(&name) {
                    return false;
                }
            }
            IrStmt::Var { name: v, value, .. } | IrStmt::Assign(v, value) => {
                if v == name || !check_list_expr(value, name, lang, cur_module, hoisted_somes) {
                    return false;
                }
            }
            IrStmt::Expr(value) => {
                if !check_list_expr(value, name, lang, cur_module, hoisted_somes) {
                    return false;
                }
            }
            IrStmt::Fun { name: f, value, .. } => {
                if f == name || !check_list_expr(value, name, lang, cur_module, hoisted_somes) {
                    return false;
                }
            }
        }
    }
    check_list_expr(result, name, lang, cur_module, hoisted_somes)
}

fn is_local(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, ExprKind::Local(l) if l == name)
}

fn is_option_pred(e: &Expr, lang: &Known<'_>) -> bool {
    matches!(
        &e.kind,
        ExprKind::Global { module, name, .. }
            if lang.get(Lang::OptionBind).is_some_and(|(m, _)| m == module)
                && matches!(name.as_str(), "is_some" | "is_none")
    )
}

fn check_list_expr(
    e: &Expr,
    name: &str,
    lang: &Known<'_>,
    cur_module: &str,
    hoisted_somes: &HashMap<String, Expr>,
) -> bool {
    if is_local(e, name) {
        return false;
    }
    if let Some((head, args, _)) = pure_call_parts(e, lang)
        && let ExprKind::Global {
            module,
            name: fn_name,
            ..
        } = &head.kind
    {
        if matches!(module.as_str(), "List.Core" | "List") {
            match (fn_name.as_str(), args.as_slice()) {
                ("length", [xs]) if is_local(xs, name) => return true,
                ("find", [pred, xs]) if is_local(xs, name) => return is_option_pred(pred, lang),
                ("fold_left" | "fold_left_pure", [f, init, xs]) if is_local(xs, name) => {
                    let Some((params, body)) = uncurriable_lambda(f, 2) else {
                        return false;
                    };
                    let Pat::Bind(elem) = &params[1].pat else {
                        return false;
                    };
                    if matches!(&params[0].pat, Pat::Bind(acc) if acc == elem) {
                        return false;
                    }
                    return can_inline_loop_body(body)
                        && check_list_expr(init, name, lang, cur_module, hoisted_somes)
                        && body.uses(name) == 0
                        && only_unboxed_opt_uses(body, elem, lang, false);
                }
                _ => {}
            }
        }
        if fn_name == "all"
            && lang.get(Lang::OptionBind).is_some_and(|(m, _)| m == module)
            && let [xs] = args.as_slice()
        {
            if is_local(xs, name) {
                return true;
            }
            if let Some((mh, margs, _)) = pure_call_parts(xs, lang)
                && let (
                    ExprKind::Global {
                        module: mm,
                        name: mn,
                        ..
                    },
                    [f, inner_xs],
                ) = (&mh.kind, margs.as_slice())
                && matches!(mm.as_str(), "List.Core" | "List")
                && matches!(mn.as_str(), "map" | "map_pure")
                && is_local(inner_xs, name)
            {
                let Some((params, body)) = uncurriable_lambda(f, 1) else {
                    return false;
                };
                let Pat::Bind(elem) = &params[0].pat else {
                    return false;
                };
                return can_inline_loop_body(body)
                    && is_total_expr(body)
                    && body.uses(name) == 0
                    && ends_in_option(body, lang, Some(elem), cur_module, hoisted_somes)
                    && only_unboxed_opt_uses(body, elem, lang, true);
            }
        }
    }
    let mut ok = true;
    e.each_child(&mut |c| ok &= check_list_expr(c, name, lang, cur_module, hoisted_somes));
    ok
}

fn only_unboxed_opt_uses(e: &Expr, opt: &str, lang: &Known<'_>, allow_tail: bool) -> bool {
    if is_local(e, opt) {
        return allow_tail;
    }
    match &e.kind {
        ExprKind::Block(stmts, tail) => {
            for stmt in stmts {
                match stmt {
                    IrStmt::Let { pat, value, .. } => {
                        if !only_unboxed_opt_uses(value, opt, lang, false) {
                            return false;
                        }
                        let mut binders = Vec::new();
                        pat.binders(&mut binders);
                        if binders.contains(&opt) {
                            return false;
                        }
                    }
                    IrStmt::Var {
                        name, value, ..
                    }
                    | IrStmt::Fun {
                        name, value, ..
                    }
                    | IrStmt::Assign(name, value) => {
                        if name == opt || !only_unboxed_opt_uses(value, opt, lang, false) {
                            return false;
                        }
                    }
                    IrStmt::Expr(value) => {
                        if !only_unboxed_opt_uses(value, opt, lang, false) {
                            return false;
                        }
                    }
                }
            }
            only_unboxed_opt_uses(tail, opt, lang, allow_tail)
        }
        ExprKind::If(c, t, f) => {
            only_unboxed_opt_uses(c, opt, lang, false)
                && only_unboxed_opt_uses(t, opt, lang, allow_tail)
                && only_unboxed_opt_uses(f, opt, lang, allow_tail)
        }
        ExprKind::Match(scrut, arms) if is_local(scrut, opt) => arms.iter().all(|arm| {
            let safe_pat = matches!(&arm.pat, Pat::Wild)
                || matches!(&arm.pat, Pat::Con(c, args) if args.is_empty() && names::native(lang, c) == Some(names::Native::None))
                || matches!(&arm.pat, Pat::Con(c, args) if args.len() == 1 && names::native(lang, c) == Some(names::Native::Some));
            let mut binders = Vec::new();
            arm.pat.binders(&mut binders);
            safe_pat
                && !binders.contains(&opt)
                && arm
                    .guard
                    .as_ref()
                    .is_none_or(|g| only_unboxed_opt_uses(g, opt, lang, false))
                && only_unboxed_opt_uses(&arm.body, opt, lang, allow_tail)
        }),
        _ => {
            if let Some((head, args, _)) = pure_call_parts(e, lang)
                && let ExprKind::Global { module, name, .. } = &head.kind
                && lang.get(Lang::OptionBind).is_some_and(|(m, _)| m == module)
            {
                match (name.as_str(), args.as_slice()) {
                    ("is_some" | "is_none", [o]) if is_local(o, opt) => return true,
                    ("with_default", [fb, o]) if is_local(o, opt) => {
                        return only_unboxed_opt_uses(fb, opt, lang, false);
                    }
                    _ => {}
                }
            }
            let mut ok = true;
            e.each_child(&mut |c| ok &= only_unboxed_opt_uses(c, opt, lang, false));
            ok
        }
    }
}
