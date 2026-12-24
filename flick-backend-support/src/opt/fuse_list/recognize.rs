//! Recognition, totality checks, two-argument callback representation, and type
//! helpers for [`super::fuse`].

use std::mem;

use super::{Step, StepKind};
use crate::Known;
use crate::ir::{
    Arith, BinOp, Constructor, Dict, Expr, ExprKind, IrType, Lang, Lit, Num, Param, Pat, Rep,
    Stage, Stmt, TypeRef,
};
use crate::opt::fuse::{fresh_name, total};
use crate::opt::inline::{exits, simple};
use crate::opt::walk::applied;

pub(super) struct Lambda2 {
    pub(super) pat1: Pat,
    pub(super) ty1: Option<TypeRef>,
    pub(super) pat2: Pat,
    pub(super) ty2: Option<TypeRef>,
    pub(super) body: Expr,
}

pub(super) enum Function2 {
    Lambda(Box<Lambda2>),
    Global(Box<Expr>, Option<TypeRef>, Option<TypeRef>),
    Bound(String, Option<TypeRef>, Option<TypeRef>, Option<TypeRef>),
}

impl Function2 {
    pub(super) fn of(f: Expr, in_place: bool, fresh: &mut usize, hoisted: &mut Vec<Stmt>) -> Self {
        if in_place && let Some((p1, p2, body)) = two_param_lambda(&f) {
            return Self::Lambda(Box::new(Lambda2 {
                pat1: p1.pat.clone(),
                ty1: pat_param_ty(p1),
                pat2: p2.pat.clone(),
                ty2: pat_param_ty(p2),
                body: body.clone(),
            }));
        }
        let fn_ty = f.ty.clone();
        let mid_ty = match fn_ty.as_deref() {
            Some(IrType::Fun { result, .. }) => Some(result.clone()),
            _ => None,
        };
        let res_ty = match mid_ty.as_deref() {
            Some(IrType::Fun { result, .. }) => Some(result.clone()),
            _ => None,
        };
        if matches!(f.kind, ExprKind::Global { .. }) {
            return Self::Global(Box::new(f), mid_ty, res_ty);
        }
        let name = fresh_name(fresh);
        let bt = fn_ty.clone().map_or_default(|t| vec![(name.clone(), t)]);
        hoisted.push(Stmt::let_typed(Pat::Bind(name.clone()), bt, f));
        Self::Bound(name, fn_ty, mid_ty, res_ty)
    }

    pub(super) fn apply(&self, acc: Expr, elem: Expr) -> Expr {
        let span = elem.span;
        match self {
            Self::Lambda(inner) => {
                let stmts = vec![
                    bind_or_eval(&inner.pat1, inner.ty1.as_ref(), acc),
                    bind_or_eval(&inner.pat2, inner.ty2.as_ref(), elem),
                ];
                let res_ty = inner.body.ty.clone();
                Expr::with_ty(
                    ExprKind::Block(stmts, Box::new(inner.body.clone())),
                    span,
                    res_ty,
                )
            }
            Self::Global(g, mid_ty, res_ty) => {
                let mut f = (**g).clone();
                f.span = span;
                let app1 = Expr::with_ty(
                    ExprKind::App {
                        func: Box::new(f),
                        arg: Box::new(acc),
                        stage: Stage::Pure,
                        arg_first: false,
                    },
                    span,
                    mid_ty.clone(),
                );
                Expr::with_ty(
                    ExprKind::App {
                        func: Box::new(app1),
                        arg: Box::new(elem),
                        stage: Stage::Pure,
                        arg_first: false,
                    },
                    span,
                    res_ty.clone(),
                )
            }
            Self::Bound(name, fn_ty, mid_ty, res_ty) => {
                let f = Expr::with_ty(ExprKind::Local(name.clone()), span, fn_ty.clone());
                let app1 = Expr::with_ty(
                    ExprKind::App {
                        func: Box::new(f),
                        arg: Box::new(acc),
                        stage: Stage::Pure,
                        arg_first: false,
                    },
                    span,
                    mid_ty.clone(),
                );
                Expr::with_ty(
                    ExprKind::App {
                        func: Box::new(app1),
                        arg: Box::new(elem),
                        stage: Stage::Pure,
                        arg_first: false,
                    },
                    span,
                    res_ty.clone(),
                )
            }
        }
    }
}

fn bind_or_eval(pat: &Pat, p_ty: Option<&TypeRef>, val: Expr) -> Stmt {
    if let Pat::Bind(n) = pat {
        let bt = p_ty
            .cloned()
            .or_else(|| val.ty.clone())
            .map_or_default(|t| vec![(n.clone(), t)]);
        Stmt::let_typed(Pat::Bind(n.clone()), bt, val)
    } else {
        Stmt::Expr(val)
    }
}

fn pat_param_ty(p: &Param) -> Option<TypeRef> {
    match &p.pat {
        Pat::Bind(n) => p.binder_type(n).cloned().or_else(|| p.ty.clone()),
        _ => p.ty.clone(),
    }
}

pub(super) fn two_param_irrefutable(f: &Expr) -> Option<(&Param, &Param, &Expr)> {
    let ExprKind::Lambda { params, body } = &f.kind else {
        return None;
    };
    match &params[..] {
        [p1, p2]
            if p1.stage == Stage::Pure
                && p2.stage == Stage::Pure
                && p1.pat.irrefutable()
                && p2.pat.irrefutable()
                && !exits(body) =>
        {
            Some((p1, p2, body))
        }
        [p1] if p1.stage == Stage::Pure && p1.pat.irrefutable() => {
            let ExprKind::Lambda {
                params: inner_params,
                body: inner_body,
            } = &body.kind
            else {
                return None;
            };
            let [p2] = &inner_params[..] else {
                return None;
            };
            (p2.stage == Stage::Pure && p2.pat.irrefutable() && !exits(inner_body))
                .then_some((p1, p2, inner_body))
        }
        _ => None,
    }
}

pub(super) fn two_param_lambda(f: &Expr) -> Option<(&Param, &Param, &Expr)> {
    let (p1, p2, body) = two_param_irrefutable(f)?;
    (simple(&p1.pat) && simple(&p2.pat)).then_some((p1, p2, body))
}

pub(super) fn expr_total(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(_)
        | ExprKind::Local(_)
        | ExprKind::Global { .. }
        | ExprKind::Con(_)
        | ExprKind::Label(_)
        | ExprKind::ServiceTag(_)
        | ExprKind::Lambda { .. }
        | ExprKind::Task(_)
        | ExprKind::Generate {
            strict: false,
            limit: None,
            ..
        } => true,
        ExprKind::Tuple(items) | ExprKind::List(items) => items.iter().all(expr_total),
        ExprKind::Record(fields) => fields.iter().all(|(_, v)| expr_total(v)),
        ExprKind::Field(inner, _) | ExprKind::Not(inner) | ExprKind::Neg(_, inner) => {
            expr_total(inner)
        }
        ExprKind::Binary(op, l, r) => is_total_binop(*op, r) && expr_total(l) && expr_total(r),
        ExprKind::If(c, t, f) => expr_total(c) && expr_total(t) && expr_total(f),
        ExprKind::Match(s, arms) => {
            expr_total(s)
                && arms
                    .iter()
                    .all(|a| a.guard.as_ref().is_none_or(expr_total) && expr_total(&a.body))
        }
        ExprKind::Block(stmts, tail) => {
            stmts.iter().all(|s| {
                matches!(
                    s,
                    Stmt::Let { pat, value, .. } if pat.irrefutable() && expr_total(value)
                )
            }) && expr_total(tail)
        }
        ExprKind::App { .. } => {
            applied(e).is_some_and(|(_, args)| args.into_iter().all(expr_total))
        }
        _ => false,
    }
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

pub(super) fn lambda1_total(f: &Expr) -> bool {
    matches!(
        &f.kind,
        ExprKind::Lambda { params, body }
            if params.len() == 1
                && params[0].stage == Stage::Pure
                && params[0].pat.irrefutable()
                && expr_total(body)
    )
}

pub(super) fn lambda2_total(f: &Expr) -> bool {
    two_param_irrefutable(f).is_some_and(|(_, _, body)| expr_total(body))
}

pub(super) fn lambda2_total_with(f: &Expr, lang: &Known<'_>) -> bool {
    lambda2_total(f) || super::zip::is_total_binary_global(f, lang)
}

pub(super) fn generated_total_ok(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Generate { body, .. } if total(body))
}

pub(super) struct MatchedStep<'a> {
    pub(super) kind: StepKind,
    pub(super) args: Vec<&'a Expr>,
    pub(super) sum_dict: Option<Dict>,
    pub(super) arg_first: bool,
    pub(super) inner: &'a Expr,
}

pub(super) fn match_step<'a>(e: &'a Expr, lang: &Known<'_>) -> Option<MatchedStep<'a>> {
    let ExprKind::App {
        func,
        arg: list_arg,
        stage: Stage::Pure,
        arg_first,
    } = &e.kind
    else {
        return None;
    };
    let (head, mut args) = func.pure_spine();
    let (global_expr, sum_dict) = match &head.kind {
        ExprKind::Dicts(inner, dicts) if dicts.len() == 1 => (&**inner, Some(dicts[0].clone())),
        _ => (head, None),
    };
    let ExprKind::Global { module, name, .. } = &global_expr.kind else {
        return None;
    };
    if sum_dict.is_some() {
        return (lang.is(Lang::ListSum, module, name) && args.is_empty()).then_some(MatchedStep {
            kind: StepKind::Sum,
            args: Vec::new(),
            sum_dict,
            arg_first: *arg_first,
            inner: list_arg,
        });
    }
    let kind = [
        (Lang::ListMap, StepKind::Map, 1usize),
        (Lang::ListFilter, StepKind::Filter, 1),
        (Lang::ListFilterMap, StepKind::FilterMap, 1),
        (Lang::ListTake, StepKind::Take, 1),
        (Lang::ListFoldLeft, StepKind::FoldLeft, 2),
        (Lang::ListLength, StepKind::Length, 0),
        (Lang::ListAll, StepKind::All, 1),
        (Lang::ListAny, StepKind::Any, 1),
        (Lang::ListCountBy, StepKind::CountBy, 1),
    ]
    .into_iter()
    .find(|(role, _, arity)| lang.is(*role, module, name) && args.len() == *arity)
    .map(|(_, kind, _)| kind)?;
    if kind == StepKind::FilterMap
        && (lang.get(Lang::Option).is_none() || lang.get(Lang::Some).is_none())
    {
        return None;
    }
    Some(MatchedStep {
        kind,
        args: mem::take(&mut args),
        sum_dict: None,
        arg_first: *arg_first,
        inner: list_arg,
    })
}

pub(super) fn match_range(e: &Expr, lang: &Known<'_>) -> Option<(Expr, Expr)> {
    let (head, args) = e.pure_spine();
    if let ExprKind::Global { module, name, .. } = &head.kind
        && lang.is(Lang::ListRange, module, name)
        && args.len() == 2
    {
        Some((args[0].clone(), args[1].clone()))
    } else {
        None
    }
}

pub(super) fn is_fusable_gen(e: &Expr) -> bool {
    matches!(
        &e.kind,
        ExprKind::Generate {
            strict: true,
            sync: false,
            limit: None,
            ..
        }
    )
}

fn simple_gen_spine(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Each { body, .. } => simple_gen_spine(body),
        ExprKind::If(_, t, f) => simple_gen_spine(t) && simple_gen_spine(f),
        ExprKind::Block(stmts, tail) => {
            stmts.iter().all(|s| matches!(s, Stmt::Let { .. })) && simple_gen_spine(tail)
        }
        ExprKind::Yield(_) | ExprKind::Generate { .. } | ExprKind::Lambda { .. } => true,
        _ => false,
    }
}

pub(super) fn is_fusable_take_gen(gen_expr: &Expr) -> bool {
    matches!(
        &gen_expr.kind,
        ExprKind::Generate {
            strict: true,
            sync: false,
            limit: None,
            body,
        } if simple_gen_spine(body)
    )
}

pub(super) fn is_named_lang(ty: &TypeRef, role: Lang, lang: &Known<'_>) -> bool {
    matches!(&**ty, IrType::Named { module, name, .. } if lang.is(role, module, name))
}

pub(super) fn list_elem_ty(list_ty: Option<&TypeRef>, lang: &Known<'_>) -> Option<TypeRef> {
    let ty = list_ty?;
    if !is_named_lang(ty, Lang::List, lang) {
        return None;
    }
    match &**ty {
        IrType::Named { args, .. } if args.len() == 1 => Some(args[0].clone()),
        _ => None,
    }
}

pub(crate) fn some_ctor(lang: &Known<'_>, out_elem_ty: Option<&TypeRef>) -> Option<Constructor> {
    let (opt_mod, opt_name) = lang.get(Lang::Option)?;
    let (some_mod, some_name) = lang.get(Lang::Some)?;
    if opt_mod != some_mod {
        return None;
    }
    let (fields, type_args) = match out_elem_ty.cloned() {
        Some(t) => (vec![t.clone()], vec![t]),
        None => (Vec::new(), Vec::new()),
    };
    Some(Constructor {
        module: some_mod.to_owned(),
        ty: opt_name.to_owned(),
        name: some_name.to_owned(),
        arity: 1,
        rep: Rep::Tagged,
        dicts: 0,
        fields,
        type_args,
    })
}

pub(super) fn can_lower_sum(step: &Step, lang: &Known<'_>) -> bool {
    let is_int = step
        .out_ty
        .as_ref()
        .is_some_and(|t| is_named_lang(t, Lang::Int, lang));
    is_int
        || (step.sum_dict.is_some()
            && lang.get(Lang::FromInt).is_some()
            && lang.get(Lang::Add).is_some())
}
