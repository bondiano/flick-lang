//! Container-aware stage lifting during IR lowering.
//!
//! When a `Stage::Pure` / `Stage::Sync` / `Stage::Runtime` coercion occurs
//! inside a record, tuple, list, sequence, or non-recursive ADT (or a function
//! / `Eff` wrapping one), this module lowers [`DataLift`] into ordinary IR
//! constructs (`Record`, `Tuple`, `List`, `Generate`/`Each`/`Yield`, `Match`,
//! `Lambda`, `Task`/`Await`, `Lift`) so every backend and the VM execute
//! lifted callbacks at their expected runtime stage.

use flick_ir::{Arm, Constructor, Expr, ExprKind, Lift, Param, Pat, Stage, Stmt, TypeRef};

use super::Lower;
use super::data_lift_types::{
    con_curried_type, cur_result_type, fun_parts, named_type_args, record_field_ty,
    record_ty_from_fields, single_type_arg, tuple_elems, tuple_ty_from_items,
};
use super::types::{apply_lift_type, lang_bare};
use crate::source::Span;
use crate::types::lang::Lang;
use crate::types::{AdtCtorLift, DataLift};

impl Lower<'_> {
    pub(super) fn apply_data_lift(
        &mut self,
        expr: Expr,
        lift: &DataLift,
        span: Span,
        target_ty: Option<TypeRef>,
    ) -> Expr {
        match lift {
            DataLift::Direct(l) => {
                let lifted_ty =
                    target_ty.or_else(|| expr.ty.as_ref().map(|t| apply_lift_type(t, l)));
                Expr::with_ty(ExprKind::Lift(Box::new(expr), l.clone()), span, lifted_ty)
            }
            DataLift::Fun {
                param,
                from,
                to,
                result,
            } => self.lift_fun(
                expr,
                param.as_deref(),
                *from,
                *to,
                result.as_deref(),
                span,
                target_ty,
            ),
            DataLift::Eff(inner) => self.lift_eff(expr, inner, span, target_ty),
            DataLift::Record(fields) => self.lift_record(expr, fields, span, target_ty),
            DataLift::Tuple(elems) => self.lift_tuple(expr, elems, span, target_ty),
            DataLift::List(inner) => self.lift_list(expr, inner, span, target_ty),
            DataLift::Seq(inner) => self.lift_seq(expr, inner, span, target_ty),
            DataLift::Adt { ctors } => self.lift_adt(expr, ctors, span, target_ty),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lift_fun(
        &mut self,
        expr: Expr,
        param: Option<&DataLift>,
        from: Stage,
        to: Stage,
        result: Option<&DataLift>,
        span: Span,
        target_ty: Option<TypeRef>,
    ) -> Expr {
        let (src_param, src_result) = fun_parts(expr.ty.as_deref());
        let (tgt_param, tgt_result) = fun_parts(target_ty.as_deref());
        let (fn_expr, call_stage) = if from == to || (from == Stage::Pure && to == Stage::Runtime) {
            (expr, from)
        } else {
            let stage_lift = Lift::Stage {
                param: None,
                from,
                to,
                result: None,
            };
            let lifted_ty = expr.ty.as_ref().map(|t| apply_lift_type(t, &stage_lift));
            (
                Expr::with_ty(ExprKind::Lift(Box::new(expr), stage_lift), span, lifted_ty),
                to,
            )
        };
        let (stmts, fn_ref) = self.bind_if_non_trivial(fn_expr, "$lift_fn", span);
        let arg_name = self.hidden("$lift_arg");
        let arg_var = Expr::with_ty(ExprKind::Local(arg_name.clone()), span, tgt_param.clone());
        let arg = match param {
            Some(p) => self.apply_data_lift(arg_var, p, span, src_param),
            None => arg_var,
        };
        let app = Expr::with_ty(
            ExprKind::App {
                func: Box::new(fn_ref),
                arg: Box::new(arg),
                stage: call_stage,
                arg_first: false,
            },
            span,
            src_result,
        );
        let body = match result {
            Some(r) => self.apply_data_lift(app, r, span, tgt_result),
            None => app,
        };
        let binder_types = tgt_param
            .clone()
            .map_or_default(|t| vec![(arg_name.clone(), t)]);
        let params = vec![Param {
            pat: Pat::Bind(arg_name),
            stage: to,
            ty: tgt_param,
            binder_types,
        }];
        let lam_ty = target_ty.or_else(|| super::types::lambda_type(&params, &body));
        let lam = Expr::with_ty(
            ExprKind::Lambda {
                params,
                body: Box::new(body),
            },
            span,
            lam_ty.clone(),
        );
        wrap_block(stmts, lam, span, lam_ty)
    }

    fn lift_eff(
        &mut self,
        expr: Expr,
        inner: &DataLift,
        span: Span,
        target_ty: Option<TypeRef>,
    ) -> Expr {
        let src_inner = single_type_arg(expr.ty.as_deref());
        let tgt_inner = single_type_arg(target_ty.as_deref());
        let (stmts, eff_ref) = self.bind_if_non_trivial(expr, "$lift_eff", span);
        let awaited = Expr::with_ty(ExprKind::Await(Box::new(eff_ref)), span, src_inner);
        let lifted = self.apply_data_lift(awaited, inner, span, tgt_inner);
        let task = Expr::with_ty(ExprKind::Task(Box::new(lifted)), span, target_ty.clone());
        wrap_block(stmts, task, span, target_ty)
    }

    fn lift_record(
        &mut self,
        expr: Expr,
        field_lifts: &[(String, Option<DataLift>)],
        span: Span,
        target_ty: Option<TypeRef>,
    ) -> Expr {
        if matches!(expr.kind, ExprKind::Record(_)) {
            let ExprKind::Record(fields) = expr.into_kind() else {
                unreachable!()
            };
            let lifted: Vec<(String, Expr)> = fields
                .into_iter()
                .map(|(label, val)| {
                    let dl = field_lifts
                        .iter()
                        .find(|(l, _)| l == &label)
                        .and_then(|(_, dl)| dl.as_ref());
                    let val = match dl {
                        Some(dl) => {
                            let fty = record_field_ty(target_ty.as_deref(), &label);
                            self.apply_data_lift(val, dl, span, fty)
                        }
                        None => val,
                    };
                    (label, val)
                })
                .collect();
            let out_ty = target_ty.or_else(|| record_ty_from_fields(&lifted));
            return Expr::with_ty(ExprKind::Record(lifted), span, out_ty);
        }
        let src_ty = expr.ty.clone();
        let (stmts, rec_ref) = self.bind_if_non_trivial(expr, "$lift_rec", span);
        let fields: Vec<(String, Expr)> = field_lifts
            .iter()
            .map(|(label, dl)| {
                let src_field_ty = record_field_ty(src_ty.as_deref(), label);
                let proj = Expr::with_ty(
                    ExprKind::Field(Box::new(rec_ref.clone()), label.clone().into()),
                    span,
                    src_field_ty,
                );
                let val = match dl {
                    Some(dl) => {
                        let fty = record_field_ty(target_ty.as_deref(), label);
                        self.apply_data_lift(proj, dl, span, fty)
                    }
                    None => proj,
                };
                (label.clone(), val)
            })
            .collect();
        let out_ty = target_ty.or_else(|| record_ty_from_fields(&fields));
        let rec = Expr::with_ty(ExprKind::Record(fields), span, out_ty.clone());
        wrap_block(stmts, rec, span, out_ty)
    }

    fn lift_tuple(
        &mut self,
        expr: Expr,
        elem_lifts: &[Option<DataLift>],
        span: Span,
        target_ty: Option<TypeRef>,
    ) -> Expr {
        let tgt_elems = tuple_elems(target_ty.as_deref());
        if matches!(&expr.kind, ExprKind::Tuple(items) if items.len() == elem_lifts.len()) {
            let ExprKind::Tuple(items) = expr.into_kind() else {
                unreachable!()
            };
            let lifted: Vec<Expr> = items
                .into_iter()
                .enumerate()
                .map(|(i, item)| match &elem_lifts[i] {
                    Some(dl) => {
                        let ety = tgt_elems.as_ref().and_then(|ts| ts.get(i).cloned());
                        self.apply_data_lift(item, dl, span, ety)
                    }
                    None => item,
                })
                .collect();
            let out_ty = target_ty.or_else(|| tuple_ty_from_items(&lifted));
            return Expr::with_ty(ExprKind::Tuple(lifted), span, out_ty);
        }
        let src_elems = tuple_elems(expr.ty.as_deref());
        let mut pats = Vec::with_capacity(elem_lifts.len());
        let mut binder_types = Vec::new();
        let mut lifted = Vec::with_capacity(elem_lifts.len());
        for (i, dl) in elem_lifts.iter().enumerate() {
            let name = self.hidden("$lift_t");
            let src_ty = src_elems.as_ref().and_then(|ts| ts.get(i).cloned());
            if let Some(t) = &src_ty {
                binder_types.push((name.clone(), t.clone()));
            }
            pats.push(Pat::Bind(name.clone()));
            let local = Expr::with_ty(ExprKind::Local(name), span, src_ty);
            let item = match dl {
                Some(dl) => {
                    let ety = tgt_elems.as_ref().and_then(|ts| ts.get(i).cloned());
                    self.apply_data_lift(local, dl, span, ety)
                }
                None => local,
            };
            lifted.push(item);
        }
        let out_ty = target_ty.or_else(|| tuple_ty_from_items(&lifted));
        let stmt = Stmt::Let {
            pat: Pat::Tuple(pats),
            binder_types,
            value: expr,
        };
        let tup = Expr::with_ty(ExprKind::Tuple(lifted), span, out_ty.clone());
        Expr::with_ty(ExprKind::Block(vec![stmt], Box::new(tup)), span, out_ty)
    }

    fn lift_list(
        &mut self,
        expr: Expr,
        inner: &DataLift,
        span: Span,
        target_ty: Option<TypeRef>,
    ) -> Expr {
        let tgt_elem = single_type_arg(target_ty.as_deref());
        if matches!(expr.kind, ExprKind::List(_)) {
            let ExprKind::List(items) = expr.into_kind() else {
                unreachable!()
            };
            let lifted: Vec<Expr> = items
                .into_iter()
                .map(|item| self.apply_data_lift(item, inner, span, tgt_elem.clone()))
                .collect();
            return Expr::with_ty(ExprKind::List(lifted), span, target_ty);
        }
        self.lift_generate(expr, inner, true, span, target_ty)
    }

    fn lift_seq(
        &mut self,
        expr: Expr,
        inner: &DataLift,
        span: Span,
        target_ty: Option<TypeRef>,
    ) -> Expr {
        self.lift_generate(expr, inner, false, span, target_ty)
    }

    fn lift_generate(
        &mut self,
        expr: Expr,
        inner: &DataLift,
        strict: bool,
        span: Span,
        target_ty: Option<TypeRef>,
    ) -> Expr {
        let src_elem = single_type_arg(expr.ty.as_deref());
        let tgt_elem = single_type_arg(target_ty.as_deref());
        let name = self.hidden("$lift_el");
        let binder_types = src_elem.clone().map_or_default(|t| vec![(name.clone(), t)]);
        let var = Expr::with_ty(ExprKind::Local(name.clone()), span, src_elem);
        let lifted = self.apply_data_lift(var, inner, span, tgt_elem);
        let each = Expr::with_ty(
            ExprKind::Each {
                stop: None,
                pat: Pat::Bind(name),
                binder_types,
                source: Box::new(expr),
                body: Box::new(Expr::new(ExprKind::Yield(Box::new(lifted)), span)),
            },
            span,
            lang_bare(Lang::Unit),
        );
        Expr::with_ty(
            ExprKind::Generate {
                body: Box::new(each),
                strict,
                sync: false,
                limit: None,
            },
            span,
            target_ty,
        )
    }

    fn lift_adt(
        &mut self,
        expr: Expr,
        ctors: &[AdtCtorLift],
        span: Span,
        target_ty: Option<TypeRef>,
    ) -> Expr {
        let out_type_args = named_type_args(target_ty.as_deref());
        if let Some(in_place) =
            self.try_lift_adt_con(&expr, ctors, &out_type_args, span, target_ty.as_ref())
        {
            return in_place;
        }
        let pat_type_args = named_type_args(expr.ty.as_deref());
        let mut arms = Vec::with_capacity(ctors.len());
        for c in ctors {
            let mut pat_ctor = c.ctor.clone();
            let mut out_ctor = c.ctor.clone();
            pat_ctor.type_args.clone_from(&pat_type_args);
            out_ctor.type_args.clone_from(&out_type_args);
            #[cfg(not(target_arch = "wasm32"))]
            {
                pat_ctor.fields.clone_from(&c.pat_ir_fields);
                out_ctor.fields.clone_from(&c.out_ir_fields);
            }
            let mut sub_pats = Vec::with_capacity(c.fields.len());
            let mut binder_types = Vec::new();
            let mut args = Vec::with_capacity(c.fields.len());
            for (i, dl) in c.fields.iter().enumerate() {
                let name = self.hidden("$lift_f");
                let pat_fty = pat_ctor.fields.get(i).cloned();
                if let Some(t) = &pat_fty {
                    binder_types.push((name.clone(), t.clone()));
                }
                sub_pats.push(Pat::Bind(name.clone()));
                let local = Expr::with_ty(ExprKind::Local(name), span, pat_fty);
                let out_fty = out_ctor.fields.get(i).cloned();
                let arg = match dl {
                    Some(dl) => self.apply_data_lift(local, dl, span, out_fty),
                    None => local,
                };
                args.push(arg);
            }
            let body = build_con_app(out_ctor, args, span, target_ty.clone());
            arms.push(Arm {
                pat: Pat::Con(pat_ctor, sub_pats),
                binder_types,
                guard: None,
                body,
            });
        }
        Expr::with_ty(ExprKind::Match(Box::new(expr), arms), span, target_ty)
    }

    /// In-place lifting for a direct constructor application like `Some quiet`
    /// or `Box { value = quiet }`.
    fn try_lift_adt_con(
        &mut self,
        expr: &Expr,
        ctors: &[AdtCtorLift],
        out_type_args: &[TypeRef],
        span: Span,
        target_ty: Option<&TypeRef>,
    ) -> Option<Expr> {
        let mut args = Vec::new();
        let mut cur = expr;
        while let ExprKind::App {
            func,
            arg,
            stage: Stage::Pure,
            ..
        } = &cur.kind
        {
            args.push(arg.as_ref());
            cur = func;
        }
        let ExprKind::Con(con) = &cur.kind else {
            return None;
        };
        if args.len() != con.arity || con.dicts != 0 {
            return None;
        }
        let entry = ctors.iter().find(|c| c.ctor.name == con.name)?;
        args.reverse();
        let mut out_ctor = entry.ctor.clone();
        out_ctor.type_args = out_type_args.to_vec();
        #[cfg(not(target_arch = "wasm32"))]
        {
            out_ctor.fields.clone_from(&entry.out_ir_fields);
        }
        let lifted_args: Vec<Expr> = args
            .into_iter()
            .enumerate()
            .map(|(i, arg)| match &entry.fields[i] {
                Some(dl) => {
                    let out_fty = out_ctor.fields.get(i).cloned();
                    self.apply_data_lift(arg.clone(), dl, span, out_fty)
                }
                None => arg.clone(),
            })
            .collect();
        Some(build_con_app(
            out_ctor,
            lifted_args,
            span,
            target_ty.cloned(),
        ))
    }

    fn bind_if_non_trivial(&mut self, expr: Expr, prefix: &str, span: Span) -> (Vec<Stmt>, Expr) {
        if matches!(
            expr.kind,
            ExprKind::Local(_) | ExprKind::Global { .. } | ExprKind::Method { .. }
        ) {
            return (Vec::new(), expr);
        }
        let ty = expr.ty.clone();
        let name = self.hidden(prefix);
        let binder_types = ty.clone().map_or_default(|t| vec![(name.clone(), t)]);
        let stmt = Stmt::Let {
            pat: Pat::Bind(name.clone()),
            binder_types,
            value: expr,
        };
        let local = Expr::with_ty(ExprKind::Local(name), span, ty);
        (vec![stmt], local)
    }
}

fn wrap_block(stmts: Vec<Stmt>, result: Expr, span: Span, ty: Option<TypeRef>) -> Expr {
    if stmts.is_empty() {
        result
    } else {
        Expr::with_ty(ExprKind::Block(stmts, Box::new(result)), span, ty)
    }
}

fn build_con_app(
    ctor: Constructor,
    args: Vec<Expr>,
    span: Span,
    result_ty: Option<TypeRef>,
) -> Expr {
    let con_ty = con_curried_type(&ctor.fields, result_ty.as_ref());
    let mut cur = Expr::with_ty(ExprKind::Con(ctor), span, con_ty);
    for (i, arg) in args.into_iter().enumerate() {
        let next_ty = cur_result_type(cur.ty.as_deref());
        let _ = i;
        cur = Expr::with_ty(
            ExprKind::App {
                func: Box::new(cur),
                arg: Box::new(arg),
                stage: Stage::Pure,
                arg_first: false,
            },
            span,
            next_ty,
        );
    }
    if cur.ty.is_none() {
        cur.ty = result_ty;
    }
    cur
}
