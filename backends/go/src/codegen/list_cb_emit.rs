//! Callback compilation helpers (`compile_cb1`, `compile_cb2`, `dynamic_cb1`,
//! `dynamic_cb2`) for typed Go slice primitives.

use std::{mem, slice};

use flick_ir::{Dict, Expr, ExprKind, IrType, Lit, Param, Pat, Stage, Stmt};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::closures::quiet;
use super::go_type::{GoType, Typed};
use super::layout::{Code, block, call, statement};
use super::list_conv::ListConvDirection;
use super::names;
use super::typed::resolve_scalar_method_head;

impl<'a> Gen<'a> {
    pub(super) fn eval_slice_arg(
        &mut self,
        xs_opt: Option<&Expr>,
        piped: Option<&(Typed<'a>, Stage)>,
        list_gt: &GoType,
    ) -> Document<'a> {
        if let Some(xs) = xs_opt {
            self.expr_into(xs, Some(list_gt)).doc
        } else {
            let (pv, _) = piped.expect("piped slice argument");
            self.coerce(pv.clone(), Some(list_gt)).doc
        }
    }

    pub(super) fn cb_is_quiet(&self, cb_expr: &Expr) -> bool {
        quiet(cb_expr)
            || resolve_scalar_method_head(cb_expr, self.input.lang).is_some()
            || matches!(
                &cb_expr.kind,
                ExprKind::Global { module, name, .. }
                    if !matches!(self.shape_of(module, name), super::Shape::Func { params: 0, .. })
            )
    }

    pub(super) fn eval_unary_cb_and_slice(
        &mut self,
        cb_expr: &Expr,
        xs_opt: Option<&Expr>,
        piped: Option<&(Typed<'a>, Stage)>,
        list_gt: &GoType,
        sig: (Option<GoType>, Option<GoType>),
    ) -> (Document<'a>, Document<'a>) {
        if self.cb_is_quiet(cb_expr) && xs_opt.is_none_or(|x| !has_var_assign(x)) {
            let xs_doc = self.eval_slice_arg(xs_opt, piped, list_gt);
            let cb_doc = self.compile_cb1(cb_expr, sig.0, sig.1.as_ref());
            (xs_doc, cb_doc)
        } else if let Some(cb_doc) =
            self.try_partial_direct_cb(cb_expr, slice::from_ref(&sig.0), sig.1.as_ref())
        {
            let xs_doc = self.eval_slice_arg(xs_opt, piped, list_gt);
            (xs_doc, cb_doc)
        } else {
            let cb_v = self.expr(cb_expr);
            let cb_s = self.spill(cb_v);
            let xs_doc = self.eval_slice_arg(xs_opt, piped, list_gt);
            let cb_doc = self.dynamic_cb1(cb_s.doc, sig.0.as_ref(), sig.1.as_ref());
            (xs_doc, cb_doc)
        }
    }

    pub(super) fn eval_binary_cb_and_slice(
        &mut self,
        cb_expr: &Expr,
        xs_opt: Option<&Expr>,
        piped: Option<&(Typed<'a>, Stage)>,
        list_gt: &GoType,
        param_tys: (Option<GoType>, Option<GoType>),
        ret_ty: Option<&GoType>,
    ) -> (Document<'a>, Document<'a>) {
        if self.cb_is_quiet(cb_expr) && xs_opt.is_none_or(|x| !has_var_assign(x)) {
            let xs_doc = self.eval_slice_arg(xs_opt, piped, list_gt);
            let cb_doc = self.compile_cb2(cb_expr, param_tys.0, param_tys.1, ret_ty);
            (xs_doc, cb_doc)
        } else if let Some(cb_doc) =
            self.try_partial_direct_cb(cb_expr, &[param_tys.0.clone(), param_tys.1.clone()], ret_ty)
        {
            let xs_doc = self.eval_slice_arg(xs_opt, piped, list_gt);
            (xs_doc, cb_doc)
        } else {
            let cb_v = self.expr(cb_expr);
            let cb_s = self.spill(cb_v);
            let xs_doc = self.eval_slice_arg(xs_opt, piped, list_gt);
            let cb_doc =
                self.dynamic_cb2(cb_s.doc, param_tys.0.as_ref(), param_tys.1.as_ref(), ret_ty);
            (xs_doc, cb_doc)
        }
    }

    pub(super) fn compile_cb1(
        &mut self,
        cb_expr: &Expr,
        p0_ty: Option<GoType>,
        ret_ty: Option<&GoType>,
    ) -> Document<'a> {
        let a = self.a;
        if let Some(direct) = self.try_direct_fn_ref(cb_expr, slice::from_ref(&p0_ty), ret_ty) {
            return direct;
        }
        if let Some(partial) = self.try_partial_direct_cb(cb_expr, slice::from_ref(&p0_ty), ret_ty)
        {
            return partial;
        }
        if let Some(sm) = resolve_scalar_method_head(cb_expr, self.input.lang)
            && sm.arity() == 1
            && p0_ty == Some(GoType::Scalar(sm.scalar()))
            && ret_ty == Some(&sm.result())
        {
            let t0 = self.go_type_name(p0_ty.as_ref());
            let tr = self.go_type_name(ret_ty);
            let body = self.scalar_method_call(sm, &[Code::leaf(a, "p0")]).code.doc;
            return docvec![
                a,
                "func(fb *flickrt.Fiber, p0 ",
                t0,
                ") ",
                tr,
                " { return ",
                body,
                " }"
            ];
        }
        if let Some(ref gt) = p0_ty
            && let Some(tm) = self.typed_method_head(cb_expr, None, Some(gt))
            && tm.arity() == 1
            && ret_ty == Some(&tm.result())
        {
            let t0 = self.go_type_name(p0_ty.as_ref());
            let tr = self.go_type_name(ret_ty);
            let body = self.typed_method_call(&tm, &[Code::leaf(a, "p0")]).code.doc;
            return docvec![
                a,
                "func(fb *flickrt.Fiber, p0 ",
                t0,
                ") ",
                tr,
                " { return ",
                body,
                " }"
            ];
        }
        if let Some((params, body)) = peel_pure_lambda(cb_expr, 1) {
            return self.emit_lambda_cb(&[params[0]], &[p0_ty], ret_ty, body);
        }
        let cb_v = self.expr(cb_expr);
        let cb_s = self.spill(cb_v);
        self.dynamic_cb1(cb_s.doc, p0_ty.as_ref(), ret_ty)
    }

    pub(super) fn compile_cb2(
        &mut self,
        cb_expr: &Expr,
        p0_ty: Option<GoType>,
        p1_ty: Option<GoType>,
        ret_ty: Option<&GoType>,
    ) -> Document<'a> {
        if let Some(direct) =
            self.try_direct_fn_ref(cb_expr, &[p0_ty.clone(), p1_ty.clone()], ret_ty)
        {
            return direct;
        }
        if let Some(partial) =
            self.try_partial_direct_cb(cb_expr, &[p0_ty.clone(), p1_ty.clone()], ret_ty)
        {
            return partial;
        }
        if let Some((params, body)) = peel_pure_lambda(cb_expr, 2) {
            return self.emit_lambda_cb(&params, &[p0_ty, p1_ty], ret_ty, body);
        }
        let cb_v = self.expr(cb_expr);
        let cb_s = self.spill(cb_v);
        self.dynamic_cb2(cb_s.doc, p0_ty.as_ref(), p1_ty.as_ref(), ret_ty)
    }

    pub(super) fn try_partial_direct_cb(
        &mut self,
        cb_expr: &Expr,
        rem_param_tys: &[Option<GoType>],
        ret_ty: Option<&GoType>,
    ) -> Option<Document<'a>> {
        let (head, applied) = peel_pure_partial(cb_expr)?;
        let k = applied.len();
        let (fn_name, dicts, params, types, takes_fiber) = match head {
            PartialHead::Global(module, name, dicts) => {
                let t = self.direct_shape(module, name, dicts.len())?;
                if t.effects != 0 || t.params != k + rem_param_tys.len() {
                    return None;
                }
                self.reads(&t.module);
                let f = self.a.alloc_str(&names::func(&t.module, &t.name));
                (f, dicts, t.params, t.types, true)
            }
            PartialHead::Local(name) => {
                let lf = self.local_direct_shape(name)?;
                if lf.effects != 0 || lf.types.nullary || lf.params != k + rem_param_tys.len() {
                    return None;
                }
                (lf.var, &[][..], lf.params, lf.types, lf.takes_fiber)
            }
        };
        self.register_types(&types);
        let a = self.a;
        let mut call_args: Vec<Document<'a>> =
            Vec::with_capacity(usize::from(takes_fiber) + dicts.len() + params);
        if takes_fiber {
            call_args.push(a.text("fb"));
        }
        for d in dicts {
            let dc = self.dict(d);
            call_args.push(self.spill(dc).doc);
        }
        let wants: Vec<Option<GoType>> = (0..k).map(|i| types.param(i).cloned()).collect();
        let codes = self.ordered_into(&applied, &wants);
        for (code, want) in codes.into_iter().zip(&wants) {
            let t = self.temp();
            let ty_s = self.go_type_name(want.as_ref());
            self.emit(docvec![a, "var ", t, " ", ty_s, " = ", code]);
            self.emit_guard(t);
            call_args.push(a.text(t));
        }
        let saved = (
            self.tail.take(),
            mem::replace(&mut self.generator, false),
            mem::replace(&mut self.returns, ret_ty.cloned()),
            self.fiber.take(),
            self.context.replace("fb"),
            self.uses_context.replace(false),
        );
        let p_names = ["p0", "p1", "p2"];
        let (mut stmts, res_code) = self.block(|g| {
            for (j, p_ty) in rem_param_tys.iter().enumerate() {
                let arg_code = g.coerce(
                    Typed {
                        code: Code::leaf(a, p_names[j]),
                        ty: p_ty.clone(),
                    },
                    types.param(k + j),
                );
                call_args.push(arg_code.doc);
            }
            let raw = Typed {
                code: Code::call(call(a, fn_name, call_args)),
                ty: types.result().cloned(),
            };
            g.coerce(raw, ret_ty)
        });
        (
            self.tail,
            self.generator,
            self.returns,
            self.fiber,
            self.context,
        ) = (saved.0, saved.1, saved.2, saved.3, saved.4);
        self.uses_context.set(saved.5);
        stmts.push(statement(a, docvec![a, "return ", res_code]).into());
        let mut sig_parts = vec![a.text("fb *flickrt.Fiber")];
        for (i, p_ty) in rem_param_tys.iter().enumerate() {
            let ty_s = self.go_type_name(p_ty.as_ref());
            sig_parts.push(docvec![a, p_names[i], " ", ty_s]);
        }
        let ret_s = self.go_type_name(ret_ty);
        Some(docvec![
            a,
            "func(",
            a.join(sig_parts, a.text(", ")),
            ") ",
            ret_s,
            " ",
            block(a, stmts)
        ])
    }

    pub(super) fn try_direct_fn_ref(
        &mut self,
        cb_expr: &Expr,
        param_tys: &[Option<GoType>],
        ret_ty: Option<&GoType>,
    ) -> Option<Document<'a>> {
        if let ExprKind::Local(name) = &cb_expr.kind {
            let lf = self.local_direct_shape(name)?;
            if lf.params != param_tys.len()
                || lf.effects != 0
                || lf.types.nullary
                || !lf.takes_fiber
            {
                return None;
            }
            for (i, want) in param_tys.iter().enumerate() {
                if lf.types.param(i) != want.as_ref() {
                    return None;
                }
            }
            if lf.types.result() != ret_ty {
                return None;
            }
            self.register_types(&lf.types);
            return Some(self.a.text(lf.var));
        }
        let (module, name) = match &cb_expr.kind {
            ExprKind::Global { module, name, .. } => (module.as_str(), name.as_str()),
            ExprKind::Dicts(inner, dicts) if dicts.is_empty() => match &inner.kind {
                ExprKind::Global { module, name, .. } => (module.as_str(), name.as_str()),
                _ => return None,
            },
            _ => return None,
        };
        let t = self.direct_shape(module, name, 0)?;
        if t.params != param_tys.len() || t.effects != 0 {
            return None;
        }
        for (i, want) in param_tys.iter().enumerate() {
            if t.types.param(i) != want.as_ref() {
                return None;
            }
        }
        if t.types.result() != ret_ty {
            return None;
        }
        self.reads(&t.module);
        self.register_types(&t.types);
        Some(
            self.a
                .text(self.a.alloc_str(&names::func(&t.module, &t.name))),
        )
    }

    pub(super) fn emit_lambda_cb(
        &mut self,
        params: &[&Param],
        param_tys: &[Option<GoType>],
        ret_ty: Option<&GoType>,
        body: &Expr,
    ) -> Document<'a> {
        let a = self.a;
        let prev_uses = self.uses_context.replace(false);
        let saved = (
            self.tail.take(),
            mem::replace(&mut self.generator, false),
            mem::replace(&mut self.returns, ret_ty.cloned()),
            self.fiber.take(),
            self.context.replace("fb"),
            self.go_types.clone(),
            self.local_funcs.clone(),
        );
        let p_names = ["p0", "p1", "p2"];
        let (stmts, ()) = self.block(|g| {
            for (i, (&p, p_ty)) in params.iter().zip(param_tys).enumerate() {
                let p_var = p_names[i];
                match &p.pat {
                    Pat::Bind(n) => g.bind_typed(n, Code::leaf(a, p_var), p_ty.clone()),
                    Pat::Wild | Pat::Lit(Lit::Unit) => {}
                    pat => g.destructure(pat, a.text(p_var), p_ty.clone()),
                }
            }
            g.tail_expr(body);
        });
        (
            self.tail,
            self.generator,
            self.returns,
            self.fiber,
            self.context,
            self.go_types,
            self.local_funcs,
        ) = saved;
        self.uses_context.set(prev_uses);
        let mut sig_parts = vec![a.text("fb *flickrt.Fiber")];
        for (i, p_ty) in param_tys.iter().enumerate() {
            let ty_s = self.go_type_name(p_ty.as_ref());
            sig_parts.push(docvec![a, p_names[i], " ", ty_s]);
        }
        let ret_s = self.go_type_name(ret_ty);
        docvec![
            a,
            "func(",
            a.join(sig_parts, a.text(", ")),
            ") ",
            ret_s,
            " ",
            block(a, stmts)
        ]
    }

    pub(super) fn dynamic_cb1(
        &mut self,
        fn_doc: Document<'a>,
        p0_ty: Option<&GoType>,
        ret_ty: Option<&GoType>,
    ) -> Document<'a> {
        let a = self.a;
        let b0 = match p0_ty {
            Some(gt) => {
                self.record_boundary_conv(ListConvDirection::Box, gt);
                gt.box_if_needed(a, a.text("p0"))
            }
            None => a.text("p0"),
        };
        let applied = call(a, "flickrt.Apply", [a.text("fb"), fn_doc, b0]);
        let res = match ret_ty {
            Some(gt) => {
                self.record_boundary_conv(ListConvDirection::Unbox, gt);
                gt.unbox_doc(a, applied)
            }
            None => applied,
        };
        let t0 = self.go_type_name(p0_ty);
        let tr = self.go_type_name(ret_ty);
        docvec![
            a,
            "func(fb *flickrt.Fiber, p0 ",
            t0,
            ") ",
            tr,
            " ",
            block(a, [statement(a, docvec![a, "return ", res])])
        ]
    }

    pub(super) fn dynamic_cb2(
        &mut self,
        fn_doc: Document<'a>,
        p0_ty: Option<&GoType>,
        p1_ty: Option<&GoType>,
        ret_ty: Option<&GoType>,
    ) -> Document<'a> {
        let a = self.a;
        let b0 = match p0_ty {
            Some(gt) => {
                self.record_boundary_conv(ListConvDirection::Box, gt);
                gt.box_if_needed(a, a.text("p0"))
            }
            None => a.text("p0"),
        };
        let b1 = match p1_ty {
            Some(gt) => {
                self.record_boundary_conv(ListConvDirection::Box, gt);
                gt.box_if_needed(a, a.text("p1"))
            }
            None => a.text("p1"),
        };
        let applied = call(a, "flickrt.Apply2", [a.text("fb"), fn_doc, b0, b1]);
        let res = match ret_ty {
            Some(gt) => {
                self.record_boundary_conv(ListConvDirection::Unbox, gt);
                gt.unbox_doc(a, applied)
            }
            None => applied,
        };
        let t0 = self.go_type_name(p0_ty);
        let t1 = self.go_type_name(p1_ty);
        let tr = self.go_type_name(ret_ty);
        docvec![
            a,
            "func(fb *flickrt.Fiber, p0 ",
            t0,
            ", p1 ",
            t1,
            ") ",
            tr,
            " ",
            block(a, [statement(a, docvec![a, "return ", res])])
        ]
    }
}

pub(super) fn cb_is_pure(cb_expr: &Expr, arity: usize) -> bool {
    if let Some(mut cur) = cb_expr.ty.as_deref() {
        for _ in 0..arity {
            while let IrType::Forall { body, .. } = cur {
                cur = body;
            }
            let IrType::Fun { stage, result, .. } = cur else {
                return false;
            };
            if *stage != Stage::Pure {
                return false;
            }
            cur = result;
        }
        return true;
    }
    peel_pure_lambda(cb_expr, arity).is_some()
}

pub(super) fn cb_return_ty(cb_expr: &Expr, arity: usize) -> Option<&IrType> {
    let mut cur = cb_expr.ty.as_deref()?;
    for _ in 0..arity {
        while let IrType::Forall { body, .. } = cur {
            cur = body;
        }
        let IrType::Fun { result, .. } = cur else {
            return None;
        };
        cur = result;
    }
    Some(cur)
}

pub(super) fn peel_pure_lambda(mut e: &Expr, arity: usize) -> Option<(Vec<&Param>, &Expr)> {
    let mut out = Vec::with_capacity(arity);
    while out.len() < arity {
        let ExprKind::Lambda { params, body } = &e.kind else {
            return None;
        };
        if params.is_empty() || params.iter().any(|p| p.stage != Stage::Pure) {
            return None;
        }
        if out.len() + params.len() > arity {
            return None;
        }
        out.extend(params.iter());
        e = body;
    }
    Some((out, e))
}

pub(super) fn has_var_assign(root: &Expr) -> bool {
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        if let ExprKind::Block(stmts, tail) = &e.kind {
            for s in stmts {
                match s {
                    Stmt::Assign(_, _) => return true,
                    Stmt::Let { value, .. } | Stmt::Var { value, .. } | Stmt::Expr(value) => {
                        stack.push(value);
                    }
                    Stmt::Fun { .. } => {}
                }
            }
            stack.push(tail);
            continue;
        }
        if matches!(e.kind, ExprKind::Lambda { .. }) {
            continue;
        }
        e.each_child(&mut |c| stack.push(c));
    }
    false
}

enum PartialHead<'e> {
    Global(&'e str, &'e str, &'e [Dict]),
    Local(&'e str),
}

fn peel_pure_partial(mut e: &Expr) -> Option<(PartialHead<'_>, Vec<&Expr>)> {
    let mut rev_args: Vec<&Expr> = Vec::new();
    while let ExprKind::App {
        func,
        arg,
        stage,
        arg_first,
    } = &e.kind
    {
        if *arg_first || *stage != Stage::Pure {
            return None;
        }
        rev_args.push(arg);
        e = func;
    }
    if rev_args.is_empty() {
        return None;
    }
    let head = match &e.kind {
        ExprKind::Local(name) => PartialHead::Local(name),
        ExprKind::Global { module, name, .. } => PartialHead::Global(module, name, &[]),
        ExprKind::Dicts(inner, dicts) => match &inner.kind {
            ExprKind::Global { module, name, .. } => PartialHead::Global(module, name, dicts),
            _ => return None,
        },
        _ => return None,
    };
    rev_args.reverse();
    Some((head, rev_args))
}
