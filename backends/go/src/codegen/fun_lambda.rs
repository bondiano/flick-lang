//! Typed Go lambda emission (`lambda_typed`), non-direct `Stmt::Fun`
//! assignment into `GoType::Fun`, and typed callback passthrough adapters
//! (`finish_cb1_doc` / `finish_cb2_doc` / `finish_cb3_doc`).

use std::mem;

use flick_backend_support::tail::{Callee, Target};
use flick_ir::{Expr, ExprKind, Param, Stage};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::fun_repr::{FunRepr, has_unspecialized_type_vars};
use super::go_type::{GoType, Typed, Want};
use super::layout::{Code, block, call};
use super::shape::Types;

impl<'a> Gen<'a> {
    /// Emits a lambda as a concrete typed Go function value (`GoType::Fun`) in
    /// release mode when its signature is concrete and `want` accepts it.
    pub(super) fn lambda_typed(
        &mut self,
        e: &Expr,
        params: &[Param],
        body: &Expr,
        target: Option<Target>,
        want: Want<'_>,
    ) -> Typed<'a> {
        if !self.specialized || matches!(want, Want::Value) {
            return Typed {
                code: self.lambda(params, body, target),
                ty: None,
            };
        }
        let target_repr = match want {
            Want::Exact(GoType::Fun(repr)) => Some(repr.clone()),
            Want::Exact(_) => {
                return Typed {
                    code: self.lambda(params, body, target),
                    ty: None,
                };
            }
            Want::Any => match self.go_type_of(e.ty.as_deref()) {
                Some(GoType::Fun(repr)) => Some(repr),
                _ => self.fun_repr_from_params(params, body),
            },
            Want::Value => unreachable!(),
        };
        let Some(repr) = target_repr else {
            return Typed {
                code: self.lambda(params, body, target),
                ty: None,
            };
        };
        self.emit_lambda_as_fun(params, body, target, repr)
    }

    pub(super) fn fun_repr_from_params(&self, params: &[Param], body: &Expr) -> Option<FunRepr> {
        let decls = self.decls?;
        if params.is_empty() {
            return None;
        }
        for p in params {
            let pty = p.ty.as_deref()?;
            if has_unspecialized_type_vars(self.input.lang, decls, pty, 0) {
                return None;
            }
        }
        let bty = body.ty.as_deref()?;
        if has_unspecialized_type_vars(self.input.lang, decls, bty, 0) {
            return None;
        }
        let p_gt = self.go_type_of(params[0].ty.as_deref());
        let effectful = params[0].stage != Stage::Pure;
        let res_gt = if params.len() == 1 {
            self.go_type_of(Some(bty))
        } else {
            self.fun_repr_from_params(&params[1..], body)
                .map(GoType::Fun)
        };
        Some(FunRepr {
            params: vec![p_gt],
            effectful,
            result: res_gt.map(Box::new),
        })
    }

    fn emit_lambda_as_fun(
        &mut self,
        params: &[Param],
        body: &Expr,
        target: Option<Target>,
        repr: FunRepr,
    ) -> Typed<'a> {
        let a = self.a;
        let n = repr.params.len();
        let split = params
            .iter()
            .position(|p| p.stage != Stage::Pure)
            .map_or(params.len(), |i| i + 1);
        if n == 0
            || n > params.len()
            || n > split
            || (n == split && repr.effectful != (params[n - 1].stage != Stage::Pure))
            || (n < split && repr.effectful)
        {
            let erased = self.lambda(params, body, target);
            let gt = GoType::Fun(repr);
            self.register_go_type(&gt);
            return Typed {
                code: gt.unbox_doc(a, erased.doc).into(),
                ty: Some(gt),
            };
        }
        let sig_types = Types::of(repr.result.as_deref().cloned(), &repr.params);
        self.register_types(&sig_types);
        let prev_uses = self.uses_context.replace(false);
        let saved = (
            mem::replace(&mut self.fiber, repr.effectful.then_some("fb")),
            self.context.replace("fb"),
            self.returns.take(),
            self.local_funcs.clone(),
            self.raw_origins.clone(),
            self.go_types.clone(),
            self.tail.take(),
            mem::replace(&mut self.generator, false),
        );
        let (heads, stmts) = if n == params.len() {
            self.function_body(params, body, target, &sig_types)
        } else {
            let (body_stmts, heads) = self.block(|g| {
                let heads = g.bind_params(&params[..n], &sig_types, body);
                let inner_want = Want::of(repr.result.as_deref());
                let inner = g.lambda_typed(body, &params[n..], body, None, inner_want);
                let res = g.coerce(inner, repr.result.as_deref());
                g.emit(docvec![a, "return ", res]);
                heads
            });
            (heads, body_stmts)
        };
        (
            self.fiber,
            self.context,
            self.returns,
            self.local_funcs,
            self.raw_origins,
            self.go_types,
            self.tail,
            self.generator,
        ) = saved;
        self.uses_context.set(prev_uses);
        let mut sig_params = vec![a.text("fb *flickrt.Fiber")];
        for (i, &h) in heads.iter().enumerate() {
            let ty_s = self.go_type_name(repr.params[i].as_ref());
            sig_params.push(docvec![a, h, " ", ty_s]);
        }
        let ret_s = self.go_type_name(repr.result.as_deref());
        let doc = docvec![
            a,
            "func(",
            a.join(sig_params, a.text(", ")),
            ") ",
            ret_s,
            " ",
            block(a, stmts)
        ];
        Typed {
            code: Code::from(doc),
            ty: Some(GoType::Fun(repr)),
        }
    }

    /// Evaluates a non-direct `Stmt::Fun` initializer into a concrete
    /// `GoType::Fun` variable `l` and emits its assignment.
    pub(super) fn emit_typed_fun_assign(
        &mut self,
        name: &str,
        l: &'a str,
        rec: bool,
        value: &Expr,
        gt: &GoType,
    ) {
        let a = self.a;
        let target = rec.then(|| Target {
            callee: Callee::Local(name.to_owned()),
            dicts: Vec::new(),
        });
        let (stmts, v) = self.block(|g| match &value.kind {
            ExprKind::Lambda { params, body } => {
                g.lambda_typed(value, params, body, target, Want::Exact(gt))
            }
            _ => g.eval(value, Want::Exact(gt)),
        });
        self.buf.extend(stmts);
        let code = self.coerce(v, Some(gt));
        self.emit(docvec![a, l, " = ", code]);
    }

    /// Evaluates a callback expression and spills it preserving `GoType::Fun`
    /// in release mode.
    pub(super) fn eval_cb_spilled(&mut self, cb_expr: &Expr) -> Typed<'a> {
        if self.specialized {
            let cb_t = self.eval(cb_expr, Want::Any);
            self.spill_typed(cb_t)
        } else {
            let cb_v = self.expr(cb_expr);
            Typed {
                code: self.spill(cb_v),
                ty: None,
            }
        }
    }

    /// Converts an already-evaluated 1-arg callback into a Go function
    /// `func(*flickrt.Fiber, T0) Tr`, avoiding `flickrt.Apply` when `cb_t` has
    /// a concrete `GoType::Fun` representation.
    pub(super) fn finish_cb1_doc(
        &mut self,
        cb_t: Typed<'a>,
        p0_ty: Option<GoType>,
        ret_ty: Option<&GoType>,
    ) -> Document<'a> {
        if self.specialized && matches!(cb_t.ty, Some(GoType::Fun(_))) {
            let want_repr = FunRepr {
                params: vec![p0_ty],
                effectful: false,
                result: ret_ty.cloned().map(Box::new),
            };
            return self.coerce(cb_t, Some(&GoType::Fun(want_repr))).doc;
        }
        let cb_v = self.to_value(cb_t);
        let cb_s = self.spill(cb_v);
        self.dynamic_cb1(cb_s.doc, p0_ty.as_ref(), ret_ty)
    }

    /// Converts an already-evaluated 2-arg callback into a Go function
    /// `func(*flickrt.Fiber, T0, T1) Tr`, adapting curried `GoType::Fun`
    /// values directly without `flickrt.Apply2`.
    pub(super) fn finish_cb2_doc(
        &mut self,
        cb_t: Typed<'a>,
        p0_ty: Option<GoType>,
        p1_ty: Option<GoType>,
        ret_ty: Option<&GoType>,
    ) -> Document<'a> {
        if self.specialized && matches!(cb_t.ty, Some(GoType::Fun(_))) {
            let a = self.a;
            let t0 = self.go_type_name(p0_ty.as_ref());
            let t1 = self.go_type_name(p1_ty.as_ref());
            let tr = self.go_type_name(ret_ty);
            let inner_repr = FunRepr {
                params: vec![p1_ty],
                effectful: false,
                result: ret_ty.cloned().map(Box::new),
            };
            let outer_repr = FunRepr {
                params: vec![p0_ty],
                effectful: false,
                result: Some(Box::new(GoType::Fun(inner_repr))),
            };
            let outer_gt = GoType::Fun(outer_repr);
            let coerced = self.coerce(cb_t, Some(&outer_gt));
            let spilled = self.spill_typed(Typed {
                code: coerced,
                ty: Some(outer_gt),
            });
            let step1 = call(a, spilled.code.doc, [a.text("fb"), a.text("p0")]);
            let body = call(a, step1, [a.text("fb"), a.text("p1")]);
            return docvec![
                a,
                "func(fb *flickrt.Fiber, p0 ",
                t0,
                ", p1 ",
                t1,
                ") ",
                tr,
                " { return ",
                body,
                " }"
            ];
        }
        let cb_v = self.to_value(cb_t);
        let cb_s = self.spill(cb_v);
        self.dynamic_cb2(cb_s.doc, p0_ty.as_ref(), p1_ty.as_ref(), ret_ty)
    }

    /// Converts an already-evaluated 3-arg callback into a Go function
    /// `func(*flickrt.Fiber, T0, T1, T2) Tr`, adapting curried `GoType::Fun`
    /// values directly without `flickrt.Apply3`.
    pub(super) fn finish_cb3_doc(
        &mut self,
        cb_t: Typed<'a>,
        p_tys: &[Option<GoType>; 3],
        ret_ty: Option<&GoType>,
    ) -> Document<'a> {
        if self.specialized && matches!(cb_t.ty, Some(GoType::Fun(_))) {
            let a = self.a;
            let t0 = self.go_type_name(p_tys[0].as_ref());
            let t1 = self.go_type_name(p_tys[1].as_ref());
            let t2 = self.go_type_name(p_tys[2].as_ref());
            let tr = self.go_type_name(ret_ty);
            let s2 = FunRepr {
                params: vec![p_tys[2].clone()],
                effectful: false,
                result: ret_ty.cloned().map(Box::new),
            };
            let s1 = FunRepr {
                params: vec![p_tys[1].clone()],
                effectful: false,
                result: Some(Box::new(GoType::Fun(s2))),
            };
            let s0 = FunRepr {
                params: vec![p_tys[0].clone()],
                effectful: false,
                result: Some(Box::new(GoType::Fun(s1))),
            };
            let outer_gt = GoType::Fun(s0);
            let coerced = self.coerce(cb_t, Some(&outer_gt));
            let spilled = self.spill_typed(Typed {
                code: coerced,
                ty: Some(outer_gt),
            });
            let step1 = call(a, spilled.code.doc, [a.text("fb"), a.text("p0")]);
            let step2 = call(a, step1, [a.text("fb"), a.text("p1")]);
            let body = call(a, step2, [a.text("fb"), a.text("p2")]);
            return docvec![
                a,
                "func(fb *flickrt.Fiber, p0 ",
                t0,
                ", p1 ",
                t1,
                ", p2 ",
                t2,
                ") ",
                tr,
                " { return ",
                body,
                " }"
            ];
        }
        let cb_v = self.to_value(cb_t);
        let cb_s = self.spill(cb_v);
        self.dynamic_cb3(
            cb_s.doc,
            p_tys[0].as_ref(),
            p_tys[1].as_ref(),
            p_tys[2].as_ref(),
            ret_ty,
        )
    }
}
