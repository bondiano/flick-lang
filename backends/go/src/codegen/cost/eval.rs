//! Boundary-crossing cost evaluation over typed IR expressions and calls.

use flick_backend_support::opt::{CostScope, ResultContext};
use flick_ir::{Constructor, Expr, ExprKind, IrType, Pat, Stage};

use super::scope::TypeEnv;
use super::{FuncSig, GoInlineCost};
use crate::codegen::adt::AdtShape;
use crate::codegen::arith::Native;
use crate::codegen::go_type::{GoType, OptCon, OptPayload, OptRepr};
use crate::codegen::predict::lit_go_type;
use crate::codegen::record::RecordShape;
use crate::codegen::tuple::TupleShape;
use crate::codegen::typed::resolve_scalar_method_head;

#[derive(Clone, Copy)]
pub(super) enum CostWant<'w> {
    Any,
    Exact(Option<&'w GoType>),
}

/// Boundary cost when coercing `actual` (`None` = `flickrt.Value`) to `expected`.
pub(super) fn coerce_cost(actual: Option<&GoType>, expected: Option<&GoType>) -> u32 {
    match (actual, expected) {
        (Some(_), Some(_)) | (None, None) => 0,
        (Some(gt), None) => box_cost(gt),
        (None, Some(gt)) => unbox_cost(gt),
    }
}

pub(super) fn box_cost(gt: &GoType) -> u32 {
    match gt {
        // O(len) slice allocation + element loop.
        GoType::List(_) | GoType::Opt(OptRepr::Flag(OptPayload::List(_))) => 6,
        // Heap-allocates `*flickrt.Data`, `*T_*`, `[]flickrt.Value`, or a closure adapter.
        GoType::Opt(_) | GoType::Adt(_) | GoType::Tuple(_) | GoType::Fun(_) => 3,
        // Value-receiver `RecordView` interface boxing (0-sized `R_empty` is cheap).
        GoType::Record(r) if r.fields.is_empty() => 1,
        GoType::Record(_) => 2,
        // Native Go scalar or preallocated Ordering singleton -> `flickrt.Value`.
        GoType::Scalar(_) | GoType::Ordering => 1,
    }
}

pub(super) fn unbox_cost(gt: &GoType) -> u32 {
    match gt {
        GoType::List(_) | GoType::Opt(OptRepr::Flag(OptPayload::List(_))) => 6,
        GoType::Opt(_) | GoType::Adt(_) | GoType::Record(_) | GoType::Tuple(_) => 2,
        GoType::Scalar(_) | GoType::Ordering => 1,
        GoType::Fun(_) => 3,
    }
}

pub(super) fn finish(
    actual: Option<GoType>,
    cost: u32,
    want: CostWant<'_>,
) -> (Option<GoType>, u32) {
    match want {
        CostWant::Any => (actual, cost),
        CostWant::Exact(exp) => (exp.cloned(), cost + coerce_cost(actual.as_ref(), exp)),
    }
}

fn app_spine(e: &Expr) -> (&Expr, Vec<&Expr>) {
    let (mut head, mut piped) = (e, None);
    if let ExprKind::App {
        func,
        arg,
        arg_first: true,
        ..
    } = &e.kind
    {
        (head, piped) = (func, Some(&**arg));
    }
    let (head, mut args) = head.pure_spine();
    args.extend(piped);
    (head, args)
}

fn head_global(head: &Expr) -> Option<(&str, &str, usize)> {
    match &head.kind {
        ExprKind::Global { module, name, .. } => Some((module, name, 0)),
        ExprKind::Dicts(inner, dicts) => match &inner.kind {
            ExprKind::Global { module, name, .. } => Some((module, name, dicts.len())),
            _ => None,
        },
        _ => None,
    }
}

impl GoInlineCost<'_> {
    pub(super) fn crosses_erased_at_site(&self, call: &Expr, scope: &CostScope<'_>) -> bool {
        let natural = GoType::of(self.lang, &self.decls, call.ty.as_deref());
        let root_want = match scope.result_context {
            ResultContext::Erased => CostWant::Exact(None),
            ResultContext::Natural => CostWant::Exact(natural.as_ref()),
        };
        let mut env = TypeEnv::new(self, scope.locals);
        self.call_crosses_erased_boundary(call, root_want, &mut env)
    }

    pub(super) fn compute_savings(
        &self,
        call: &Expr,
        inlined: &Expr,
        scope: &CostScope<'_>,
    ) -> u32 {
        let natural = GoType::of(self.lang, &self.decls, call.ty.as_deref());
        let root_want = match scope.result_context {
            ResultContext::Erased => CostWant::Exact(None),
            ResultContext::Natural => CostWant::Exact(natural.as_ref()),
        };
        let mut env = TypeEnv::new(self, scope.locals);
        if !self.call_crosses_erased_boundary(call, root_want, &mut env) {
            return 0;
        }
        let (_, call_cost) = self.eval_expr(call, root_want, &mut env);
        let internal = self.callee_internal_cost(call);
        let (_, inlined_cost) = self.eval_expr(inlined, root_want, &mut env);
        call_cost
            .saturating_add(internal)
            .saturating_sub(inlined_cost)
    }

    pub(super) fn eval_any(&self, e: &Expr, env: &mut TypeEnv<'_, '_>) -> (Option<GoType>, u32) {
        self.eval_expr(e, CostWant::Any, env)
    }

    pub(super) fn go_type_of(&self, ty: Option<&IrType>) -> Option<GoType> {
        GoType::of(self.lang, &self.decls, ty)
    }

    pub(super) fn opt_repr_of(&self, ty: Option<&IrType>) -> Option<OptRepr> {
        OptRepr::of(self.lang, &self.decls, ty)
    }

    pub(super) fn adt_shape_of(
        &self,
        c: &Constructor,
        ty: Option<&IrType>,
    ) -> Option<(AdtShape, usize)> {
        let shape = AdtShape::of(self.lang, &self.decls, ty)?;
        let vi = shape.variant_index(c)?;
        Some((shape, vi))
    }

    /// Quick check: whether `call` itself passes any typed argument/function into
    /// an erased `flickrt.Value` parameter or receives a typed result from one.
    fn call_crosses_erased_boundary(
        &self,
        call: &Expr,
        root_want: CostWant<'_>,
        env: &mut TypeEnv<'_, '_>,
    ) -> bool {
        let (head, args) = app_spine(call);
        let Some((module, name, dicts)) = head_global(head) else {
            return false;
        };
        let key = (module.to_owned(), name.to_owned());
        let Some(sig) = self.funcs.get(&key) else {
            return false;
        };
        if sig.dicts != dicts || sig.params != args.len() {
            return false;
        }
        if let CostWant::Exact(Some(_)) = root_want
            && sig.types.result().is_none()
        {
            return true;
        }
        for (i, arg) in args.iter().enumerate() {
            if sig.types.param(i).is_none()
                && (self.wrapper_cost(arg) > 0 || self.eval_any(arg, env).0.is_some())
            {
                return true;
            }
        }
        if module == "Option"
            && matches!(name, "is_some" | "is_none" | "with_default" | "or_else")
            && let Some(opt_arg) = args.last()
            && self.opt_repr_of(opt_arg.ty.as_deref()).is_some()
            && self.eval_any(opt_arg, env).0.is_none()
        {
            return true;
        }
        false
    }

    fn callee_internal_cost(&self, call: &Expr) -> u32 {
        let (head, _) = app_spine(call);
        let Some((module, name, _)) = head_global(head) else {
            return 0;
        };
        let key = (module.to_owned(), name.to_owned());
        if let Some(&cached) = self.callee_costs.borrow().get(&key) {
            return cached;
        }
        let Some(&(params, body)) = self.bodies.get(&key) else {
            return 0;
        };
        self.callee_costs.borrow_mut().insert(key.clone(), 0);
        let mut env = TypeEnv::new(self, &[]);
        for p in params {
            match &p.pat {
                Pat::Bind(n) => env.push(n.clone(), self.go_type_of(p.ty.as_deref())),
                pat => {
                    let pt = self.go_type_of(p.ty.as_deref());
                    env.push_pat(pat, pt.as_ref());
                }
            }
        }
        let ret_ty = self.go_type_of(body.ty.as_deref());
        let (_, cost) = self.eval_expr(body, CostWant::Exact(ret_ty.as_ref()), &mut env);
        self.callee_costs.borrow_mut().insert(key, cost);
        cost
    }

    pub(super) fn wrapper_cost(&self, e: &Expr) -> u32 {
        if let Some((module, name, dicts)) = head_global(e) {
            if let Some(sig) = self.funcs.get(&(module.to_owned(), name.to_owned()))
                && sig.params > 0
                && (sig.dicts != dicts || sig.types.any())
            {
                let mut c = 1;
                for i in 0..sig.params {
                    if let Some(gt) = sig.types.param(i) {
                        c += unbox_cost(gt);
                    }
                }
                if let Some(gt) = sig.types.result() {
                    c += if gt.needs_boxing() { box_cost(gt) } else { 1 };
                }
                return c;
            }
            return 0;
        }
        if let Some(sm) = resolve_scalar_method_head(e, self.lang) {
            return 1 + u32::try_from(sm.arity()).unwrap_or(1);
        }
        if let ExprKind::Con(c) = &e.kind
            && c.arity > 0
            && (self.opt_con(c) == Some(OptCon::Some) || self.adt_shape_of(c, None).is_some())
        {
            return 2;
        }
        0
    }

    pub(super) fn eval_expr(
        &self,
        e: &Expr,
        want: CostWant<'_>,
        env: &mut TypeEnv<'_, '_>,
    ) -> (Option<GoType>, u32) {
        match &e.kind {
            ExprKind::Lit(lit) => finish(lit_go_type(lit), 0, want),
            ExprKind::Local(name) | ExprKind::Var(name) => finish(env.lookup(name), 0, want),
            ExprKind::Con(c) => self.eval_con_atom(e, c, want),
            ExprKind::Global { .. } | ExprKind::Dicts(..) | ExprKind::Method { .. } => {
                let w = if matches!(want, CostWant::Exact(None)) {
                    self.wrapper_cost(e)
                } else {
                    0
                };
                finish(None, w, want)
            }
            ExprKind::App { .. } => self.eval_app(e, want, env),
            ExprKind::Neg(num, inner) => {
                let gt = GoType::Scalar(Native::of_num(*num));
                let (_, c) = self.eval_expr(inner, CostWant::Exact(Some(&gt)), env);
                finish(Some(gt), c, want)
            }
            ExprKind::Not(inner) => {
                let b = GoType::Scalar(Native::Bool);
                let (_, c) = self.eval_expr(inner, CostWant::Exact(Some(&b)), env);
                finish(Some(b), c, want)
            }
            ExprKind::Unwrap(inner) => {
                let (it, c) = self.eval_any(inner, env);
                let actual = match it {
                    Some(GoType::Opt(r)) => r.payload_go_type(),
                    _ => None,
                };
                finish(actual, c, want)
            }
            ExprKind::Binary(op, lhs, rhs) => self.eval_binary(*op, lhs, rhs, want, env),
            ExprKind::Record(fields) => self.eval_record(e, fields, want, env),
            ExprKind::Update(base, fields) => self.eval_update(e, base, fields, want, env),
            ExprKind::RecordOverlay(lhs, rhs) => {
                let (_, c1) = self.eval_any(lhs, env);
                let (_, c2) = self.eval_any(rhs, env);
                let gt =
                    RecordShape::of(self.lang, &self.decls, e.ty.as_deref()).map(GoType::Record);
                finish(gt, c1 + c2, want)
            }
            ExprKind::Field(rec, label) => self.eval_field(rec, &label.label, want, env),
            ExprKind::Tuple(items) => {
                if !matches!(want, CostWant::Exact(None))
                    && let Some(shape) = TupleShape::of(self.lang, &self.decls, e.ty.as_deref())
                    && shape.fields.len() == items.len()
                {
                    let cost: u32 = items
                        .iter()
                        .enumerate()
                        .map(|(i, it)| {
                            let ft = shape.field_go_type(i);
                            self.eval_expr(it, CostWant::Exact(ft.as_ref()), env).1
                        })
                        .sum();
                    return finish(Some(GoType::Tuple(shape)), cost, want);
                }
                let cost: u32 = items
                    .iter()
                    .map(|it| self.eval_expr(it, CostWant::Exact(None), env).1)
                    .sum();
                finish(None, cost, want)
            }
            ExprKind::List(items) => {
                if !matches!(want, CostWant::Exact(None))
                    && let Some(GoType::List(elem)) = self.go_type_of(e.ty.as_deref())
                {
                    let cost: u32 = items
                        .iter()
                        .map(|it| self.eval_expr(it, CostWant::Exact(Some(&elem)), env).1)
                        .sum();
                    return finish(Some(GoType::List(elem)), cost, want);
                }
                let cost: u32 = items
                    .iter()
                    .map(|it| self.eval_expr(it, CostWant::Exact(None), env).1)
                    .sum();
                finish(None, cost, want)
            }
            ExprKind::Lambda { params, body } => self.eval_lambda(params, body, want, env),
            ExprKind::Block(stmts, result) => self.eval_block(stmts, result, want, env),
            ExprKind::If(cond, then_br, else_br) => {
                self.eval_if(e, cond, then_br, else_br, want, env)
            }
            ExprKind::Match(scrut, arms) => self.eval_match(e, scrut, arms, want, env),
            _ => {
                let mut cost = 0;
                e.each_child(&mut |c| cost += self.eval_expr(c, CostWant::Exact(None), env).1);
                finish(None, cost, want)
            }
        }
    }

    fn eval_app(
        &self,
        e: &Expr,
        want: CostWant<'_>,
        env: &mut TypeEnv<'_, '_>,
    ) -> (Option<GoType>, u32) {
        let mut head = e;
        let mut piped = None;
        if let ExprKind::App {
            func,
            arg,
            arg_first: true,
            ..
        } = &e.kind
        {
            head = func;
            piped = Some(&**arg);
        }
        let (head, mut args) = head.spine();
        if let Some(p) = piped
            && let ExprKind::App { stage, .. } = &e.kind
        {
            args.push((p, *stage));
        }

        if let ExprKind::Con(c) = &head.kind {
            return self.eval_con_app(e, c, &args, want, env);
        }
        if let Some(sm) = resolve_scalar_method_head(head, self.lang)
            && args.len() == sm.arity()
        {
            let sg = GoType::Scalar(sm.scalar());
            let cost: u32 = args
                .iter()
                .map(|(a, _)| self.eval_expr(a, CostWant::Exact(Some(&sg)), env).1)
                .sum();
            return finish(Some(sm.result()), cost, want);
        }
        if let Some((module, name, dicts)) = head_global(head)
            && let Some(sig) = self.funcs.get(&(module.to_owned(), name.to_owned()))
            && sig.dicts == dicts
            && sig.params > 0
            && args.len() >= sig.params
        {
            let (ty, mut cost) = self.eval_direct_call(sig, &args, want, env);
            if module == "Option"
                && matches!(name, "is_some" | "is_none" | "with_default" | "or_else")
                && args.len() == sig.params
                && let Some((opt_arg, _)) = args.last()
                && let Some(repr) = self.opt_repr_of(opt_arg.ty.as_deref())
                && self.eval_any(opt_arg, env).0.is_none()
            {
                cost += unbox_cost(&GoType::Opt(repr));
            }
            return (ty, cost);
        }
        let (_, ch) = self.eval_expr(head, CostWant::Exact(None), env);
        let ca: u32 = args
            .iter()
            .map(|(a, _)| self.eval_expr(a, CostWant::Exact(None), env).1)
            .sum();
        finish(None, ch + ca, want)
    }

    fn eval_con_app(
        &self,
        e: &Expr,
        c: &Constructor,
        args: &[(&Expr, Stage)],
        want: CostWant<'_>,
        env: &mut TypeEnv<'_, '_>,
    ) -> (Option<GoType>, u32) {
        if self.opt_con(c) == Some(OptCon::Some) && args.len() == 1 {
            if !matches!(want, CostWant::Exact(None))
                && let Some(r) = self.opt_repr_of(e.ty.as_deref())
            {
                let payload_ty = r.payload_go_type();
                let (_, c0) = self.eval_expr(args[0].0, CostWant::Exact(payload_ty.as_ref()), env);
                return finish(Some(GoType::Opt(r)), c0, want);
            }
            let (_, c0) = self.eval_expr(args[0].0, CostWant::Exact(None), env);
            return finish(None, c0, want);
        }
        if c.arity == args.len()
            && !matches!(want, CostWant::Exact(None))
            && let Some((shape, vi)) = self.adt_shape_of(c, e.ty.as_deref())
        {
            let cost: u32 = args
                .iter()
                .enumerate()
                .map(|(i, (a, _))| {
                    let ft = shape.field_go_type(vi, i);
                    self.eval_expr(a, CostWant::Exact(ft.as_ref()), env).1
                })
                .sum();
            return finish(Some(GoType::Adt(shape)), cost, want);
        }
        let cost: u32 = args
            .iter()
            .map(|(a, _)| self.eval_expr(a, CostWant::Exact(None), env).1)
            .sum();
        finish(None, cost, want)
    }

    fn eval_direct_call(
        &self,
        sig: &FuncSig,
        args: &[(&Expr, Stage)],
        want: CostWant<'_>,
        env: &mut TypeEnv<'_, '_>,
    ) -> (Option<GoType>, u32) {
        let mut cost = 0;
        for (i, (arg, _)) in args[..sig.params].iter().enumerate() {
            cost += self
                .eval_expr(arg, CostWant::Exact(sig.types.param(i)), env)
                .1;
        }
        if args.len() == sig.params {
            return finish(sig.types.result().cloned(), cost, want);
        }
        cost += coerce_cost(sig.types.result(), None);
        for (extra, _) in &args[sig.params..] {
            cost += self.eval_expr(extra, CostWant::Exact(None), env).1;
        }
        finish(None, cost, want)
    }
}
