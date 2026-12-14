//! Direct Go function variables for local `Stmt::Fun` bindings.
//!
//! Eligible local functions (`dicts.is_empty()` with a `Lambda` body and no
//! effectful intermediate stages) are emitted as direct uncurried Go function
//! variables (`var l_f func(...) ...`) instead of curried `flickrt.Fn` values.
//! Pure local functions whose body never reads the execution fiber omit the
//! leading `*flickrt.Fiber` parameter. Saturated calls emit direct Go calls;
//! partial applications and first-class value uses wrap the variable on demand
//! via `curried(...)`.

use std::mem;

use flick_backend_support::tail::{Callee, Target};
use flick_ir::{Expr, ExprKind, Param, Stmt};
use flick_pretty::{Document, docvec};

use super::closures::{Call, callee_with_fiber, curried, poly};
use super::go_type::{GoType, Typed, Want};
use super::layout::{Code, block, typed_signature_with_fiber};
use super::local_fun_plan::{has_non_tail_local_ref, rec_run_takes_fiber, scan_local_fun_use};
use super::shape::{self, Shape, Types};
use super::{Gen, names};

/// Metadata for an in-scope direct local `Stmt::Fun` Go function variable.
#[derive(Debug, Clone)]
pub(super) struct LocalFunc<'a> {
    pub(super) var: &'a str,
    pub(super) params: usize,
    pub(super) effects: u64,
    pub(super) types: Types,
    pub(super) takes_fiber: bool,
}

impl LocalFunc<'_> {
    pub(super) fn effectful(&self) -> bool {
        self.params > 0 && (self.effects >> (self.params - 1)) & 1 == 1
    }
}

/// Go function type signature for a direct local function variable (`dicts == 0`).
pub(super) fn local_func_go_type(types: &Types, params: usize, takes_fiber: bool) -> String {
    let mut param_tys = Vec::with_capacity(usize::from(takes_fiber) + params);
    if takes_fiber {
        param_tys.push("*flickrt.Fiber".to_owned());
    }
    if !types.nullary {
        for i in 0..params {
            param_tys.push(
                types
                    .param(i)
                    .map_or_else(|| "flickrt.Value".to_owned(), GoType::go_type),
            );
        }
    }
    let ret = types
        .result()
        .map_or_else(|| "flickrt.Value".to_owned(), GoType::go_type);
    format!("func({}) {ret}", param_tys.join(", "))
}

impl<'a> Gen<'a> {
    /// Returns `(params, effects, types)` when a `Stmt::Fun` has concrete
    /// typed parameters or result (used by `list_use.rs`).
    pub(super) fn typed_local_fun_shape(
        &self,
        dicts: &[String],
        value: &Expr,
    ) -> Option<(usize, u64, Types)> {
        self.direct_local_fun_shape(dicts, value, false)
    }

    /// Returns `(params, effects, types)` when a `Stmt::Fun` qualifies for
    /// direct uncurried Go local function emission. When `allow_erased` is
    /// `true`, functions with all-`flickrt.Value` parameters/results also qualify.
    pub(super) fn direct_local_fun_shape(
        &self,
        dicts: &[String],
        value: &Expr,
        allow_erased: bool,
    ) -> Option<(usize, u64, Types)> {
        if !dicts.is_empty() {
            return None;
        }
        let ExprKind::Lambda { params, body } = &value.kind else {
            return None;
        };
        if params.is_empty() || params.len() > 64 {
            return None;
        }
        let decls = self.decls?;
        let Shape::Func {
            params: count,
            effects,
            types,
            ..
        } = shape::function_with_fun(self.input, decls, 0, params, body, self.specialized)
        else {
            return None;
        };
        if (effects & !(1u64 << (count - 1))) != 0 {
            return None;
        }
        if !allow_erased && !types.any() && !types.nullary {
            return None;
        }
        Some((count, effects, types))
    }

    /// Looks up a direct local function callable directly in the current fiber context.
    pub(super) fn local_direct_shape(&self, name: &str) -> Option<LocalFunc<'a>> {
        let lf = self.local_funcs.get(name)?;
        (self.fiber.is_some() || !lf.effectful()).then(|| lf.clone())
    }

    /// Wraps a direct local Go function variable as a first-class curried `flickrt.Value`.
    pub(super) fn local_func_value(&mut self, lf: &LocalFunc<'a>) -> Code<'a> {
        self.register_types(&lf.types);
        self.record_types_conv(&lf.types, 0);
        let nullary = lf.types.nullary;
        curried(
            self.a,
            &callee_with_fiber(self.a, lf.var, 0, lf.types.clone(), lf.takes_fiber),
            Vec::new(),
            lf.params,
            lf.effects,
            nullary,
            &mut || self.temp(),
        )
    }

    /// Evaluates `ExprKind::Local(name)`, wrapping direct local functions on demand.
    pub(super) fn local_expr(&mut self, e: &Expr, name: &str, want: Want<'_>) -> Typed<'a> {
        if let Some(lf) = self.local_funcs.get(name).cloned() {
            if self.specialized
                && !matches!(want, Want::Value)
                && let Some(t) = self.local_fun_typed(e, &lf, want)
            {
                return t;
            }
            return Typed {
                code: self.local_func_value(&lf),
                ty: None,
            };
        }
        match want {
            Want::Value if self.raw_origins.contains_key(name) => Typed {
                code: self.code(self.raw_origins[name]),
                ty: None,
            },
            _ => Typed {
                code: self.code(&names::local(name)),
                ty: self.go_types.get(name).cloned(),
            },
        }
    }

    /// Resolves a direct local function `lf` as an application head, returning
    /// `(make, given, arity, effects, takes_fiber)`.
    pub(super) fn direct_local_app_target(
        &mut self,
        lf: LocalFunc<'a>,
    ) -> (Call<'a>, Vec<Code<'a>>, usize, u64, bool) {
        self.register_types(&lf.types);
        let make = callee_with_fiber(self.a, lf.var, 0, lf.types, lf.takes_fiber);
        (make, Vec::new(), lf.params, lf.effects, lf.takes_fiber)
    }

    /// Emits a contiguous run of `rec: true` `Stmt::Fun` statements, pre-declaring
    /// mutually/non-tail recursive function variables before emitting any body.
    pub(super) fn emit_rec_fun_run(&mut self, run: &[Stmt], rest: &[Stmt], result: Option<&Expr>) {
        if let [
            Stmt::Fun {
                name, dicts, value, ..
            },
        ] = run
            && let Some((params_n, effects, types)) =
                self.direct_local_fun_shape(dicts, value, true)
            && let ExprKind::Lambda { params, body } = &value.kind
            && !has_non_tail_local_ref(name, params_n, params, body)
        {
            self.emit_single_tail_rec_fun(name, value.span, params, body, effects, types);
            return;
        }
        let a = self.a;
        let shapes = self.plan_rec_fun_shapes(run, rest, result);
        let fiber_plans: Vec<Option<(usize, u64)>> = shapes
            .iter()
            .map(|s| s.as_ref().map(|(p, e, _)| (*p, *e)))
            .collect();
        let takes_fiber_vec = rec_run_takes_fiber(self, run, &fiber_plans);

        let mut plans = Vec::with_capacity(run.len());
        for ((stmt, shape), takes_fiber) in run.iter().zip(shapes).zip(takes_fiber_vec) {
            let Stmt::Fun {
                name, dicts, value, ..
            } = stmt
            else {
                unreachable!("rec fun run contains only Stmt::Fun");
            };
            self.go_types.remove(name);
            self.raw_origins.remove(name);
            self.forget_schema_local(name);
            let l = a.alloc_str(&names::local(name));
            if let Some((params, effects, types)) = shape {
                self.register_types(&types);
                let fn_ty = a.alloc_str(&local_func_go_type(&types, params, takes_fiber));
                self.emit(docvec![a, "var ", l, " ", fn_ty]);
                self.emit_guard(l);
                self.local_funcs.insert(
                    name.clone(),
                    LocalFunc {
                        var: l,
                        params,
                        effects,
                        types: types.clone(),
                        takes_fiber,
                    },
                );
                plans.push((Some((l, effects, types, takes_fiber)), None));
            } else if dicts.is_empty()
                && self.specialized
                && let Some(gt @ GoType::Fun(_)) = self.go_type_of(value.ty.as_deref())
            {
                self.local_funcs.remove(name);
                self.register_go_type(&gt);
                let fun_ty = a.alloc_str(&gt.go_type());
                self.emit(docvec![a, "var ", l, " ", fun_ty]);
                self.emit_guard(l);
                self.go_types.insert(name.clone(), gt.clone());
                plans.push((None, Some((l, gt))));
            } else {
                self.local_funcs.remove(name);
                self.emit(docvec![a, "var ", l, " flickrt.Value"]);
                self.emit_guard(l);
                plans.push((None, None));
            }
        }
        for (stmt, (plan, fun_plan)) in run.iter().zip(plans) {
            let Stmt::Fun {
                name, dicts, value, ..
            } = stmt
            else {
                unreachable!("rec fun run contains only Stmt::Fun");
            };
            self.line(value.span);
            if let Some((l, effects, types, takes_fiber)) = plan {
                let ExprKind::Lambda { params, body } = &value.kind else {
                    unreachable!("direct local fun has Lambda body");
                };
                let closure_doc = self.compile_local_closure_fixed_fiber(
                    name,
                    true,
                    params,
                    body,
                    effects,
                    &types,
                    takes_fiber,
                );
                self.emit(docvec![a, l, " = ", closure_doc]);
            } else if let Some((l, gt)) = fun_plan {
                self.emit_typed_fun_assign(name, l, true, value, &gt);
            } else {
                let l = a.alloc_str(&names::local(name));
                self.emit_untyped_fun_assign(name, l, true, dicts, value);
            }
        }
    }

    fn plan_rec_fun_shapes(
        &self,
        run: &[Stmt],
        rest: &[Stmt],
        result: Option<&Expr>,
    ) -> Vec<Option<(usize, u64, Types)>> {
        let rec_bodies: Vec<&Expr> = run
            .iter()
            .filter_map(|s| match s {
                Stmt::Fun { value, .. } => Some(value),
                _ => None,
            })
            .collect();
        run.iter()
            .map(|stmt| {
                let Stmt::Fun {
                    name, dicts, value, ..
                } = stmt
                else {
                    unreachable!("rec fun run contains only Stmt::Fun");
                };
                let arity = match &value.kind {
                    ExprKind::Lambda { params, .. } => params.len(),
                    _ => 0,
                };
                let use_info = scan_local_fun_use(name, arity, &rec_bodies, rest, result);
                let allow_erased = !use_info.escapes || use_info.has_direct_call || arity > 1;
                self.direct_local_fun_shape(dicts, value, allow_erased)
            })
            .collect()
    }

    fn emit_single_tail_rec_fun(
        &mut self,
        name: &str,
        span: flick_ir::Span,
        params: &[Param],
        body: &Expr,
        effects: u64,
        types: Types,
    ) {
        let a = self.a;
        self.line(span);
        self.go_types.remove(name);
        self.raw_origins.remove(name);
        self.forget_schema_local(name);
        self.local_funcs.remove(name);
        self.register_types(&types);
        let (closure_doc, takes_fiber) =
            self.compile_local_closure_auto_fiber(name, true, params, body, effects, &types);
        let l = a.alloc_str(&names::local(name));
        let fn_ty = a.alloc_str(&local_func_go_type(&types, params.len(), takes_fiber));
        self.emit(docvec![a, "var ", l, " ", fn_ty, " = ", closure_doc]);
        self.emit_guard(l);
        self.local_funcs.insert(
            name.to_owned(),
            LocalFunc {
                var: l,
                params: params.len(),
                effects,
                types,
                takes_fiber,
            },
        );
    }

    /// Emits a non-recursive `Stmt::Fun` statement.
    pub(super) fn emit_nonrec_fun(
        &mut self,
        name: &str,
        dicts: &[String],
        value: &Expr,
        rest: &[Stmt],
        result: Option<&Expr>,
    ) {
        let a = self.a;
        let allow_erased = match &value.kind {
            ExprKind::Lambda { params, .. } if !params.is_empty() => {
                let use_info = scan_local_fun_use(name, params.len(), &[], rest, result);
                !use_info.escapes || use_info.has_direct_call
            }
            _ => false,
        };
        if let Some((params_n, effects, types)) =
            self.direct_local_fun_shape(dicts, value, allow_erased)
        {
            let ExprKind::Lambda { params, body } = &value.kind else {
                unreachable!("direct local fun has Lambda body");
            };
            self.register_types(&types);
            let (closure_doc, takes_fiber) =
                self.compile_local_closure_auto_fiber(name, false, params, body, effects, &types);
            let l = a.alloc_str(&names::local(name));
            let fn_ty = a.alloc_str(&local_func_go_type(&types, params_n, takes_fiber));
            self.emit(docvec![a, "var ", l, " ", fn_ty, " = ", closure_doc]);
            self.emit_guard(l);
            self.go_types.remove(name);
            self.raw_origins.remove(name);
            self.forget_schema_local(name);
            self.local_funcs.insert(
                name.to_owned(),
                LocalFunc {
                    var: l,
                    params: params_n,
                    effects,
                    types,
                    takes_fiber,
                },
            );
            return;
        }
        self.go_types.remove(name);
        self.raw_origins.remove(name);
        self.forget_schema_local(name);
        self.local_funcs.remove(name);
        let l = a.alloc_str(&names::local(name));
        if dicts.is_empty()
            && self.specialized
            && let Some(gt @ GoType::Fun(_)) = self.go_type_of(value.ty.as_deref())
        {
            self.register_go_type(&gt);
            let fun_ty = a.alloc_str(&gt.go_type());
            self.emit(docvec![a, "var ", l, " ", fun_ty]);
            self.emit_guard(l);
            self.emit_typed_fun_assign(name, l, false, value, &gt);
            self.go_types.insert(name.to_owned(), gt);
            return;
        }
        self.emit(docvec![a, "var ", l, " flickrt.Value"]);
        self.emit_guard(l);
        self.emit_untyped_fun_assign(name, l, false, dicts, value);
    }

    fn compile_local_closure_auto_fiber(
        &mut self,
        name: &str,
        rec: bool,
        params: &[Param],
        body: &Expr,
        effects: u64,
        types: &Types,
    ) -> (Document<'a>, bool) {
        let a = self.a;
        let effectful = !params.is_empty() && (effects >> (params.len() - 1)) & 1 == 1;
        let saved = (
            mem::replace(&mut self.fiber, effectful.then_some("fb")),
            self.context.replace("fb"),
            self.uses_context.replace(false),
        );
        let target = rec.then(|| Target {
            callee: Callee::Local(name.to_owned()),
            dicts: Vec::new(),
        });
        let (heads, stmts) = self.function_body(params, body, target, types);
        let used_ctx = self.uses_context.get();
        let prev_uses;
        (self.fiber, self.context, prev_uses) = saved;
        self.uses_context.set(prev_uses);
        let takes_fiber = effectful || used_ctx;
        let sig = typed_signature_with_fiber(&heads, 0, types, takes_fiber);
        let ret = self.go_type_name(types.result());
        (
            docvec![a, "func(", sig, ") ", ret, " ", block(a, stmts)],
            takes_fiber,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn compile_local_closure_fixed_fiber(
        &mut self,
        name: &str,
        rec: bool,
        params: &[Param],
        body: &Expr,
        effects: u64,
        types: &Types,
        takes_fiber: bool,
    ) -> Document<'a> {
        let a = self.a;
        let effectful = !params.is_empty() && (effects >> (params.len() - 1)) & 1 == 1;
        let saved = (
            mem::replace(&mut self.fiber, effectful.then_some("fb")),
            mem::replace(&mut self.context, takes_fiber.then_some("fb")),
            self.uses_context.replace(false),
        );
        let target = rec.then(|| Target {
            callee: Callee::Local(name.to_owned()),
            dicts: Vec::new(),
        });
        let (heads, stmts) = self.function_body(params, body, target, types);
        let used_ctx = self.uses_context.get();
        let prev_uses;
        (self.fiber, self.context, prev_uses) = saved;
        self.uses_context.set(prev_uses);
        debug_assert!(
            takes_fiber || !used_ctx,
            "fiber-free local fun `{name}` unexpectedly read execution context"
        );
        let sig = typed_signature_with_fiber(&heads, 0, types, takes_fiber);
        let ret = self.go_type_name(types.result());
        docvec![a, "func(", sig, ") ", ret, " ", block(a, stmts)]
    }

    fn emit_untyped_fun_assign(
        &mut self,
        name: &str,
        l: &'a str,
        rec: bool,
        dicts: &[String],
        value: &Expr,
    ) {
        let a = self.a;
        let mark = self.givens.len();
        let ds = self.bind_givens(dicts);
        let target = rec.then(|| Target {
            callee: Callee::Local(name.to_owned()),
            dicts: dicts.to_vec(),
        });
        let saved = (!ds.is_empty()).then(|| {
            (
                self.tail.take(),
                mem::replace(&mut self.generator, false),
                self.fiber.take(),
                self.context.replace("fb"),
                self.uses_context.replace(false),
                self.returns.take(),
            )
        });
        let (stmts, v) = self.block(|g| match &value.kind {
            ExprKind::Lambda { params, body } => g.lambda(params, body, target),
            _ => g.expr(value),
        });
        if let Some((tail, generator, fiber, context, prev_uses, returns)) = saved {
            self.tail = tail;
            self.generator = generator;
            self.fiber = fiber;
            self.context = context;
            self.uses_context.set(prev_uses);
            self.returns = returns;
        }
        self.givens.truncate(mark);
        if ds.is_empty() {
            self.buf.extend(stmts);
            self.emit(docvec![a, l, " = ", v]);
        } else {
            self.emit(docvec![a, l, " = ", poly(a, &ds, stmts, v)]);
        }
    }
}
