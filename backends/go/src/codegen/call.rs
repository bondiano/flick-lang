//! Functions and calls: a known top-level function applied to all its
//! arguments is a direct Go call; any other application goes through the
//! curried value.

use std::{iter, mem};

use flick_pretty::Document;

use super::Gen;
use super::adt::AdtShape;
use super::apply::DynArg;
use super::closures::{Call, curried};
use super::derive_ops::TypedMethod;
use super::go_type::{GoType, Typed, Want};
use super::layout::{Code, call};
use super::opt_builtin::OptBuiltin;
use super::shape::Types;
use super::typed::TypedHead;
use flick_ir::{Expr, ExprKind, IrType, Stage, operation_arity};

pub(super) struct AppTarget<'a> {
    pub(super) make: Call<'a>,
    pub(super) given: Vec<Code<'a>>,
    pub(super) arity: usize,
    pub(super) effects: u64,
    pub(super) takes_fiber: bool,
    pub(super) adt_con: Option<(AdtShape, usize)>,
    pub(super) typed_con: Option<(&'a str, Vec<Option<GoType>>)>,
    pub(super) scalar_method: Option<super::typed::ScalarMethod>,
    pub(super) typed_method: Option<TypedMethod>,
    pub(super) opt_builtin: Option<OptBuiltin>,
    pub(super) fun_call: Option<(Document<'a>, Types, usize)>,
}

impl<'a> AppTarget<'a> {
    pub(super) fn base(make: Call<'a>, arity: usize) -> Self {
        Self {
            make,
            given: Vec::new(),
            arity,
            effects: 0,
            takes_fiber: true,
            adt_con: None,
            typed_con: None,
            scalar_method: None,
            typed_method: None,
            opt_builtin: None,
            fun_call: None,
        }
    }

    pub(super) fn arg_want(
        &self,
        typed: Option<&TypedHead<'a>>,
        total_args: usize,
        allow_partial: bool,
        index: usize,
    ) -> Option<GoType> {
        if total_args < self.arity && !allow_partial {
            return None;
        }
        if let Some((shape, vi)) = &self.adt_con {
            shape.field_go_type(*vi, index)
        } else if let Some((_, slots)) = &self.typed_con {
            slots.get(index).cloned().flatten()
        } else if let Some(m) = self.scalar_method {
            (index < m.arity()).then_some(GoType::Scalar(m.scalar()))
        } else if let Some(m) = &self.typed_method {
            (index < m.arity()).then(|| m.operand_go_type())
        } else if let Some(ob) = &self.opt_builtin {
            ob.arg_want(index)
        } else if let Some((_, types, params)) = &self.fun_call {
            (index < *params)
                .then(|| types.param(index).cloned())
                .flatten()
        } else if let Some(th) = typed {
            (index < th.params)
                .then(|| th.types.param(index).cloned())
                .flatten()
        } else {
            None
        }
    }
}

struct AppCallCtx<'e, 'w> {
    total_args: usize,
    first_arg: Option<&'e Expr>,
    first_ty: Option<&'e GoType>,
    opt_builtin: Option<OptBuiltin>,
    e_ty: Option<&'e IrType>,
    want: Want<'w>,
}

impl<'a> Gen<'a> {
    fn app_target(&mut self, head: &Expr, ctx: AppCallCtx<'_, '_>) -> AppTarget<'a> {
        if let ExprKind::Con(c) = &head.kind {
            let resolved = self.resolve_con_target(c, ctx.total_args, ctx.e_ty, ctx.want);
            let mut t = AppTarget::base(resolved.make, c.arity);
            t.takes_fiber = false;
            t.adt_con = resolved.adt_con;
            t.typed_con = resolved.typed_con;
            return t;
        }
        if let Some(ob) = ctx.opt_builtin {
            let mut t = AppTarget::base(
                Box::new(|_, _: &[Code<'a>]| unreachable!("full Option builtin call")),
                ob.arity(),
            );
            t.takes_fiber = false;
            t.opt_builtin = Some(ob);
            return t;
        }
        if let ExprKind::Local(name) = &head.kind {
            if let Some(lf) = self.local_direct_shape(name) {
                let (make, given, arity, effects, takes_fiber) = self.direct_local_app_target(lf);
                let mut t = AppTarget::base(make, arity);
                t.given = given;
                t.effects = effects;
                t.takes_fiber = takes_fiber;
                return t;
            }
            return self.fun_expr_target(head, ctx.total_args);
        }
        let (make, given, arity, effects): (Call<'a>, Vec<Code<'a>>, usize, u64) = match &head.kind
        {
            // a constructor of a GADT with the dictionaries its value holds
            ExprKind::Dicts(inner, dicts) if matches!(inner.kind, ExprKind::Con(_)) => {
                let ExprKind::Con(c) = &inner.kind else {
                    unreachable!("a constructor, as the guard tested");
                };
                let carried = dicts.iter().map(|d| self.dict(d).doc).collect();
                (self.construct(c, carried), Vec::new(), c.arity, 0)
            }
            ExprKind::Global { module, name, .. } => {
                if self.specialized && self.direct_shape(module, name, 0).is_none() {
                    return self.fun_expr_target(head, ctx.total_args);
                }
                self.direct(module, name, Vec::new())
            }
            // an operation that runs here once it has its arguments
            ExprKind::Perform {
                effect: service,
                op: name,
                stages,
            } if self.fiber.is_some()
                && stages.iter().any(|&s| s != Stage::Pure)
                && ctx.total_args >= operation_arity(stages) =>
            {
                let arity = operation_arity(stages);
                (self.perform(service, name), Vec::new(), arity, 0)
            }
            ExprKind::Dicts(inner, dicts) if matches!(inner.kind, ExprKind::Global { .. }) => {
                return self.dicts_global_target(head, inner, dicts, &ctx);
            }
            ExprKind::Method { dict, name, .. } => {
                return self.method_app_target(head, dict, name, &ctx);
            }
            _ => return self.fun_expr_target(head, ctx.total_args),
        };
        let mut t = AppTarget::base(make, arity);
        t.given = given;
        t.effects = effects;
        t
    }

    fn dicts_global_target(
        &mut self,
        head: &Expr,
        inner: &Expr,
        dicts: &[flick_ir::Dict],
        ctx: &AppCallCtx<'_, '_>,
    ) -> AppTarget<'a> {
        if let Some(m) = self.scalar_method_head(head)
            && ctx.total_args >= m.arity()
        {
            let mut t = AppTarget::base(
                Box::new(|_, _: &[Code<'a>]| unreachable!("full scalar Ord comparison")),
                m.arity(),
            );
            t.scalar_method = Some(m);
            return t;
        }
        if let Some(m) = self.typed_method_head(head, ctx.first_arg, ctx.first_ty)
            && ctx.total_args >= m.arity()
        {
            let mut t = AppTarget::base(
                Box::new(|_, _: &[Code<'a>]| unreachable!("full typed Ord comparison")),
                m.arity(),
            );
            t.typed_method = Some(m);
            return t;
        }
        let ExprKind::Global { module, name, .. } = &inner.kind else {
            unreachable!("a global, as the guard tested");
        };
        if module == "List.Core"
            && name == "sort"
            && dicts.len() == 1
            && ctx.total_args >= 1
            && self.input.own_module(module).is_none()
            && let Some(make) = self.try_list_sort_call(&dicts[0], ctx.first_arg, ctx.e_ty)
        {
            return AppTarget::base(make, 1);
        }
        if dicts.is_empty() && self.specialized && self.direct_shape(module, name, 0).is_none() {
            return self.fun_expr_target(inner, ctx.total_args);
        }
        let dicts: Vec<Code<'a>> = dicts.iter().map(|d| self.dict(d)).collect();
        let (make, given, arity, effects) = self.direct(module, name, dicts);
        let mut t = AppTarget::base(make, arity);
        t.given = given;
        t.effects = effects;
        t
    }

    fn method_app_target(
        &mut self,
        head: &Expr,
        dict: &flick_ir::Dict,
        name: &str,
        ctx: &AppCallCtx<'_, '_>,
    ) -> AppTarget<'a> {
        if let Some(m) = self.scalar_method_head(head)
            && ctx.total_args >= m.arity()
        {
            let mut t = AppTarget::base(
                Box::new(|_, _: &[Code<'a>]| unreachable!("full scalar method call")),
                m.arity(),
            );
            t.scalar_method = Some(m);
            return t;
        }
        if let Some(m) = self.typed_method_head(head, ctx.first_arg, ctx.first_ty)
            && ctx.total_args >= m.arity()
        {
            let mut t = AppTarget::base(
                Box::new(|_, _: &[Code<'a>]| unreachable!("full typed derived method call")),
                m.arity(),
            );
            t.typed_method = Some(m);
            return t;
        }
        if let Some((module, method_name)) = self.direct_method(dict, name) {
            let dicts = self.context_dicts(dict);
            let (make, given, arity, effects) = self.direct(&module, &method_name, dicts);
            let mut t = AppTarget::base(make, arity);
            t.given = given;
            t.effects = effects;
            return t;
        }
        let f = self.expr(head);
        let f = self.spill(f);
        AppTarget::base(Box::new(move |_, _: &[Code<'a>]| f), 0)
    }

    /// An application, or a constructor: a known function of all its
    /// arguments is called directly; an application of an effectful stage
    /// of any other value runs the task it gives.
    pub(super) fn app_typed(&mut self, e: &Expr, want: Want<'_>) -> Typed<'a> {
        if let Some(early) = self
            .try_opt_con(e, want)
            .or_else(|| self.try_ord_con(e, want))
            .or_else(|| self.try_stream_or_runtime_call(e))
            .or_else(|| self.try_transient_pipeline(e))
        {
            return early;
        }
        let mut head = e;
        let mut first = None;
        let mut piped_expr = None;
        if let ExprKind::App {
            func,
            arg,
            arg_first: true,
            stage,
        } = &e.kind
        {
            if *stage == Stage::Pure
                && let Some(fused) = self.try_fused_piped_chars(e, func, arg)
            {
                return fused;
            }
            let first_want = self.piped_arg_want(func, arg, e.ty.as_deref(), want);
            let v = self.eval(arg, Want::of(first_want.as_ref()));
            first = Some((self.spill_typed(v), *stage));
            piped_expr = Some(arg.as_ref());
            head = func;
        }
        let (head, args) = head.spine();
        if let Some(t) = self
            .try_elide_show_arg(head, &args, first.as_ref(), piped_expr)
            .or_else(|| self.try_transient_fold(e, first.as_ref()))
            .or_else(|| self.try_typed_list_call(e, head, &args, first.as_ref()))
            .or_else(|| self.try_typed_hash_call(e, head, &args, first.as_ref(), piped_expr))
            .or_else(|| self.try_typed_trie_call(e, head, &args, first.as_ref(), piped_expr))
            .or_else(|| self.try_typed_hashring_call(e, head, &args, first.as_ref(), piped_expr))
            .or_else(|| self.try_typed_array_call(e, head, &args, first.as_ref()))
            .or_else(|| self.try_typed_slot_call(head, &args, first.as_ref()))
            .or_else(|| {
                self.expand_loops().then(|| {
                    self.try_specialized_rt_call(head, &args, first.as_ref(), e.ty.as_deref())
                })?
            })
        {
            return t;
        }
        let total_args = args.len() + usize::from(first.is_some());
        let first_arg = args.first().map(|(a, _)| *a);
        let first_ty = first
            .as_ref()
            .filter(|_| args.is_empty())
            .and_then(|(v, _)| v.ty.as_ref());
        let opt_builtin = self.opt_builtin_head(head, total_args, |idx| {
            args.get(idx)
                .map(|(a, _)| *a)
                .or_else(|| (idx == args.len()).then_some(piped_expr?))
        });
        let target = self.app_target(
            head,
            AppCallCtx {
                total_args,
                first_arg,
                first_ty,
                opt_builtin,
                e_ty: e.ty.as_deref(),
                want,
            },
        );
        if first.is_none()
            && args.len() == 2
            && args.iter().all(|(_, s)| *s == Stage::Pure)
            && let Some(ref method) = target.typed_method
            && let Some(res) = self.try_typed_list_lit_method(method, args[0].0, args[1].0)
        {
            return res;
        }
        let typed = self
            .typed_head(head)
            .filter(|th| th.types.any() || th.types.nullary);
        self.app_finish(e, target, typed, &args, first, want)
    }

    fn app_finish(
        &mut self,
        e: &Expr,
        mut target: AppTarget<'a>,
        typed: Option<TypedHead<'a>>,
        args: &[(&Expr, Stage)],
        first: Option<(Typed<'a>, Stage)>,
        want: Want<'_>,
    ) -> Typed<'a> {
        let total_args = args.len() + usize::from(first.is_some());
        let exprs: Vec<&Expr> = args.iter().map(|(arg, _)| *arg).collect();
        let nullary = typed.as_ref().is_some_and(|th| th.types.nullary);
        if total_args < target.arity {
            let partial_repr = (self.specialized && !matches!(want, Want::Value))
                .then(|| self.partial_fun_repr(&target, total_args, e.ty.as_deref(), want))
                .flatten();
            let wants: Vec<Option<GoType>> = if partial_repr.is_some() {
                (0..exprs.len())
                    .map(|i| target.arg_want(typed.as_ref(), total_args, true, i))
                    .collect()
            } else {
                vec![None; exprs.len()]
            };
            let mut values = self.call_arguments(args, &exprs, &wants, nullary, &mut target.given);
            if let Some((first_val, stage)) = first {
                let first_want = partial_repr
                    .is_some()
                    .then(|| target.arg_want(typed.as_ref(), total_args, true, args.len()))
                    .flatten();
                values.push((self.coerce(first_val, first_want.as_ref()), stage));
            }
            if let Some(repr) = partial_repr {
                return self.typed_curried_app(target, typed, &wants, values, &repr, &exprs);
            }
            if let Some(ref th) = typed {
                self.record_types_conv(&th.types, 0);
            }
            return self.curried_app(target, values);
        }
        let sat = target.arity.min(args.len());
        let wants: Vec<Option<GoType>> = (0..sat)
            .map(|i| target.arg_want(typed.as_ref(), total_args, false, i))
            .collect();
        let mut values = self.call_arguments(
            &args[..sat],
            &exprs[..sat],
            &wants,
            nullary,
            &mut target.given,
        );
        let mut first_rem = None;
        if let Some((first_val, stage)) = first {
            if values.len() < target.arity {
                let first_want = target.arg_want(typed.as_ref(), total_args, false, args.len());
                values.push((self.coerce(first_val, first_want.as_ref()), stage));
            } else {
                first_rem = Some((first_val, stage));
            }
        }
        let rem_args = &args[sat..];
        let rem_empty = rem_args.is_empty() && first_rem.is_none();
        let all: Vec<Code<'a>> = mem::take(&mut target.given)
            .into_iter()
            .chain(values.into_iter().map(|(v, _)| v))
            .collect();
        let v = self.dispatch_saturated_call(
            target,
            typed,
            &all,
            &exprs[..sat],
            rem_empty.then_some(e),
        );
        if rem_empty {
            v
        } else if self.specialized {
            self.apply_rest(v, rem_args, first_rem)
        } else {
            let mut rest: Vec<DynArg<'_, 'a>> = rem_args
                .iter()
                .map(|&(arg, stage)| DynArg::Expr(arg, stage))
                .collect();
            if let Some((first_val, stage)) = first_rem {
                rest.push(DynArg::Ready(self.to_value(first_val), stage));
            }
            let fn_val = self.to_value(v);
            Typed {
                code: self.applied_exprs(fn_val, &rest),
                ty: None,
            }
        }
    }

    fn curried_app(&mut self, target: AppTarget<'a>, values: Vec<(Code<'a>, Stage)>) -> Typed<'a> {
        let taken = values.len();
        let given: Vec<Code<'a>> = target
            .given
            .into_iter()
            .chain(values.into_iter().map(|(v, _)| v))
            .map(|v| self.spill(v))
            .collect();
        Typed {
            code: curried(
                self.a,
                &target.make,
                given,
                target.arity - taken,
                target.effects >> taken,
                false,
                &mut || self.temp(),
            ),
            ty: None,
        }
    }

    pub(super) fn dispatch_saturated_call(
        &mut self,
        target: AppTarget<'a>,
        typed: Option<TypedHead<'a>>,
        all: &[Code<'a>],
        exprs: &[&Expr],
        result_expr: Option<&Expr>,
    ) -> Typed<'a> {
        if let Some((shape, vi)) = target.adt_con {
            self.adt_con_call(&shape, vi, all)
        } else if let Some((make, _)) = target.typed_con {
            self.typed_con_call(make, all)
        } else if let Some(method) = target.scalar_method {
            self.dispatch_scalar_method(method, all, exprs, result_expr)
        } else if let Some(method) = target.typed_method {
            self.typed_method_call(&method, all)
        } else if let Some(ob) = target.opt_builtin {
            self.opt_builtin_call(&ob, all)
        } else if let Some((fn_doc, types, _)) = target.fun_call {
            self.register_types(&types);
            let call_args = iter::once(self.context()).chain(all.iter().map(|c| c.doc));
            Typed {
                code: Code::call(call(self.a, fn_doc, call_args)),
                ty: types.result().cloned(),
            }
        } else if let Some(typed) = typed {
            self.typed_call(typed, all, exprs, result_expr)
        } else {
            let fb = if target.takes_fiber {
                self.context_name()
            } else {
                "nil"
            };
            Typed {
                code: (target.make)(fb, all),
                ty: None,
            }
        }
    }

    /// The task `task` run in the fiber in scope (or a fresh local fiber when
    /// a pure function executes a pure-residual runtime op).
    pub(super) fn run(&self, task: Code<'a>) -> Code<'a> {
        let fb = self.fiber_doc();
        Code::call(call(self.a, "flickrt.Run", [fb, task.doc]))
    }
}
