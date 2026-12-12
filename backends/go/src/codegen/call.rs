//! Functions and calls: a known top-level function applied to all its
//! arguments is a direct Go call; any other application goes through the
//! curried value.

use std::{iter, mem};

use super::adt::AdtShape;
use super::closures::{Call, at_once, callee, curried, quiet, returning};
use super::derive_ops::TypedMethod;
use super::go_type::{GoType, Typed, Want};
use super::layout::{Code, call, closure};
use super::opt_builtin::OptBuiltin;
use super::shape::Types;
use super::{Gen, Shape, names};
use flick_ir::{Expr, ExprKind, IrType, Stage, operation_arity};

impl<'a> Gen<'a> {
    pub(super) fn global_typed(&mut self, module: &str, name: &str) -> Typed<'a> {
        self.reads(module);
        match self.shape_of(module, name) {
            Shape::Var(ty) => {
                if let Some(ref gt) = ty {
                    self.register_go_type(gt);
                }
                Typed {
                    code: self.code(&names::var(module, name)),
                    ty,
                }
            }
            Shape::Func { .. } => Typed {
                code: self.global_value(module, name, Vec::new()),
                ty: None,
            },
        }
    }

    /// A top-level value of `module` with `dicts` given: a function of
    /// parameters becomes a curried value.
    pub(super) fn global_value(
        &mut self,
        module: &str,
        name: &str,
        dicts: Vec<Code<'a>>,
    ) -> Code<'a> {
        let a = self.a;
        self.reads(module);
        let shape = self.shape_of(module, name);
        match shape {
            Shape::Var(None) => self.code(&names::var(module, name)),
            Shape::Var(Some(gt)) => {
                self.register_go_type(&gt);
                self.record_boundary_conv(super::list_conv::ListConvDirection::Box, &gt);
                let v = self.code(&names::var(module, name));
                Code::from(gt.box_if_needed(a, v.doc))
            }
            Shape::Func {
                dicts: n,
                params,
                effects,
                types,
            } if dicts.len() == n => {
                self.register_types(&types);
                let f = names::func(module, name);
                // a function of values is a value as it is; one that takes
                // or gives a Go type is wrapped in one that converts them
                let nullary = types.nullary;
                let plain = n == 0 && effects == 0 && !types.any();
                let direct_eff = n == 0 && !nullary && !types.any();
                match params {
                    0 => Code::call(call(
                        a,
                        f,
                        iter::once(self.context()).chain(dicts.into_iter().map(|d| d.doc)),
                    )),
                    1 if plain && nullary => {
                        call(a, "flickrt.Curry0", [a.text(a.alloc_str(&f))]).into()
                    }
                    1 if plain => self.code(&f),
                    1 if direct_eff && effects == 0b01 => {
                        call(a, "flickrt.DirectOp1", [a.text(a.alloc_str(&f))]).into()
                    }
                    2 if direct_eff && effects == 0b10 => {
                        call(a, "flickrt.DirectOp2", [a.text(a.alloc_str(&f))]).into()
                    }
                    // the Go function itself is the value: nothing wraps it
                    2 | 3 if plain => call(
                        a,
                        at_once(params, 0).expect("two or three"),
                        [a.text(a.alloc_str(&f))],
                    )
                    .into(),
                    _ => {
                        self.record_types_conv(&types, 0);
                        curried(
                            a,
                            &callee(a, &f, n, types),
                            dicts,
                            params,
                            effects,
                            nullary,
                            &mut || self.temp(),
                        )
                    }
                }
            }
            // a constrained value passed on before its dictionaries
            Shape::Func {
                dicts: n,
                params,
                effects,
                types,
            } => {
                self.register_types(&types);
                let given: Vec<Code<'a>> = (0..n).map(|i| self.code(&format!("ds[{i}]"))).collect();
                let f = names::func(module, name);
                let inner = if params == 0 {
                    call(
                        a,
                        f,
                        iter::once(a.text("fb")).chain(given.into_iter().map(|d| d.doc)),
                    )
                } else {
                    self.record_types_conv(&types, 0);
                    let nullary = types.nullary;
                    curried(
                        a,
                        &callee(a, &f, n, types),
                        given,
                        params,
                        effects,
                        nullary,
                        &mut || self.temp(),
                    )
                    .doc
                };
                let f = closure(
                    a,
                    "func(fb *flickrt.Fiber, ds ...flickrt.Value) flickrt.Value",
                    returning(a, inner),
                );
                call(a, "flickrt.Poly", [f]).into()
            }
        }
    }
}

struct AppTarget<'a> {
    make: Call<'a>,
    given: Vec<Code<'a>>,
    arity: usize,
    effects: u64,
    adt_con: Option<(AdtShape, usize)>,
    typed_con: Option<(&'a str, Vec<Option<GoType>>)>,
    scalar_method: Option<super::typed::ScalarMethod>,
    typed_method: Option<TypedMethod>,
    opt_builtin: Option<OptBuiltin>,
}

impl<'a> AppTarget<'a> {
    fn base(make: Call<'a>, arity: usize) -> Self {
        Self {
            make,
            given: Vec::new(),
            arity,
            effects: 0,
            adt_con: None,
            typed_con: None,
            scalar_method: None,
            typed_method: None,
            opt_builtin: None,
        }
    }

    fn arg_want(
        &self,
        typed: Option<&(&'a str, Types, usize)>,
        total_args: usize,
        index: usize,
    ) -> Option<GoType> {
        if total_args < self.arity {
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
        } else if let Some((_, types, params)) = typed {
            (index < *params)
                .then(|| types.param(index).cloned())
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
            t.adt_con = resolved.adt_con;
            t.typed_con = resolved.typed_con;
            return t;
        }
        if let Some(ob) = ctx.opt_builtin {
            let mut t = AppTarget::base(
                Box::new(|_, _: &[Code<'a>]| unreachable!("full Option builtin call")),
                ob.arity(),
            );
            t.opt_builtin = Some(ob);
            return t;
        }
        let mut scalar_method = None;
        let mut typed_method = None;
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
            ExprKind::Global { module, name, .. } => self.direct(module, name, Vec::new()),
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
                if let Some(m) = self.scalar_method_head(head)
                    && ctx.total_args >= m.arity()
                {
                    scalar_method = Some(m);
                    (
                        Box::new(|_, _: &[Code<'a>]| unreachable!("full scalar Ord comparison")),
                        Vec::new(),
                        m.arity(),
                        0,
                    )
                } else if let Some(m) = self.typed_method_head(head, ctx.first_arg, ctx.first_ty)
                    && ctx.total_args >= m.arity()
                {
                    let arity = m.arity();
                    typed_method = Some(m);
                    (
                        Box::new(|_, _: &[Code<'a>]| unreachable!("full typed Ord comparison")),
                        Vec::new(),
                        arity,
                        0,
                    )
                } else {
                    let ExprKind::Global { module, name, .. } = &inner.kind else {
                        unreachable!("a global, as the guard tested");
                    };
                    if module == "List.Core"
                        && name == "sort"
                        && dicts.len() == 1
                        && ctx.total_args >= 1
                        && self.input.own_module(module).is_none()
                        && let Some(make) =
                            self.try_list_sort_call(&dicts[0], ctx.first_arg, ctx.e_ty)
                    {
                        return AppTarget::base(make, 1);
                    }
                    let dicts: Vec<Code<'a>> = dicts.iter().map(|d| self.dict(d)).collect();
                    self.direct(module, name, dicts)
                }
            }
            ExprKind::Local(name) => self.local_app_target(name),
            ExprKind::Method { dict, name, .. } => {
                return self.method_app_target(head, dict, name, &ctx);
            }
            _ => {
                let f = self.expr(head);
                let f = self.spill(f);
                (Box::new(move |_, _: &[Code<'a>]| f), Vec::new(), 0, 0)
            }
        };
        let mut t = AppTarget::base(make, arity);
        t.given = given;
        t.effects = effects;
        t.scalar_method = scalar_method;
        t.typed_method = typed_method;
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
        if let Some(opt) = self.try_opt_con(e, want) {
            return opt;
        }
        if let Some(ord) = self.try_ord_con(e, want) {
            return ord;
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
            let first_want = self.piped_arg_want(func, arg, e.ty.as_deref(), want);
            let v = self.eval(arg, Want::of(first_want.as_ref()));
            first = Some((self.spill_typed(v), *stage));
            piped_expr = Some(arg.as_ref());
            head = func;
        }
        let (head, args) = head.spine();
        if let Some(typed_list) = self.try_typed_list_call(e, head, &args, first.as_ref()) {
            return typed_list;
        }
        if self.specialized
            && let Some(spec) =
                self.try_specialized_rt_call(head, &args, first.as_ref(), e.ty.as_deref())
        {
            return spec;
        }
        let total_args = args.len() + usize::from(first.is_some());
        let first_arg = args.first().map(|(a, _)| *a);
        let first_ty = if args.is_empty() {
            first.as_ref().and_then(|(v, _)| v.ty.as_ref())
        } else {
            None
        };
        let opt_builtin = self.opt_builtin_head(head, total_args, |idx| {
            args.get(idx)
                .map(|(a, _)| *a)
                .or_else(|| (idx == args.len()).then_some(piped_expr?))
        });
        let mut target = self.app_target(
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
        let typed = self
            .typed_head(head)
            .filter(|(_, types, _)| types.any() || types.nullary);
        let exprs: Vec<&Expr> = args.iter().map(|(arg, _)| *arg).collect();
        let wants: Vec<Option<GoType>> = (0..exprs.len())
            .map(|i| target.arg_want(typed.as_ref(), total_args, i))
            .collect();
        let nullary = typed.as_ref().is_some_and(|(_, types, _)| types.nullary);
        let mut values = self.call_arguments(&args, &exprs, &wants, nullary, &mut target.given);
        let mut quiet: Vec<bool> = exprs.iter().map(|e| quiet(e)).collect();
        quiet.extend(first.iter().map(|_| true));
        if let Some((first_val, stage)) = first {
            let first_want = target.arg_want(typed.as_ref(), total_args, args.len());
            values.push((self.coerce(first_val, first_want.as_ref()), stage));
        }
        if values.len() < target.arity {
            if let Some((_, ref types, _)) = typed {
                self.record_types_conv(types, 0);
            }
            return self.curried_app(target, values);
        }
        let rest = values.split_off(target.arity);
        let quiet = quiet.split_off(target.arity.min(quiet.len()));
        let all: Vec<Code<'a>> = mem::take(&mut target.given)
            .into_iter()
            .chain(values.into_iter().map(|(v, _)| v))
            .collect();
        let v = self.dispatch_saturated_call(target, typed, &all, &exprs, e);
        if rest.is_empty() {
            v
        } else {
            let fn_val = self.to_value(v);
            Typed {
                code: self.applied(fn_val, rest, quiet),
                ty: None,
            }
        }
    }

    /// A computed Unit still runs before its nullary callee. A piped
    /// argument has already been evaluated and spilled by the caller.
    fn call_arguments(
        &mut self,
        args: &[(&Expr, Stage)],
        exprs: &[&Expr],
        wants: &[Option<GoType>],
        nullary: bool,
        given: &mut [Code<'a>],
    ) -> Vec<(Code<'a>, Stage)> {
        let mut values = Vec::with_capacity(args.len());
        let start = if nullary && let Some((arg, stage)) = args.first() {
            for dict in given {
                *dict = self.spill(*dict);
            }
            self.discard(arg);
            values.push((self.code("flickrt.Unit"), *stage));
            1
        } else {
            0
        };
        values.extend(
            self.ordered_into(&exprs[start..], &wants[start..])
                .into_iter()
                .zip(args[start..].iter().map(|(_, stage)| *stage)),
        );
        values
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

    fn dispatch_saturated_call(
        &mut self,
        target: AppTarget<'a>,
        typed: Option<(&'a str, Types, usize)>,
        all: &[Code<'a>],
        exprs: &[&Expr],
        e: &Expr,
    ) -> Typed<'a> {
        if let Some((shape, vi)) = target.adt_con {
            self.adt_con_call(&shape, vi, all)
        } else if let Some((make, _)) = target.typed_con {
            self.typed_con_call(make, all)
        } else if let Some(method) = target.scalar_method {
            self.scalar_method_call(method, all)
        } else if let Some(method) = target.typed_method {
            self.typed_method_call(&method, all)
        } else if let Some(ob) = target.opt_builtin {
            self.opt_builtin_call(&ob, all)
        } else if let Some(typed) = typed {
            self.typed_call(typed, all, exprs, e)
        } else {
            Typed {
                code: (target.make)(self.context.unwrap_or("nil"), all),
                ty: None,
            }
        }
    }

    /// The task `task` run in the fiber in scope.
    pub(super) fn run(&self, task: Code<'a>) -> Code<'a> {
        let fb = self.fiber.expect("effects run where a fiber is in scope");
        Code::call(call(self.a, "flickrt.Run", [self.a.text(fb), task.doc]))
    }
}
