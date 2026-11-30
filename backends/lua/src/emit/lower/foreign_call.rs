//! Code emission for resolved Lua foreign calls ([`HostFn`]).

use flick_ir::{Expr as IrExpr, ExprKind as Ir, ItemKind, Span};

use super::super::ast::{
    Block, Expr, ExprKind, Field, Function, LastKind, Name, Results, StmtKind, UnOp,
};
use super::super::names::KERNEL;
use super::Lowering;
use super::foreign::{HostFn, ResultKind, TargetKind};
use super::foreign_abi::AbiType;
use super::ops::kernel_call;
use crate::reach::is_effect_test;

impl Lowering<'_> {
    /// Builds the callee expression for a non-method target.
    fn target_callee(target: &TargetKind<'_>, span: Span) -> Expr {
        match target {
            TargetKind::Kernel(path) | TargetKind::Global(path) => {
                let mut callee = Expr::name(&Name::new(path[0].to_owned()), span);
                for segment in &path[1..] {
                    callee = callee.field(segment);
                }
                callee
            }
            TargetKind::Module { from, path } => {
                let req = Expr::name(&Name::new("require".to_owned()), span);
                let mut callee = req.call(vec![Expr::str(from, span)]);
                for segment in path {
                    callee = callee.field(segment);
                }
                callee
            }
            TargetKind::Inline(code) => Expr::new(ExprKind::Raw((*code).to_owned()), span),
            TargetKind::Method(_) => unreachable!("method target uses receiver:method"),
        }
    }

    /// Converts one foreign argument at index `i` from Flick to Lua host ABI.
    fn convert_host_arg(&mut self, arg: Expr, i: usize, host: &HostFn<'_>, span: Span) -> Expr {
        let Some(abi) = host.params.get(i) else {
            return arg;
        };
        if host.optional.contains(&i)
            && let AbiType::Option(inner) = abi
        {
            let inner_fn = self.host_out_converter(inner, span);
            let args = match inner_fn {
                Some(f) => vec![arg, f],
                None => vec![arg],
            };
            return kernel_call("to_optional", args, span);
        }
        self.convert_to_host(arg, abi, span)
    }

    /// Builds the raw Lua call expression (with `Results::Any` for host calls).
    fn raw_host_call(&mut self, host: &HostFn<'_>, args: Vec<Expr>, span: Span) -> Expr {
        if let TargetKind::Kernel(_) = &host.target {
            let callee = Self::target_callee(&host.target, span);
            let args = args.into_iter().take(host.arity).collect();
            return Expr::new(ExprKind::Call(Box::new(callee), args, Results::Any), span);
        }
        let mut converted: Vec<Expr> = args
            .into_iter()
            .take(host.arity)
            .enumerate()
            .map(|(i, arg)| self.convert_host_arg(arg, i, host, span))
            .collect();

        if host.variadic {
            return self.variadic_host_call(host, converted, span);
        }
        if let TargetKind::Method(method) = &host.target {
            // Evaluate receiver once and pass as `self` via Lua colon syntax.
            let recv = self.local("recv", converted.remove(0));
            Expr::new(
                ExprKind::Method(
                    Box::new(Expr::name(&recv, span)),
                    (*method).to_owned(),
                    converted,
                    Results::Any,
                ),
                span,
            )
        } else {
            if host.this && !converted.is_empty() {
                let recv = self.local("recv", converted[0].clone());
                converted[0] = Expr::name(&recv, span);
            }
            let callee = Self::target_callee(&host.target, span);
            Expr::new(
                ExprKind::Call(Box::new(callee), converted, Results::Any),
                span,
            )
        }
    }

    fn variadic_host_call(
        &mut self,
        host: &HostFn<'_>,
        mut converted: Vec<Expr>,
        span: Span,
    ) -> Expr {
        let rest_expr = converted.pop().expect("variadic list");
        let rest = self.local("rest", rest_expr);
        let rest_len = Expr::unary(UnOp::Len, Expr::name(&rest, span), span);
        let make_fixed = |items: Vec<Expr>| -> (Expr, usize) {
            let n = items.len();
            let fields = items
                .into_iter()
                .enumerate()
                .map(|(i, e)| Field::Pair(Expr::number(i + 1, span), e))
                .collect();
            (Expr::new(ExprKind::Table(fields), span), n)
        };
        if let TargetKind::Method(method) = &host.target {
            let recv = self.local("recv", converted.remove(0));
            let (fixed, fixed_n) = make_fixed(converted);
            Expr::new(
                ExprKind::Call(
                    Box::new(Expr::name(&Name::new(KERNEL.into()), span).field("method_var")),
                    vec![
                        Expr::name(&recv, span),
                        Expr::str(method, span),
                        fixed,
                        Expr::number(fixed_n, span),
                        Expr::name(&rest, span),
                        rest_len,
                    ],
                    Results::Any,
                ),
                span,
            )
        } else {
            let callee = Self::target_callee(&host.target, span);
            let (fixed, fixed_n) = make_fixed(converted);
            Expr::new(
                ExprKind::Call(
                    Box::new(Expr::name(&Name::new(KERNEL.into()), span).field("call_var")),
                    vec![
                        callee,
                        fixed,
                        Expr::number(fixed_n, span),
                        Expr::name(&rest, span),
                        rest_len,
                    ],
                    Results::Any,
                ),
                span,
            )
        }
    }

    /// Calls `host` with `args`, applying argument and result conversions
    /// (and `K.rt_pcall_catch` when `catch` is present on a sync foreign call).
    fn host_call(&mut self, host: &HostFn<'_>, args: Vec<Expr>, span: Span) -> Expr {
        let Some(err_map_ir) = host.catch else {
            let call = self.raw_host_call(host, args, span);
            return self.convert_host_result(call, &host.result, span);
        };
        let err_map = self.expr(err_map_ir);
        let body = self.function_body(|g| {
            let call = g.raw_host_call(host, args, span);
            let value = g.convert_host_result(call, &host.result, span);
            g.block.end(LastKind::Return(value), span);
        });
        let thunk = Expr::new(
            ExprKind::Function(Box::new(Function {
                params: Vec::new(),
                body,
                span,
            })),
            span,
        );
        kernel_call("rt_pcall_catch", vec![thunk, err_map], span)
    }

    /// Converts the host call (or foreign value read) `expr` according to `result`.
    fn convert_host_result(&mut self, expr: Expr, result: &ResultKind, span: Span) -> Expr {
        match result {
            ResultKind::Kernel => expr,
            ResultKind::Statement => {
                self.push(StmtKind::Call(expr), span);
                Self::unit(span)
            }
            ResultKind::Nullable(inner) => {
                let conv = self.host_in_converter(inner, span);
                let args = match conv {
                    Some(f) => vec![expr, f],
                    None => vec![expr],
                };
                kernel_call("from_nullable", args, span)
            }
            ResultKind::MultiTuple(items) => {
                let packed = self.local(
                    "packed",
                    kernel_call(
                        "pack",
                        vec![Expr::new(ExprKind::Spread(Box::new(expr)), span)],
                        span,
                    ),
                );
                let fields = items
                    .iter()
                    .enumerate()
                    .map(|(i, ty)| {
                        let slot = Expr::name(&packed, span).index(Expr::number(i + 1, span));
                        Field::Item(self.convert_multi_slot(slot, ty, span))
                    })
                    .collect();
                Expr::new(ExprKind::Table(fields), span)
            }
            ResultKind::NilErr { err, ok } => {
                self.correlated_result("from_nil_err", expr, 1, err, ok, span)
            }
            ResultKind::OkErr { err, ok } => {
                self.correlated_result("from_ok_err", expr, 2, err, ok, span)
            }
            ResultKind::Single(abi) => self.convert_from_host(expr, abi, span),
        }
    }

    /// Emits `K.from_nil_err` / `K.from_ok_err` over `K.pack(call)`.
    fn correlated_result(
        &mut self,
        helper: &str,
        call: Expr,
        ok_start: usize,
        err: &AbiType,
        ok: &AbiType,
        span: Span,
    ) -> Expr {
        let packed = self.local(
            "packed",
            kernel_call(
                "pack",
                vec![Expr::new(ExprKind::Spread(Box::new(call)), span)],
                span,
            ),
        );
        let ok_conv = self.packed_ok_converter(ok_start, ok, span);
        let err_conv = self
            .host_in_converter(err, span)
            .unwrap_or_else(|| Expr::new(ExprKind::Nil, span));
        kernel_call(
            helper,
            vec![Expr::name(&packed, span), ok_conv, err_conv],
            span,
        )
    }

    fn packed_ok_converter(&mut self, start: usize, ok: &AbiType, span: Span) -> Expr {
        let p = self.names.fresh("p");
        let body = self.function_body(|g| {
            let value = match ok {
                AbiType::Unit => Self::unit(span),
                AbiType::Tuple(items) => {
                    let fields = items
                        .iter()
                        .enumerate()
                        .map(|(i, ty)| {
                            let slot = Expr::name(&p, span).index(Expr::number(start + i, span));
                            Field::Item(g.convert_multi_slot(slot, ty, span))
                        })
                        .collect();
                    Expr::new(ExprKind::Table(fields), span)
                }
                other => {
                    let slot = Expr::name(&p, span).index(Expr::number(start, span));
                    g.convert_multi_slot(slot, other, span)
                }
            };
            g.block.end(LastKind::Return(value), span);
        });
        Expr::new(
            ExprKind::Function(Box::new(Function {
                params: vec![p],
                body,
                span,
            })),
            span,
        )
    }

    /// `f a b` of a foreign function given all its arguments: the host's
    /// function called at once.
    pub(super) fn host_application(&mut self, e: &IrExpr) -> Option<Expr> {
        let mut args = Vec::new();
        let mut head = e;
        while let Ir::App {
            func,
            arg,
            arg_first: false,
            ..
        } = &head.kind
        {
            args.push(&**arg);
            head = func;
        }
        let (head, dicts) = match &head.kind {
            Ir::Dicts(inner, dicts) => (&**inner, dicts.as_slice()),
            _ => (head, &[][..]),
        };
        let Ir::Global { module, name, .. } = &head.kind else {
            return None;
        };
        let item = self.items.get(&(module.as_str(), name.as_str())).copied();
        let Some(ItemKind::Foreign(f)) = item else {
            return None;
        };
        let host = self.host_function(module, f).ok()?;
        if host.taken == 0 || args.len() != host.taken || dicts.len() != host.dicts {
            return None;
        }
        args.reverse();
        let mut values: Vec<Expr> = dicts.iter().map(|d| self.dict(d, e.span)).collect();
        if is_effect_test(f) {
            values.extend(self.ordered(&args[..1]));
        } else {
            values.extend(self.ordered(&args));
        }
        Some(self.host_call(&host, values, e.span))
    }

    /// A foreign function or value as a module definition.
    pub(super) fn host_value(&mut self, host: &HostFn<'_>, span: Span) -> Expr {
        if host.taken == 0 {
            let value = Self::target_callee(&host.target, span);
            return self.convert_host_result(value, &host.result, span);
        }
        let dicts: Vec<Name> = (0..host.dicts).map(|_| self.names.fresh("dict")).collect();
        let params: Vec<Name> = (0..host.taken).map(|_| self.names.fresh("x")).collect();
        let args = (dicts.iter().chain(&params))
            .map(|p| Expr::name(p, span))
            .collect();
        let body = self.function_body(|g| {
            let value = g.host_call(host, args, span);
            g.block.end(LastKind::Return(value), span);
        });
        let mut f = Function {
            params: vec![params[params.len() - 1].clone()],
            body,
            span,
        };
        for param in params[..params.len() - 1].iter().rev() {
            let mut outer = Block::default();
            outer.end(
                LastKind::Return(Expr::new(ExprKind::Function(Box::new(f)), span)),
                span,
            );
            f = Function {
                params: vec![param.clone()],
                body: outer,
                span,
            };
        }
        if !dicts.is_empty() {
            let mut outer = Block::default();
            outer.end(
                LastKind::Return(Expr::new(ExprKind::Function(Box::new(f)), span)),
                span,
            );
            f = Function {
                params: dicts,
                body: outer,
                span,
            };
        }
        Expr::new(ExprKind::Function(Box::new(f)), span)
    }
}
