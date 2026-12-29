//! A top-level value that is a known function applied to fewer arguments
//! than it takes, `let count = Option.with_default 0`, as the function it
//! stands for, `let count o = Option.with_default 0 o`. Applying it makes a
//! closure, so evaluating the arguments at each call instead runs nothing
//! more when each is an atom or a function written there. The value then
//! has the parameters a call fills, so it is inlined, given a worker and
//! folded as one written with them.

use std::collections::HashMap;
use std::mem;

use super::atom;
use super::walk::{self, Arity};
use crate::ir::{Expr, ExprKind, IrType, ItemKind, Lit, Module, Param, Pat, Stage};

/// [`values`], with the arities of `module`'s own functions and of the
/// functions `elsewhere` knows, returning the indices of items whose bodies changed.
pub(super) fn module_changed(module: &mut Module, elsewhere: Arity) -> Vec<usize> {
    let own: HashMap<String, usize> = (module.items.iter())
        .filter_map(walk::arity)
        .map(|(n, a)| (n.to_owned(), a))
        .collect();
    let name = module.name.clone();
    let arity = |m: &str, n: &str| {
        if m == name {
            own.get(n).copied()
        } else {
            elsewhere(m, n)
        }
    };
    values(module, &arity)
}

/// Gives each such value of `module` its parameters; indices of items changed.
fn values(module: &mut Module, arity: Arity) -> Vec<usize> {
    let mut changed = Vec::new();
    for (idx, item) in module.items.iter_mut().enumerate() {
        if !item.allows_optimization() {
            continue;
        }
        let ItemKind::Value {
            dicts,
            ty: Some(ty),
            body,
            ..
        } = &mut item.kind
        else {
            continue;
        };
        if !dicts.is_empty() {
            continue;
        }
        let Some(rest) = missing(body, arity) else {
            continue;
        };
        // the parameters the arrows of the value's type give, all pure
        let mut params = Vec::with_capacity(rest);
        let mut result = ty.clone();
        for i in 0..rest {
            let IrType::Fun {
                param,
                stage: Stage::Pure,
                result: next,
            } = &*result
            else {
                break;
            };
            let name = format!("$eta{i}");
            params.push(Param {
                pat: Pat::Bind(name.clone()),
                stage: Stage::Pure,
                ty: Some(param.clone()),
                binder_types: vec![(name, param.clone())],
            });
            result = next.clone();
        }
        if params.len() != rest {
            continue;
        }
        let span = body.span;
        let mut call = mem::replace(body, Expr::new(ExprKind::Lit(Lit::Unit), span));
        let mut remaining = ty.clone();
        for p in &params {
            let (IrType::Fun { result: next, .. }, Pat::Bind(name)) = (&*remaining, &p.pat) else {
                unreachable!("each parameter came from an arrow of the type")
            };
            let next = next.clone();
            let arg = Expr::with_ty(ExprKind::Local(name.clone()), span, p.ty.clone());
            call = Expr::with_ty(
                ExprKind::App {
                    func: Box::new(call),
                    arg: Box::new(arg),
                    stage: Stage::Pure,
                    arg_first: false,
                },
                span,
                Some(next.clone()),
            );
            remaining = next;
        }
        *body = Expr::with_ty(
            ExprKind::Lambda {
                params,
                body: Box::new(call),
            },
            span,
            Some(ty.clone()),
        );
        changed.push(idx);
    }
    changed
}

/// The arguments `body` still needs when it is a known top-level function
/// applied, in pure stages, to atoms and functions written there.
fn missing(body: &Expr, arity: Arity) -> Option<usize> {
    let (head, args) = body.pure_spine();
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    let made = |a: &&Expr| atom(a) || matches!(a.kind, ExprKind::Lambda { .. });
    let taken = arity(module, name)?;
    (!args.is_empty() && args.len() < taken && args.iter().all(made)).then(|| taken - args.len())
}
