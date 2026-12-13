//! Application-site typed-list usage checks for `ListUseCheck`, split from
//! `list_use.rs` to keep each module focused and concise.

use flick_ir::{Constructor, Expr, ExprKind, IrType, Stage};

use super::go_type::{GoType, OptCon, OptPayload, OptRepr, Want};
use super::list_ops::list_op_arity;
use super::list_use::ListUseCheck;
use super::shape::Types;

impl<'g> ListUseCheck<'g, '_> {
    pub(super) fn scan_app(&mut self, e: &'g Expr, repeated: bool, in_tail: bool) -> bool {
        // A direct tail jump writes to `tail.vars[i]` of `tail.types[i]`, not
        // the wrapper function's typed Go signature (e.g. a mutual `rec` group
        // loop keeps every state slot as `flickrt.Value`).
        if in_tail && let Some((args, tail_types)) = self.g.tail_jump_args(e) {
            return args.iter().enumerate().any(|(idx, a)| {
                (self.is_target(a) && matches!(tail_types.get(idx), Some(Some(GoType::List(_)))))
                    || self.scan_expr(a, repeated, false)
            });
        }
        let mut head = e;
        let mut piped: Option<(&Expr, Stage)> = None;
        if let ExprKind::App {
            func,
            arg,
            arg_first: true,
            stage,
        } = &e.kind
        {
            piped = Some((arg.as_ref(), *stage));
            head = func;
        }
        let (head, spine_args) = head.spine();
        let total = spine_args.len() + usize::from(piped.is_some());
        let arg_at = |idx: usize| -> Option<&Expr> {
            spine_args.get(idx).map(|(a, _)| *a).or_else(|| {
                (idx == spine_args.len())
                    .then(|| piped.map(|(a, _)| a))
                    .flatten()
            })
        };
        let all_pure = spine_args.iter().all(|(_, s)| *s == Stage::Pure)
            && piped.is_none_or(|(_, s)| s == Stage::Pure);

        if all_pure
            && let ExprKind::Global { module, name, .. } = &head.kind
            && let Some((from, export)) = self.g.builtin_list_foreign(module, name, 0)
            && list_op_arity(from, export) == Some(total)
        {
            match (from, export) {
                ("flick:rt", "listLength") => {}
                ("flick:rt", "listGet") => {
                    if repeated && arg_at(1).is_some_and(|a| self.is_target(a)) {
                        return true;
                    }
                }
                _ => {
                    if (0..total).any(|idx| arg_at(idx).is_some_and(|a| self.is_target(a))) {
                        return true;
                    }
                }
            }
        }

        if let ExprKind::Dicts(inner, dicts) = &head.kind
            && dicts.len() == 1
            && total >= 1
            && matches!(&inner.kind, ExprKind::Global { module, name, .. } if module == "List.Core" && name == "sort")
            && self.g.input.own_module("List.Core").is_none()
            && arg_at(0).is_some_and(|a| self.is_target(a))
        {
            return true;
        }

        let first_arg = arg_at(0);
        if let Some(m) = self.g.typed_method_head(head, first_arg, None)
            && total >= m.arity()
            && matches!(m.operand_go_type(), GoType::List(_))
            && (0..m.arity()).any(|idx| arg_at(idx).is_some_and(|a| self.is_target(a)))
        {
            return true;
        }

        if let ExprKind::Con(c) = &head.kind
            && self.con_app_takes_list(c, e.ty.as_deref(), total, &arg_at)
        {
            return true;
        }

        if let Some((params, types)) = self.call_head_types(head)
            && total >= params
            && (0..params).any(|idx| {
                arg_at(idx).is_some_and(|a| self.is_target(a))
                    && matches!(types.param(idx), Some(GoType::List(_)))
            })
        {
            return true;
        }

        self.scan_expr(head, repeated, false)
            || spine_args
                .iter()
                .any(|(a, _)| self.scan_expr(a, repeated, false))
            || piped.is_some_and(|(a, _)| self.scan_expr(a, repeated, false))
    }

    fn con_app_takes_list<'b>(
        &self,
        c: &Constructor,
        ty: Option<&IrType>,
        total: usize,
        arg_at: &impl Fn(usize) -> Option<&'b Expr>,
    ) -> bool {
        if self.g.opt_con(c) == Some(OptCon::Some)
            && total == 1
            && arg_at(0).is_some_and(|a| self.is_target(a))
            && matches!(
                self.g.opt_repr_of(ty),
                Some(OptRepr::Flag(OptPayload::List(_)))
            )
        {
            return true;
        }
        c.arity == total
            && self
                .g
                .adt_con_target(c, ty, Want::Any)
                .is_some_and(|(shape, vi)| {
                    (0..c.arity).any(|idx| {
                        arg_at(idx).is_some_and(|a| self.is_target(a))
                            && matches!(shape.field_go_type(vi, idx), Some(GoType::List(_)))
                    })
                })
    }

    fn call_head_types(&self, head: &Expr) -> Option<(usize, Types)> {
        if let ExprKind::Local(name) = &head.kind {
            if let Some((_, params, types)) =
                self.future_funs.iter().rev().find(|(n, _, _)| n == name)
            {
                return (*params > 0).then(|| (*params, types.clone()));
            }
            let lf = self.g.local_funcs.get(name)?;
            return Some((lf.params, lf.types.clone()));
        }
        let (_, types, params) = self.g.typed_head(head)?;
        Some((params, types))
    }
}
