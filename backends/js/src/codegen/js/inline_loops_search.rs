//! Release-mode inline `for`-loop lowerings for `List.{filter,filter_map,any,all,find}`
//! and fused `Option.all (List.map ...)`, plus loop-body purity and totality checks (#1071).

use flick_ir::{Arith, BinOp, Num};
use flick_pretty::docvec;

use super::call::{pure_call_parts, uncurriable_lambda};
use super::doc::{After, Before, Head, Js, Stmt, call};
use super::{Gen, names};
use crate::ir::{Expr, ExprKind, Lit, Pat, Stmt as IrStmt};

impl<'d> Gen<'_, 'd> {
    pub(super) fn emit_inline_list_filter(&mut self, p: &Expr, xs: &Expr) -> Option<Js<'d>> {
        let (params, body) = uncurriable_lambda(p, 1)?;
        if !can_inline_loop_body(body) {
            return None;
        }
        let a = self.a;
        let src = self.expr(xs);
        let src = self.spill(src);
        let out = self.temp();
        self.buf.push(self.constant(&out, self.leaf("[]")));
        let idx = self.temp();
        let elem_name = match &params[0].pat {
            Pat::Bind(n) => names::ident(n),
            _ => self.temp(),
        };
        let loop_body = self.pure_loop_block(|g| {
            let elem = g.index_expr(src, &idx);
            g.buf.push(g.constant(&elem_name, elem));
            if !matches!(
                &params[0].pat,
                Pat::Bind(_) | Pat::Wild | Pat::Lit(Lit::Unit)
            ) {
                g.destructure(&params[0].pat, &elem_name);
            }
            let keep = g.expr(body);
            let push = docvec![
                a,
                "if (",
                keep.at(a, Before::Delimiter, After::Delimiter),
                ") ",
                a.alloc_str(&out),
                ".push(",
                a.alloc_str(&elem_name),
                ");"
            ];
            g.buf.push(Stmt::new(push, keep.flags));
        });
        self.push_indexed_for_src(&idx, src, &loop_body);
        Some(self.leaf(&out))
    }

    pub(super) fn emit_inline_list_filter_map(&mut self, f: &Expr, xs: &Expr) -> Option<Js<'d>> {
        let (params, body) = uncurriable_lambda(f, 1)?;
        if !can_inline_loop_body(body) {
            return None;
        }
        let a = self.a;
        let src = self.expr(xs);
        let src = self.spill(src);
        let out = self.temp();
        self.buf.push(self.constant(&out, self.leaf("[]")));
        let idx = self.temp();
        let loop_body = self.pure_loop_block(|g| {
            let elem = g.index_expr(src, &idx);
            g.bind_loop_param(&params[0], elem);
            let res = g.expr(body);
            let opt_t = g.subject(res);
            let push = docvec![
                a,
                "if (",
                a.alloc_str(&opt_t),
                "._tag === \"Some\") ",
                a.alloc_str(&out),
                ".push(",
                a.alloc_str(&opt_t),
                ".value);"
            ];
            g.buf.push(Stmt::new(push, 0));
        });
        self.push_indexed_for_src(&idx, src, &loop_body);
        Some(self.leaf(&out))
    }

    pub(super) fn emit_inline_list_any(&mut self, p: &Expr, xs: &Expr) -> Option<Js<'d>> {
        let (params, body) = uncurriable_lambda(p, 1)?;
        if !can_inline_loop_body(body) {
            return None;
        }
        if let Pat::Bind(elem) = &params[0].pat
            && let ExprKind::Binary(op @ (BinOp::Eq | BinOp::Same), lhs, rhs) = &body.kind
            && let Some(target) = match (&lhs.kind, &rhs.kind) {
                (ExprKind::Local(l), _) if l == elem => Some(&**rhs),
                (_, ExprKind::Local(r)) if r == elem => Some(&**lhs),
                _ => None,
            }
            && matches!(
                &target.kind,
                ExprKind::Local(_) | ExprKind::Lit(_) | ExprKind::Global { .. }
            )
            && target.uses(elem) == 0
            && lhs
                .ty
                .as_deref()
                .or(rhs.ty.as_deref())
                .or(params[0].ty.as_deref())
                .is_some_and(|ty| {
                    if *op == BinOp::Same {
                        self.is_identity_eq(ty)
                    } else {
                        self.is_same_value_zero_eq(ty)
                    }
                })
        {
            let src = self.expr(xs);
            let target_js = self.expr(target);
            let includes = self.field(src, "includes");
            return Some(call(self.a, includes, &[target_js]));
        }
        let a = self.a;
        let src = self.expr(xs);
        let src = self.spill(src);
        let found = self.temp();
        self.buf.push(self.variable(&found, self.leaf("false")));
        let idx = self.temp();
        let loop_body = self.pure_loop_block(|g| {
            let elem = g.index_expr(src, &idx);
            g.bind_loop_param(&params[0], elem);
            let keep = g.expr(body);
            let stmt = docvec![
                a,
                "if (",
                keep.at(a, Before::Delimiter, After::Delimiter),
                ") { ",
                a.alloc_str(&found),
                " = true; break; }"
            ];
            g.buf.push(Stmt::new(stmt, keep.flags));
        });
        self.push_indexed_for_src(&idx, src, &loop_body);
        Some(self.leaf(&found))
    }

    pub(super) fn emit_inline_list_all(&mut self, p: &Expr, xs: &Expr) -> Option<Js<'d>> {
        let (params, body) = uncurriable_lambda(p, 1)?;
        if !can_inline_loop_body(body) {
            return None;
        }
        let a = self.a;
        let src = self.expr(xs);
        let src = self.spill(src);
        let ok = self.temp();
        self.buf.push(self.variable(&ok, self.leaf("true")));
        let idx = self.temp();
        let loop_body = self.pure_loop_block(|g| {
            let elem = g.index_expr(src, &idx);
            g.bind_loop_param(&params[0], elem);
            let keep = g.expr(body);
            let stmt = docvec![
                a,
                "if (!(",
                keep.at(a, Before::Delimiter, After::Delimiter),
                ")) { ",
                a.alloc_str(&ok),
                " = false; break; }"
            ];
            g.buf.push(Stmt::new(stmt, keep.flags));
        });
        self.push_indexed_for_src(&idx, src, &loop_body);
        Some(self.leaf(&ok))
    }

    pub(super) fn emit_inline_list_find(&mut self, p: &Expr, xs: &Expr) -> Option<Js<'d>> {
        let a = self.a;
        let opt_tag = match &p.kind {
            ExprKind::Global { module, name, .. }
                if self.is_lang_module(flick_ir::Lang::OptionBind, module) =>
            {
                if name == "is_some" {
                    Some("\"Some\"")
                } else if name == "is_none" {
                    Some("\"None\"")
                } else {
                    None
                }
            }
            _ => None,
        };
        let lambda = if opt_tag.is_none() {
            let (params, body) = uncurriable_lambda(p, 1)?;
            if !can_inline_loop_body(body) {
                return None;
            }
            Some((params, body))
        } else {
            None
        };
        let src = self.expr(xs);
        let src = self.spill(src);
        let len = self.push_len(src);
        let none_ref = self.rt("none");
        let res = self.temp();
        self.buf.push(self.variable(&res, none_ref));
        let idx = self.temp();
        let elem_t = self.temp();
        let loop_body = self.pure_loop_block(|g| {
            let elem = g.index_expr(src, &idx);
            g.buf.push(g.constant(&elem_t, elem));
            let cond = if let Some(tag) = opt_tag {
                Js::code(
                    docvec![a, a.alloc_str(&elem_t), "._tag === ", tag],
                    Head::Other,
                    &[],
                )
            } else {
                let (params, body) = lambda.as_ref().expect("verified lambda");
                g.bind_loop_param(&params[0], g.leaf(&elem_t));
                g.expr(body)
            };
            let stmt = docvec![
                a,
                "if (",
                cond.at(a, Before::Delimiter, After::Delimiter),
                ") { ",
                a.alloc_str(&res),
                " = { _tag: \"Some\", value: ",
                a.alloc_str(&elem_t),
                " }; break; }"
            ];
            g.buf.push(Stmt::new(stmt, cond.flags));
        });
        self.push_indexed_for(&idx, &len, &loop_body);
        Some(self.leaf(&res))
    }

    pub(super) fn emit_fused_option_all_map(&mut self, xs: &Expr) -> Option<Js<'d>> {
        let (head, map_args, _) = pure_call_parts(xs, self.options.lang)?;
        let (ExprKind::Global { module, name, .. }, [f, inner_xs]) =
            (&head.kind, map_args.as_slice())
        else {
            return None;
        };
        if !matches!(module.as_str(), "List.Core" | "List")
            || !matches!(name.as_str(), "map" | "map_pure")
        {
            return None;
        }
        let (params, body) = uncurriable_lambda(f, 1)?;
        if !can_inline_loop_body(body) || !is_total_expr(body) {
            return None;
        }
        let a = self.a;
        let src = self.expr(inner_xs);
        let src = self.spill(src);
        let len = self.push_len(src);
        let out = self.temp();
        let arr = self.js_global("Array");
        self.buf.push(self.constant(
            &out,
            Js::code(
                docvec![a, "new ", a.alloc_str(&arr), "(", a.alloc_str(&len), ")"],
                Head::Ident,
                &[],
            ),
        ));
        let res = self.temp();
        let some_out = Js::code(
            docvec![a, "{ _tag: \"Some\", value: ", a.alloc_str(&out), " }"],
            Head::Brace,
            &[],
        );
        self.buf.push(self.variable(&res, some_out));
        let none_ref = self.rt("none");
        let idx = self.temp();
        let opt_t = self.temp();
        let loop_body = self.pure_loop_block(|g| {
            let elem = g.index_expr(src, &idx);
            g.bind_loop_param(&params[0], elem);
            let mapped = g.expr(body);
            g.buf.push(g.constant(&opt_t, mapped));
            let check = docvec![
                a,
                "if (",
                a.alloc_str(&opt_t),
                "._tag === \"None\") { ",
                a.alloc_str(&res),
                " = ",
                none_ref.at(a, Before::Assign, After::Semicolon),
                "; break; }"
            ];
            g.buf.push(Stmt::new(check, none_ref.flags));
            let store = docvec![
                a,
                a.alloc_str(&out),
                "[",
                a.alloc_str(&idx),
                "] = ",
                a.alloc_str(&opt_t),
                ".value;"
            ];
            g.buf.push(Stmt::new(store, 0));
        });
        self.push_indexed_for(&idx, &len, &loop_body);
        Some(self.leaf(&res))
    }
}

/// Whether `body` can be emitted directly inside a `for` loop without
/// leaking non-local `return`, `break`, `continue`, or effect control flow.
pub(super) fn can_inline_loop_body(body: &Expr) -> bool {
    fn check(e: &Expr, in_loop: bool) -> bool {
        match &e.kind {
            ExprKind::Lambda { .. } | ExprKind::Task(_) | ExprKind::Handle(_) => true,
            ExprKind::Unwrap(_)
            | ExprKind::Perform { .. }
            | ExprKind::Await(_)
            | ExprKind::Within(..)
            | ExprKind::Yield(_) => false,
            ExprKind::LoopExit { .. } => in_loop,
            ExprKind::Loop { .. } | ExprKind::ControlLoop { .. } => {
                let mut ok = true;
                e.each_child(&mut |c| ok &= check(c, true));
                ok
            }
            _ => {
                let mut ok = true;
                e.each_child(&mut |c| ok &= check(c, in_loop));
                ok
            }
        }
    }
    check(body, false)
}

/// Whether `e` cannot throw or perform effects (safe to short-circuit in
/// `Option.all (List.map ...)` without skipping a trap in a later element).
pub(super) fn is_total_expr(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(_)
        | ExprKind::Local(_)
        | ExprKind::Global { .. }
        | ExprKind::Con(_)
        | ExprKind::Label(_)
        | ExprKind::ServiceTag(_)
        | ExprKind::Lambda { .. } => true,
        ExprKind::Tuple(xs) | ExprKind::List(xs) => xs.iter().all(is_total_expr),
        ExprKind::Record(fs) => fs.iter().all(|(_, v)| is_total_expr(v)),
        ExprKind::Field(inner, _) | ExprKind::Not(inner) | ExprKind::Neg(_, inner) => {
            is_total_expr(inner)
        }
        ExprKind::Binary(op, l, r) => {
            let safe_op = !matches!(
                op,
                BinOp::Arith(Arith::Div | Arith::Rem | Arith::Pow, Num::BigInt)
                    | BinOp::Arith(Arith::Div | Arith::Rem, _)
            );
            safe_op && is_total_expr(l) && is_total_expr(r)
        }
        ExprKind::If(c, t, f) => is_total_expr(c) && is_total_expr(t) && is_total_expr(f),
        ExprKind::Match(s, arms) => {
            is_total_expr(s)
                && arms
                    .iter()
                    .all(|a| a.guard.as_ref().is_none_or(is_total_expr) && is_total_expr(&a.body))
        }
        ExprKind::Block(stmts, tail) => {
            stmts.iter().all(|s| match s {
                IrStmt::Let { pat, value, .. } => pat.irrefutable() && is_total_expr(value),
                _ => false,
            }) && is_total_expr(tail)
        }
        ExprKind::App { .. } => {
            let (head, args) = e.pure_spine();
            matches!(head.kind, ExprKind::Con(_)) && args.into_iter().all(is_total_expr)
        }
        _ => false,
    }
}
