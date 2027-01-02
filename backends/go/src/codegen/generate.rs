//! `for`: a strict `[for …]` runs its loops at once and populates a typed
//! slice `[]T` (or `[]flickrt.Value` when erased); a lazy one is a
//! `flickrt.Seq` whose function runs the same loops on each iteration and
//! yields the elements, stopping when the consumer does.

use std::{iter, mem};

use flick_ir::{Expr, ExprKind, IrType, Lang, Lit, Pat, TypeRef};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::decide::ArmOut;
use super::go_type::{GoType, Typed, Want, unfold_head};
use super::layout::{Code, StmtItem, block, call, if_else, single, statement};

/// Where the elements of the `for` being emitted go.
#[derive(Clone)]
pub(super) enum Collector<'a> {
    /// Appended to the slice in this variable (`Some(elem)` for `[]T`, `None` for `[]flickrt.Value`).
    List(&'a str, Option<GoType>),
    /// Assigned directly by index (`out[idx] = val`) into a pre-sized slice.
    Indexed(&'a str, &'a str, Option<GoType>),
    /// Yielded; with a fused limit, its variable and the count's.
    Yield(Option<(Code<'a>, &'a str)>),
}

impl<'a> Gen<'a> {
    /// The typed or erased slice a strict `for` with the clauses `body` builds.
    pub(super) fn strict_typed(&mut self, e: &Expr, body: &Expr, want: Want<'_>) -> Typed<'a> {
        let a = self.a;
        let out_elem = match want {
            Want::Value | Want::Exact(_) => match want {
                Want::Exact(GoType::List(el)) => Some((**el).clone()),
                _ => None,
            },
            Want::Any => self.list_elem_of(e.ty.as_deref()),
        };
        if let Some(ref el) = out_elem {
            self.register_go_type(el);
        }
        let slice_ty = match &out_elem {
            Some(el) => a.alloc_str(&format!("[]{}", el.go_type())),
            None => "[]flickrt.Value",
        };
        let out = self.temp();
        match &body.kind {
            ExprKind::Each {
                pat,
                binder_types,
                source,
                body: element,
                stop: None,
            } if matches!(element.kind, ExprKind::Yield(_))
                && self.is_list(source)
                && self.match_string_chars(source).is_none() =>
            {
                let s = self.expr_typed(source);
                let s = self.spill_typed(s);
                let range_doc = list_range_doc(a, &s);
                let len = call(a, "len", [range_doc]);
                if is_irrefutable_pat(pat) && !matches!(pat, Pat::Wild | Pat::Lit(Lit::Unit)) {
                    let idx = self.temp();
                    self.emit(docvec![a, out, " := make(", slice_ty, ", ", len, ")"]);
                    self.emit_guard(out);
                    let saved =
                        self.collector
                            .replace(Collector::Indexed(out, idx, out_elem.clone()));
                    self.each_typed(pat, binder_types, &s, Some(idx), true, element, None);
                    self.collector = saved;
                } else {
                    self.emit(docvec![a, out, " := make(", slice_ty, ", 0, ", len, ")"]);
                    self.emit_guard(out);
                    let saved = self
                        .collector
                        .replace(Collector::List(out, out_elem.clone()));
                    self.each_typed(pat, binder_types, &s, None, true, element, None);
                    self.collector = saved;
                }
            }
            _ => {
                self.emit(docvec![a, out, " := ", slice_ty, "{}"]);
                self.emit_guard(out);
                let saved = self
                    .collector
                    .replace(Collector::List(out, out_elem.clone()));
                self.discard(body);
                self.collector = saved;
            }
        }
        Typed {
            code: self.code(out),
            ty: out_elem.map(|el| GoType::List(Box::new(el))),
        }
    }

    /// The Seq a lazy `for` with the clauses `body` makes; a fused limit is
    /// computed now, and counted on each iteration.
    pub(super) fn lazy(&mut self, body: &Expr, limit: Option<&Expr>) -> Code<'a> {
        let a = self.a;
        let limit = limit.map(|l| {
            let n = self.expr(l);
            let n = call(a, "flickrt.Count", [n.doc]).into();
            let n = self.spill(n);
            (n, self.temp())
        });
        let saved = (
            self.collector.replace(Collector::Yield(limit)),
            self.tail.take(),
            mem::replace(&mut self.generator, true),
            self.fiber.take(),
            self.context.replace("fb"),
            self.uses_context.replace(false),
            self.returns.take(),
        );
        let (mut stmts, ()) = self.block(|g| g.discard(body));
        let prev_uses;
        (
            self.collector,
            self.tail,
            self.generator,
            self.fiber,
            self.context,
            prev_uses,
            self.returns,
        ) = saved;
        self.uses_context.set(prev_uses);
        if let Some((n, count)) = limit {
            let none = call(a, "flickrt.CountOf", [n.doc]);
            let start = [
                statement(a, docvec![a, count, " := 0"]).into(),
                statement(a, docvec![a, "if ", none, " <= 0 ", single(a, "return")]).into(),
            ];
            stmts.splice(0..0, start);
        }
        let f = docvec![
            a,
            "func(fb *flickrt.Fiber, yield func(flickrt.Value) bool) ",
            block(a, stmts)
        ];
        call(a, "flickrt.Seq", [f]).into()
    }

    /// The loop of an `Each` over the evaluated source `s`, a `List` when `list`.
    #[allow(clippy::too_many_arguments)]
    fn each_typed(
        &mut self,
        pat: &Pat,
        binder_types: &[(String, flick_ir::TypeRef)],
        s: &Typed<'a>,
        idx_var: Option<&'a str>,
        list: bool,
        body: &Expr,
        stop: Option<&Expr>,
    ) {
        let a = self.a;
        let wild = matches!(pat, Pat::Wild | Pat::Lit(Lit::Unit));
        let var = if wild { "" } else { self.temp() };
        let src_elem = match &s.ty {
            Some(GoType::List(el)) => Some((**el).clone()),
            _ => None,
        };
        let saved_types = self.go_types.clone();
        let saved_funcs = self.local_funcs.clone();
        let (inner, ()) = self.block(|g| {
            match pat {
                Pat::Wild | Pat::Lit(Lit::Unit) => g.discard(body),
                Pat::Bind(name) => {
                    let (bound_doc, bound_ty) = if src_elem.is_none() {
                        g.unbox_pattern_binder(name, a.text(var), binder_types, |g| {
                            g.expr_uses_as_typed_list(name, body, stop)
                        })
                    } else {
                        (a.text(var), src_elem.clone())
                    };
                    g.bind_typed(name, bound_doc.into(), bound_ty);
                    g.discard(body);
                }
                _ => g.arm(
                    a.text(var),
                    src_elem,
                    pat,
                    binder_types,
                    None,
                    body,
                    Self::discard,
                ),
            }
            if let Some(stop) = stop {
                let stop = g.expr_bool(stop).doc;
                g.emit(docvec![a, "if ", stop, " ", single(a, "break")]);
            }
        });
        self.go_types = saved_types;
        self.local_funcs = saved_funcs;
        let body_doc = if wild {
            block(a, inner)
        } else {
            block(a, iter::once(StmtItem::Guard(var)).chain(inner))
        };
        let loop_ = match (list, idx_var, wild) {
            (true, Some(idx), true) => {
                let range = list_range_doc(a, s);
                docvec![a, "for ", idx, " := range ", range, " ", body_doc]
            }
            (true, Some(idx), false) => {
                let range = list_range_doc(a, s);
                docvec![
                    a,
                    "for ",
                    idx,
                    ", ",
                    var,
                    " := range ",
                    range,
                    " ",
                    body_doc
                ]
            }
            (true, None, true) => {
                let range = list_range_doc(a, s);
                docvec![a, "for range ", range, " ", body_doc]
            }
            (true, None, false) => {
                let range = list_range_doc(a, s);
                docvec![a, "for _, ", var, " := range ", range, " ", body_doc]
            }
            (false, _, true) => {
                let range = call(a, "flickrt.Iter", [self.context(), s.code.doc]);
                docvec![a, "for range ", range, " ", body_doc]
            }
            (false, _, false) => {
                let range = call(a, "flickrt.Iter", [self.context(), s.code.doc]);
                docvec![a, "for ", var, " := range ", range, " ", body_doc]
            }
        };
        if let Some(stop) = stop {
            let stop = self.expr_bool(stop).doc;
            self.emit(docvec![
                a,
                "if !",
                stop,
                " ",
                block(a, [statement(a, loop_)])
            ]);
        } else {
            self.emit(loop_);
        }
    }

    /// Whether `e` is known to be a `List`, by its type.
    fn is_list(&self, e: &Expr) -> bool {
        let Some(ty) = e.ty.as_deref() else {
            return false;
        };
        if let Some(decls) = self.decls
            && let Ok(unfolded) = unfold_head(decls, ty)
        {
            return matches!(
                &*unfolded,
                IrType::Named { module, name, .. } if self.input.lang.is(Lang::List, module, name)
            );
        }
        matches!(
            ty,
            IrType::Named { module, name, .. } if self.input.lang.is(Lang::List, module, name)
        )
    }

    pub(super) fn discard_code(&mut self, code: Code<'a>) {
        if code.atomic {
            return;
        }
        if code.call_stmt {
            self.emit(code);
        } else {
            self.emit(docvec![self.a, "_ = ", code]);
        }
    }

    fn discard_each(
        &mut self,
        pat: &Pat,
        binder_types: &[(String, TypeRef)],
        source: &Expr,
        body: &Expr,
        stop: Option<&Expr>,
    ) {
        if let Some(s_expr) = self.match_string_chars(source) {
            self.each_chars(pat, s_expr, body, stop);
        } else if self.is_list(source) {
            let s = self.expr_typed(source);
            let s = if stop.is_some() {
                self.spill_typed(s)
            } else {
                s
            };
            self.each_typed(pat, binder_types, &s, None, true, body, stop);
        } else {
            let s = self.expr(source);
            let s = if stop.is_some() { self.spill(s) } else { s };
            let wrapped = Typed { code: s, ty: None };
            self.each_typed(pat, binder_types, &wrapped, None, false, body, stop);
        }
    }

    pub(super) fn discard(&mut self, e: &Expr) {
        let a = self.a;
        match &e.kind {
            ExprKind::Each {
                pat,
                binder_types,
                source,
                body,
                stop,
            } => self.discard_each(pat, binder_types, source, body, stop.as_deref()),
            ExprKind::Yield(value) => {
                match self.collector.clone().expect("a yield is inside a `for`") {
                    Collector::Indexed(out, idx, elem_ty) => {
                        let v = self.expr_into(value, elem_ty.as_ref());
                        self.emit(docvec![a, out, "[", idx, "] = ", v.doc]);
                    }
                    Collector::List(out, elem_ty) => {
                        let v = self.expr_into(value, elem_ty.as_ref());
                        let append = call(a, "append", [a.text(out), v.doc]);
                        self.emit(docvec![a, out, " = ", append]);
                    }
                    Collector::Yield(limit) => {
                        let v = self.expr(value);
                        let go = call(a, "yield", [v.doc]);
                        self.emit(docvec![a, "if !", go, " ", single(a, "return")]);
                        if let Some((n, count)) = limit {
                            let limit = call(a, "flickrt.CountOf", [n.doc]);
                            let test = docvec![a, "if ", count, "++; ", count, " >= ", limit];
                            self.emit(docvec![a, test, " ", single(a, "return")]);
                        }
                    }
                }
            }
            ExprKind::If(cond, then, other) => {
                if is_noop_discard(then) && is_noop_discard(other) {
                    self.discard(cond);
                    return;
                }
                let test = self.expr_bool(cond);
                let saved_funcs = self.local_funcs.clone();
                let (then_stmts, ()) = self.block(|g| g.discard(then));
                self.local_funcs = saved_funcs.clone();
                let (other_stmts, ()) = self.block(|g| g.discard(other));
                self.local_funcs = saved_funcs;
                match (then_stmts.is_empty(), other_stmts.is_empty()) {
                    (true, true) => self.discard_code(test),
                    (false, true) => {
                        self.emit(docvec![a, "if ", test.doc, " ", block(a, then_stmts)]);
                    }
                    (true, false) => {
                        self.emit(docvec![a, "if !", test.doc, " ", block(a, other_stmts)]);
                    }
                    (false, false) => self.emit(if_else(a, test.doc, then_stmts, other_stmts)),
                }
            }
            ExprKind::Match(scrutinee, arms) => {
                if self.optimize_body() && self.try_match_direct_list_get_discard(scrutinee, arms) {
                    return;
                }
                let s = self.expr_typed(scrutinee);
                let s = self.spill_typed(s);
                self.arms(s.code.doc, s.ty.as_ref(), arms, &ArmOut::Discard);
            }
            ExprKind::Block(stmts, result) => {
                self.emit_block_stmts(stmts, result);
                self.discard(result);
            }
            ExprKind::Ignore(inner) => {
                if !self.same_line(inner.span, e.span) {
                    self.line(inner.span);
                }
                self.discard(inner);
            }
            ExprKind::ControlLoop { .. } => self.control_loop_discard(e),
            ExprKind::LoopExit { id, value } => self.emit_direct_loop_exit(id, value.as_deref()),
            ExprKind::Loop { .. } => {
                self.loop_expr(e);
            }
            ExprKind::Unwrap(inner) => {
                self.unwrap(inner);
            }
            ExprKind::Within(owner, inner) => {
                self.discard_within(owner, inner);
            }
            ExprKind::WithOwnerEvidence(owner, inner) => {
                self.discard_with_owner_evidence(owner, inner);
            }
            ExprKind::Lit(_)
            | ExprKind::Local(_)
            | ExprKind::Var(_)
            | ExprKind::Con(_)
            | ExprKind::ServiceTag(_)
            | ExprKind::Label(_) => {}
            _ => {
                let v = self.expr_typed(e).code;
                self.discard_code(v);
            }
        }
    }
}

fn list_range_doc<'a>(a: &'a flick_pretty::DocumentArena<'a>, s: &Typed<'a>) -> Document<'a> {
    match &s.ty {
        Some(GoType::List(_)) => s.code.doc,
        _ => call(a, "flickrt.List", [s.code.doc]),
    }
}

fn is_irrefutable_pat(pat: &Pat) -> bool {
    match pat {
        Pat::Wild | Pat::Lit(Lit::Unit) | Pat::Bind(_) => true,
        Pat::Tuple(items) => items.iter().all(is_irrefutable_pat),
        Pat::Record(fields) => fields.iter().all(|(_, p)| is_irrefutable_pat(p)),
        _ => false,
    }
}

fn is_noop_discard(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(_)
        | ExprKind::Local(_)
        | ExprKind::Var(_)
        | ExprKind::Con(_)
        | ExprKind::ServiceTag(_)
        | ExprKind::Label(_) => true,
        ExprKind::Ignore(inner) => is_noop_discard(inner),
        ExprKind::If(c, t, o) => is_noop_discard(c) && is_noop_discard(t) && is_noop_discard(o),
        ExprKind::Block(stmts, result) => stmts.is_empty() && is_noop_discard(result),
        _ => false,
    }
}
