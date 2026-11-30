//! `for`: a strict `[for …]` runs its loops at once and appends the
//! elements to a list; a lazy one is a `flickrt.Seq` whose function runs
//! the same loops on each iteration and yields the elements, stopping when
//! the consumer does.

use std::{iter, mem};

use flick_pretty::docvec;

use super::Gen;
use super::decide::ArmOut;
use super::go_type::unfold_head;
use super::layout::{Code, StmtItem, block, call, if_else, single, statement};
use flick_ir::{Expr, ExprKind, IrType, Lang, Lit, Pat};

/// Where the elements of the `for` being emitted go.
#[derive(Clone, Copy)]
pub(super) enum Collector<'a> {
    /// Appended to the list in this variable.
    List(&'a str),
    /// Yielded; with a fused limit, its variable and the count's.
    Yield(Option<(Code<'a>, &'a str)>),
}

impl<'a> Gen<'a> {
    /// The list a strict `for` with the clauses `body` builds.
    pub(super) fn strict(&mut self, body: &Expr) -> Code<'a> {
        let a = self.a;
        let out = self.temp();
        let saved = self.collector.replace(Collector::List(out));
        match &body.kind {
            // one element for each of a list: room for all of them at once
            ExprKind::Each {
                pat,
                source,
                body: element,
                stop: None,
                ..
            } if matches!(element.kind, ExprKind::Yield(_)) && self.is_list(source) => {
                let s = self.expr(source);
                let s = self.spill(s);
                let len = call(a, "len", [call(a, "flickrt.List", [s.doc])]);
                self.emit(docvec![a, out, " := make([]flickrt.Value, 0, ", len, ")"]);
                self.emit_guard(out);
                self.each(pat, s, true, element, None);
            }
            _ => {
                self.emit(docvec![a, out, " := []flickrt.Value{}"]);
                self.emit_guard(out);
                self.discard(body);
            }
        }
        self.collector = saved;
        self.code(out)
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
            self.returns.take(),
        );
        let (mut stmts, ()) = self.block(|g| g.discard(body));
        (
            self.collector,
            self.tail,
            self.generator,
            self.fiber,
            self.context,
            self.returns,
        ) = saved;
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

    /// The loop of an `Each` over the evaluated source `s`, a `List` when
    /// `list`: a list is a slice, which a loop ranges over without a call
    /// per element.
    fn each(&mut self, pat: &Pat, s: Code<'a>, list: bool, body: &Expr, stop: Option<&Expr>) {
        let a = self.a;
        let wild = matches!(pat, Pat::Wild | Pat::Lit(Lit::Unit));
        let var = if wild { "" } else { self.temp() };
        let (inner, ()) = self.block(|g| {
            match pat {
                Pat::Wild | Pat::Lit(Lit::Unit) => g.discard(body),
                Pat::Bind(name) => {
                    g.bind(name, g.code(var));
                    g.discard(body);
                }
                _ => g.arm(a.text(var), None, pat, None, body, Self::discard),
            }
            if let Some(stop) = stop {
                let stop = g.expr_bool(stop).doc;
                g.emit(docvec![a, "if ", stop, " ", single(a, "break")]);
            }
        });
        let body = if wild {
            block(a, inner)
        } else {
            block(a, iter::once(StmtItem::Guard(var)).chain(inner))
        };
        let loop_ = match (list, wild) {
            (true, true) => {
                let range = call(a, "flickrt.List", [s.doc]);
                docvec![a, "for range ", range, " ", body]
            }
            (true, false) => {
                let range = call(a, "flickrt.List", [s.doc]);
                docvec![a, "for _, ", var, " := range ", range, " ", body]
            }
            (false, true) => {
                let range = call(a, "flickrt.Iter", [self.context(), s.doc]);
                docvec![a, "for range ", range, " ", body]
            }
            (false, false) => {
                let range = call(a, "flickrt.Iter", [self.context(), s.doc]);
                docvec![a, "for ", var, " := range ", range, " ", body]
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

    /// Discards a compiled Go expression in statement position without `_ = `
    /// when `code` is atomic or a valid Go call statement.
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

    /// Emits `e` solely for its side effects in statement / comprehension position.
    pub(super) fn discard(&mut self, e: &Expr) {
        let a = self.a;
        match &e.kind {
            ExprKind::Each {
                pat,
                source,
                body,
                stop,
                ..
            } => {
                let s = self.expr(source);
                let s = if stop.is_some() { self.spill(s) } else { s };
                self.each(pat, s, self.is_list(source), body, stop.as_deref());
            }
            ExprKind::Yield(value) => {
                let v = self.expr(value);
                match self.collector.expect("a yield is inside a `for`") {
                    Collector::List(out) => {
                        let append = call(a, "append", [a.text(out), v.doc]);
                        self.emit(docvec![a, out, " = ", append]);
                    }
                    Collector::Yield(limit) => {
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
                let (then_stmts, ()) = self.block(|g| g.discard(then));
                let (other_stmts, ()) = self.block(|g| g.discard(other));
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
                let s = self.expr_typed(scrutinee);
                let s = self.spill_typed(s);
                self.arms(s.code.doc, s.ty.as_ref(), arms, &ArmOut::Discard);
            }
            ExprKind::Block(stmts, result) => {
                self.emit_block_stmts(stmts, result);
                self.discard(result);
            }
            ExprKind::Ignore(inner) => self.discard(inner),
            ExprKind::Loop { .. } | ExprKind::ControlLoop { .. } => {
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
