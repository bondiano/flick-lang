//! Per-function local scalar `Ref` unboxing on the Go release backend (`#1041`).
//!
//! When a `let r = Ref.make init` binding of type `Ref Int` / `Ref Int64` /
//! `Ref Float` / `Ref Bool` never escapes its declaring block, never crosses a
//! closure, task, or concurrency boundary, and is accessed solely via `Ref.get`
//! and `Ref.set` (including inside synchronously fused `Stream` stages), it is
//! lowered to a plain typed Go local variable with zero heap allocation and
//! zero atomic operations.

use flick_ir::{Arm, Expr, ExprKind, Pat, Stage, Stmt};
use flick_pretty::docvec;

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, Typed};
use super::layout::Code;
use super::names;
use super::stream_fuse::{
    StreamBinaryCb, StreamSink, StreamSource, StreamStageKind, StreamUnaryCb, peel_call,
};

type RefCallArgs<'e> = Vec<(&'e Expr, Stage, bool)>;

impl<'a> Gen<'a> {
    /// Attempts to lower `let name = Ref.make init` to a plain unboxed Go local
    /// variable when `name` is provably local, synchronous, and scalar.
    pub(super) fn try_bind_scalar_ref(
        &mut self,
        name: &str,
        value: &Expr,
        rest: &[Stmt],
        result: &Expr,
    ) -> bool {
        if !self.optimize_body() {
            return false;
        }
        let Some((init_expr, native)) = self.match_scalar_ref_make(value) else {
            return false;
        };
        if !self.can_scalarize_ref_in_block(name, rest, result) {
            return false;
        }
        let gt = GoType::Scalar(native);
        self.register_go_type(&gt);
        let init_doc = self.expr_into(init_expr, Some(&gt));
        let l = self.a.alloc_str(&names::local(name));
        let go_ty = self.go_type_name(Some(&gt));
        self.emit(docvec![self.a, "var ", l, " ", go_ty, " = ", init_doc]);
        self.emit_guard(l);
        self.raw_origins.remove(name);
        self.forget_schema_local(name);
        self.local_funcs.remove(name);
        self.go_types.remove(name);
        self.scalar_refs.insert(name.to_owned(), native);
        true
    }

    /// Handles `Ref.get` / `Ref.set` directly on an unboxed local scalar `Ref`.
    pub(super) fn try_scalar_local_ref_op(
        &mut self,
        export: &str,
        args: &[(&Expr, Stage, bool)],
    ) -> Option<Typed<'a>> {
        match (export, args) {
            ("refGet", [(cell_expr, _, _)]) => {
                let ExprKind::Local(n) = &cell_expr.kind else {
                    return None;
                };
                let native = *self.scalar_refs.get(n)?;
                // Non-atomic read so `ordered_into` spills before later writes.
                let l = self.a.alloc_str(&names::local(n));
                Some(Typed {
                    code: Code::from(self.a.text(l)),
                    ty: Some(GoType::Scalar(native)),
                })
            }
            ("refSet", [(cell_expr, Stage::Pure, _), (val_expr, _, _)]) => {
                let ExprKind::Local(n) = &cell_expr.kind else {
                    return None;
                };
                let native = *self.scalar_refs.get(n)?;
                let gt = GoType::Scalar(native);
                let val_doc = self.expr_into(val_expr, Some(&gt));
                let l = self.a.alloc_str(&names::local(n));
                self.emit(docvec![self.a, l, " = ", val_doc]);
                Some(Typed {
                    code: self.unit(),
                    ty: None,
                })
            }
            _ => None,
        }
    }

    fn match_scalar_ref_make<'e>(&self, expr: &'e Expr) -> Option<(&'e Expr, Native)> {
        let (head, args) = peel_call(expr);
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        if module != "Ref" || self.input.own_module("Ref").is_some() {
            return None;
        }
        let (_, export) = self.foreign_module_export("Ref", name, 0)?;
        if export != "refMake" {
            return None;
        }
        let [(init_expr, _, _)] = args.as_slice() else {
            return None;
        };
        let native = self.ref_elem_scalar(expr.ty.as_deref())?;
        Some((init_expr, native))
    }

    fn match_ref_op<'e>(&self, expr: &'e Expr) -> Option<(&'a str, RefCallArgs<'e>)> {
        let (head, args) = peel_call(expr);
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        if module != "Ref" || self.input.own_module("Ref").is_some() {
            return None;
        }
        let (_, export) = self.foreign_module_export("Ref", name, 0)?;
        Some((export, args))
    }

    fn can_scalarize_ref_in_block(&self, name: &str, rest: &[Stmt], result: &Expr) -> bool {
        let mut reads = 0usize;
        if !self.check_ref_stmts(name, rest, Some(result), &mut reads) {
            return false;
        }
        reads > 0
    }

    fn check_ref_stmts(
        &self,
        name: &str,
        stmts: &[Stmt],
        result: Option<&Expr>,
        reads: &mut usize,
    ) -> bool {
        for stmt in stmts {
            match stmt {
                Stmt::Let { pat, value, .. } => {
                    if !self.check_ref_expr(name, value, reads) {
                        return false;
                    }
                    if pat_binds_name(pat, name) {
                        return true;
                    }
                }
                Stmt::Var { name: n, value, .. } => {
                    if !self.check_ref_expr(name, value, reads) {
                        return false;
                    }
                    if n == name {
                        return true;
                    }
                }
                Stmt::Assign(lhs, value) => {
                    if lhs == name || !self.check_ref_expr(name, value, reads) {
                        return false;
                    }
                }
                Stmt::Fun {
                    name: n,
                    rec,
                    value,
                    ..
                } => {
                    if *rec && n == name {
                        return true;
                    }
                    if expr_mentions_name(value, name) {
                        return false;
                    }
                    if n == name {
                        return true;
                    }
                }
                Stmt::Expr(e) => {
                    if !self.check_ref_expr(name, e, reads) {
                        return false;
                    }
                }
            }
        }
        result.is_none_or(|r| self.check_ref_expr(name, r, reads))
    }

    fn check_ref_expr(&self, name: &str, e: &Expr, reads: &mut usize) -> bool {
        if let Some((export, args)) = self.match_ref_op(e) {
            match (export, args.as_slice()) {
                ("refGet", [(cell, _, _)]) if matches!(&cell.kind, ExprKind::Local(n) if n == name) =>
                {
                    *reads += 1;
                    return true;
                }
                ("refSet", [(cell, Stage::Pure, _), (val, _, _)]) if matches!(&cell.kind, ExprKind::Local(n) if n == name) =>
                {
                    return self.check_ref_expr(name, val, reads);
                }
                _ => {}
            }
        }
        if let Some(pipe) = self.match_stream_pipeline(e) {
            return self.check_ref_stream_pipeline(name, &pipe, reads);
        }
        match &e.kind {
            ExprKind::Local(n) | ExprKind::Var(n) => n != name,
            ExprKind::Lit(_)
            | ExprKind::Global { .. }
            | ExprKind::Method { .. }
            | ExprKind::Con(_)
            | ExprKind::Perform { .. }
            | ExprKind::ServiceTag(_)
            | ExprKind::Label(_)
            | ExprKind::ReadOwnerEvidence => true,
            ExprKind::Block(stmts, res) => self.check_ref_stmts(name, stmts, Some(res), reads),
            ExprKind::If(c, t, f) => {
                self.check_ref_expr(name, c, reads)
                    && self.check_ref_expr(name, t, reads)
                    && self.check_ref_expr(name, f, reads)
            }
            ExprKind::Match(scrut, arms) => {
                self.check_ref_expr(name, scrut, reads)
                    && arms.iter().all(|arm| {
                        if pat_binds_name(&arm.pat, name) {
                            true
                        } else {
                            arm.guard
                                .as_ref()
                                .is_none_or(|g| self.check_ref_expr(name, g, reads))
                                && self.check_ref_expr(name, &arm.body, reads)
                        }
                    })
            }
            ExprKind::App { func, arg, .. } => {
                self.check_ref_expr(name, func, reads) && self.check_ref_expr(name, arg, reads)
            }
            ExprKind::Dicts(inner, _)
            | ExprKind::Not(inner)
            | ExprKind::Unwrap(inner)
            | ExprKind::Neg(_, inner)
            | ExprKind::Ignore(inner)
            | ExprKind::Await(inner)
            | ExprKind::Field(inner, _) => self.check_ref_expr(name, inner, reads),
            ExprKind::Within(owner, inner) => {
                owner != name && self.check_ref_expr(name, inner, reads)
            }
            ExprKind::WithOwnerEvidence(a, b)
            | ExprKind::RecordOverlay(a, b)
            | ExprKind::Binary(_, a, b)
            | ExprKind::Loop {
                condition: a,
                body: b,
            } => self.check_ref_expr(name, a, reads) && self.check_ref_expr(name, b, reads),
            ExprKind::ControlLoop {
                condition, body, ..
            } => {
                condition
                    .as_ref()
                    .is_none_or(|c| self.check_ref_expr(name, c, reads))
                    && self.check_ref_expr(name, body, reads)
            }
            ExprKind::LoopExit { value, .. } => value
                .as_ref()
                .is_none_or(|v| self.check_ref_expr(name, v, reads)),
            ExprKind::Tuple(xs) | ExprKind::List(xs) => {
                xs.iter().all(|x| self.check_ref_expr(name, x, reads))
            }
            ExprKind::Record(fields) => fields
                .iter()
                .all(|(_, v)| self.check_ref_expr(name, v, reads)),
            ExprKind::Update(base, fields) => {
                self.check_ref_expr(name, base, reads)
                    && fields
                        .iter()
                        .all(|(_, v)| self.check_ref_expr(name, v, reads))
            }
            ExprKind::Lambda { .. }
            | ExprKind::Task(_)
            | ExprKind::Abstract(_, _)
            | ExprKind::Generate { .. }
            | ExprKind::Each { .. }
            | ExprKind::Yield(_)
            | ExprKind::Dictionary(_)
            | ExprKind::Handle(_)
            | ExprKind::Lift(_, _)
            | ExprKind::Storage(_) => !expr_mentions_name(e, name),
        }
    }

    fn check_ref_stream_pipeline(
        &self,
        name: &str,
        pipe: &super::stream_fuse::StreamPipeline<'_>,
        reads: &mut usize,
    ) -> bool {
        let src_ok = match &pipe.source {
            StreamSource::Range { lo, hi, .. } => {
                self.check_ref_expr(name, lo, reads) && self.check_ref_expr(name, hi, reads)
            }
            StreamSource::FromList { xs, .. } => self.check_ref_expr(name, xs, reads),
            StreamSource::FromQueue { q, .. } => self.check_ref_expr(name, q, reads),
        };
        if !src_ok {
            return false;
        }
        for stage in &pipe.stages {
            let ok = match &stage.kind {
                StreamStageKind::Map { cb, .. }
                | StreamStageKind::Filter { cb }
                | StreamStageKind::MapEffect { cb, .. } => match cb {
                    StreamUnaryCb::Lambda(param, body) => {
                        pat_binds_name(&param.pat, name) || self.check_ref_expr(name, body, reads)
                    }
                    StreamUnaryCb::Direct(_)
                    | StreamUnaryCb::Scalar(_)
                    | StreamUnaryCb::Derived(_) => true,
                },
                StreamStageKind::Take { count } | StreamStageKind::Drop { count } => {
                    self.check_ref_expr(name, count, reads)
                }
            };
            if !ok {
                return false;
            }
        }
        match &pipe.sink {
            StreamSink::Fold { init, cb, .. } => {
                self.check_ref_expr(name, init, reads)
                    && match cb {
                        StreamBinaryCb::Lambda(p0, p1, body) => {
                            pat_binds_name(&p0.pat, name)
                                || pat_binds_name(&p1.pat, name)
                                || self.check_ref_expr(name, body, reads)
                        }
                        StreamBinaryCb::Direct(_)
                        | StreamBinaryCb::Scalar(_)
                        | StreamBinaryCb::Derived(_) => true,
                    }
            }
            StreamSink::Collect { .. }
            | StreamSink::Drain
            | StreamSink::Sum
            | StreamSink::Count => true,
        }
    }
}

pub(super) fn pat_binds_name(pat: &Pat, target: &str) -> bool {
    let mut binders = Vec::new();
    pat.binders(&mut binders);
    binders.contains(&target)
}

fn arms_mention_name(arms: &[Arm], target: &str) -> bool {
    arms.iter().any(|arm| {
        !pat_binds_name(&arm.pat, target)
            && (arm
                .guard
                .as_ref()
                .is_some_and(|g| expr_mentions_name(g, target))
                || expr_mentions_name(&arm.body, target))
    })
}

pub(super) fn expr_mentions_name(e: &Expr, target: &str) -> bool {
    match &e.kind {
        ExprKind::Local(n) | ExprKind::Var(n) => n == target,
        ExprKind::Within(owner, inner) => owner == target || expr_mentions_name(inner, target),
        ExprKind::Lit(_)
        | ExprKind::Global { .. }
        | ExprKind::Method { .. }
        | ExprKind::Con(_)
        | ExprKind::Perform { .. }
        | ExprKind::ServiceTag(_)
        | ExprKind::Label(_)
        | ExprKind::ReadOwnerEvidence => false,
        ExprKind::Block(stmts, res) => stmts_mention_name(stmts, Some(res), target),
        ExprKind::If(c, t, f) => {
            expr_mentions_name(c, target)
                || expr_mentions_name(t, target)
                || expr_mentions_name(f, target)
        }
        ExprKind::Match(scrut, arms) => {
            expr_mentions_name(scrut, target) || arms_mention_name(arms, target)
        }
        ExprKind::Lambda { params, body } => {
            !params.iter().any(|p| pat_binds_name(&p.pat, target))
                && expr_mentions_name(body, target)
        }
        ExprKind::App { func, arg, .. }
        | ExprKind::WithOwnerEvidence(func, arg)
        | ExprKind::RecordOverlay(func, arg)
        | ExprKind::Binary(_, func, arg)
        | ExprKind::Loop {
            condition: func,
            body: arg,
        } => expr_mentions_name(func, target) || expr_mentions_name(arg, target),
        ExprKind::Dicts(inner, _)
        | ExprKind::Abstract(_, inner)
        | ExprKind::Not(inner)
        | ExprKind::Unwrap(inner)
        | ExprKind::Neg(_, inner)
        | ExprKind::Ignore(inner)
        | ExprKind::Await(inner)
        | ExprKind::Task(inner)
        | ExprKind::Yield(inner)
        | ExprKind::Field(inner, _)
        | ExprKind::Lift(inner, _) => expr_mentions_name(inner, target),
        ExprKind::Generate { body, limit, .. }
        | ExprKind::ControlLoop {
            condition: limit,
            body,
            ..
        } => {
            expr_mentions_name(body, target)
                || limit
                    .as_ref()
                    .is_some_and(|l| expr_mentions_name(l, target))
        }
        ExprKind::Each {
            stop,
            pat,
            source,
            body,
            ..
        } => {
            stop.as_ref().is_some_and(|s| expr_mentions_name(s, target))
                || expr_mentions_name(source, target)
                || (!pat_binds_name(pat, target) && expr_mentions_name(body, target))
        }
        ExprKind::LoopExit { value, .. } => value
            .as_ref()
            .is_some_and(|v| expr_mentions_name(v, target)),
        ExprKind::Tuple(xs) | ExprKind::List(xs) => {
            xs.iter().any(|x| expr_mentions_name(x, target))
        }
        ExprKind::Record(fields) | ExprKind::Dictionary(fields) => {
            fields.iter().any(|(_, v)| expr_mentions_name(v, target))
        }
        ExprKind::Update(base, fields) => {
            expr_mentions_name(base, target)
                || fields.iter().any(|(_, v)| expr_mentions_name(v, target))
        }
        ExprKind::Handle(h) => {
            expr_mentions_name(&h.body, target)
                || h.ret
                    .as_ref()
                    .is_some_and(|r| expr_mentions_name(r, target))
                || arms_mention_name(&h.errors, target)
                || h.effects.iter().any(|ef| {
                    ef.operations
                        .iter()
                        .any(|op| expr_mentions_name(&op.function, target))
                })
        }
        ExprKind::Storage(_) => true,
    }
}

fn stmts_mention_name(stmts: &[Stmt], result: Option<&Expr>, target: &str) -> bool {
    for stmt in stmts {
        match stmt {
            Stmt::Let { pat, value, .. } => {
                if expr_mentions_name(value, target) {
                    return true;
                }
                if pat_binds_name(pat, target) {
                    return false;
                }
            }
            Stmt::Var { name, value, .. } => {
                if expr_mentions_name(value, target) {
                    return true;
                }
                if name == target {
                    return false;
                }
            }
            Stmt::Assign(lhs, value) => {
                if lhs == target || expr_mentions_name(value, target) {
                    return true;
                }
            }
            Stmt::Fun {
                name, rec, value, ..
            } => {
                if *rec && name == target {
                    return false;
                }
                if expr_mentions_name(value, target) {
                    return true;
                }
                if name == target {
                    return false;
                }
            }
            Stmt::Expr(e) => {
                if expr_mentions_name(e, target) {
                    return true;
                }
            }
        }
    }
    result.is_some_and(|r| expr_mentions_name(r, target))
}
