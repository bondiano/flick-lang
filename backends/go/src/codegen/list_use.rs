//! Usage analysis for untyped `GoType::List` bindings: determines when an
//! erased `flickrt.Value` holding a concrete `List T` should be converted once
//! at its binding site (rather than staying erased for pure `flickrt.Value`
//! pass-throughs or converting repeatedly inside loops).

use flick_ir::{Arm, BinOp, Expr, ExprKind, IrType, Pat, Stmt, TypeRef};
use flick_pretty::Document;

use super::Gen;
use super::go_type::{GoType, Typed};
use super::shape::Types;

impl<'a> Gen<'a> {
    /// Returns `Some(GoType::List(_))` when an untyped `Stmt::Let` single
    /// binder should be coerced once at binding based on its uses in `rest`
    /// and `result`.
    pub(super) fn should_unbox_let_list(
        &self,
        name: &str,
        binder_types: &[(String, TypeRef)],
        value: &Expr,
        rest: &[Stmt],
        result: &Expr,
    ) -> Option<GoType> {
        self.should_unbox_let_list_in(name, binder_types, value, rest, result, false)
    }

    pub(super) fn should_unbox_let_list_in(
        &self,
        name: &str,
        binder_types: &[(String, TypeRef)],
        value: &Expr,
        rest: &[Stmt],
        result: &Expr,
        in_tail: bool,
    ) -> Option<GoType> {
        let declared = binder_types
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, ty)| &**ty)
            .or(value.ty.as_deref());
        let gt @ GoType::List(_) = self.go_type_of(declared)? else {
            return None;
        };
        self.rest_uses_as_typed_list_in(name, rest, result, in_tail)
            .then_some(gt)
    }

    /// Whether `name` is used as a typed `GoType::List` in `rest` or `result`.
    pub(super) fn rest_uses_as_typed_list(&self, name: &str, rest: &[Stmt], result: &Expr) -> bool {
        self.rest_uses_as_typed_list_in(name, rest, result, false)
    }

    pub(super) fn rest_uses_as_typed_list_in(
        &self,
        name: &str,
        rest: &[Stmt],
        result: &Expr,
        in_tail: bool,
    ) -> bool {
        let mut check = ListUseCheck {
            g: self,
            target: name,
            future_funs: Vec::new(),
            future_list_vars: Vec::new(),
        };
        check.scan_block(rest, result, false, in_tail)
    }

    /// Whether `name` is used as a typed `GoType::List` in `guard` or `body`.
    pub(super) fn expr_uses_as_typed_list(
        &self,
        name: &str,
        body: &Expr,
        guard: Option<&Expr>,
    ) -> bool {
        self.expr_uses_as_typed_list_in(name, body, guard, false)
    }

    pub(super) fn expr_uses_as_typed_list_in(
        &self,
        name: &str,
        body: &Expr,
        guard: Option<&Expr>,
        in_tail: bool,
    ) -> bool {
        let mut check = ListUseCheck {
            g: self,
            target: name,
            future_funs: Vec::new(),
            future_list_vars: Vec::new(),
        };
        guard.is_some_and(|g| check.scan_expr(g, false, false))
            || check.scan_expr(body, false, in_tail)
    }

    /// Predicts the unboxed `GoType` for an erased pattern binder when
    /// `binder_types` declares a closed `Record` (specialized mode) or a
    /// `List` whose scope uses it as a typed slice.
    pub(super) fn pattern_binder_unbox_type(
        &self,
        name: &str,
        binder_types: &[(String, TypeRef)],
        list_used: impl FnOnce() -> bool,
    ) -> Option<GoType> {
        let (_, bty) = binder_types.iter().find(|(n, _)| n == name)?;
        match self.go_type_of(Some(bty)) {
            Some(gt @ GoType::Record(_)) if self.specialized => Some(gt),
            Some(gt @ GoType::List(_)) if list_used() => Some(gt),
            _ => None,
        }
    }

    /// Unboxes an erased pattern binder into `GoType::Record` (specialized) or
    /// `GoType::List` (when `list_used(self)` holds), recording list conversions.
    pub(super) fn unbox_pattern_binder(
        &mut self,
        name: &str,
        path: Document<'a>,
        binder_types: &[(String, TypeRef)],
        list_used: impl FnOnce(&Self) -> bool,
    ) -> (Document<'a>, Option<GoType>) {
        if let Some(gt) = self.pattern_binder_unbox_type(name, binder_types, || list_used(self)) {
            let code = self.coerce(
                Typed {
                    code: path.into(),
                    ty: None,
                },
                Some(&gt),
            );
            (code.doc, Some(gt))
        } else {
            (path, None)
        }
    }
}

pub(super) struct ListUseCheck<'g, 'a> {
    pub(super) g: &'g Gen<'a>,
    pub(super) target: &'g str,
    pub(super) future_funs: Vec<(&'g str, usize, Types)>,
    pub(super) future_list_vars: Vec<&'g str>,
}

enum RunScan {
    Found,
    Shadowed,
    Continue,
}

impl<'g> ListUseCheck<'g, '_> {
    pub(super) fn is_target(&self, e: &Expr) -> bool {
        matches!(&e.kind, ExprKind::Local(n) if n == self.target)
    }

    fn scan_block(
        &mut self,
        stmts: &'g [Stmt],
        result: &'g Expr,
        repeated: bool,
        in_tail: bool,
    ) -> bool {
        let mark = self.future_funs.len();
        let var_mark = self.future_list_vars.len();
        let mut i = 0;
        let mut found = false;
        let mut shadowed = false;
        while i < stmts.len() {
            let status = if matches!(stmts[i], Stmt::Fun { rec: true, .. }) {
                let mut end = i + 1;
                while end < stmts.len() && matches!(stmts[end], Stmt::Fun { rec: true, .. }) {
                    end += 1;
                }
                let s = self.scan_rec_fun_run(&stmts[i..end]);
                i = end;
                s
            } else {
                let s = self.scan_stmt(&stmts[i], repeated);
                i += 1;
                s
            };
            match status {
                RunScan::Found => {
                    found = true;
                    break;
                }
                RunScan::Shadowed => {
                    shadowed = true;
                    break;
                }
                RunScan::Continue => {}
            }
        }
        if !found && !shadowed {
            found = self.scan_expr(result, repeated, in_tail);
        }
        self.future_funs.truncate(mark);
        self.future_list_vars.truncate(var_mark);
        found
    }

    fn scan_stmt(&mut self, stmt: &'g Stmt, repeated: bool) -> RunScan {
        match stmt {
            Stmt::Let { pat, value, .. } => {
                if self.scan_expr(value, repeated, false) {
                    return RunScan::Found;
                }
                if pat_binds(pat, self.target) {
                    return RunScan::Shadowed;
                }
                let mut binders = Vec::new();
                pat.binders(&mut binders);
                for b in binders {
                    self.future_funs.push((b, 0, Types::default()));
                }
            }
            Stmt::Var { name, ty, value } => {
                let is_list_var = matches!(
                    self.g.go_type_of(ty.as_deref().or(value.ty.as_deref())),
                    Some(GoType::List(_))
                );
                if (self.is_target(value) && is_list_var) || self.scan_expr(value, repeated, false)
                {
                    return RunScan::Found;
                }
                if name == self.target {
                    return RunScan::Shadowed;
                }
                self.future_funs.push((name.as_str(), 0, Types::default()));
                if is_list_var {
                    self.future_list_vars.push(name.as_str());
                }
            }
            Stmt::Assign(lhs, value) => {
                if (self.is_target(value)
                    && (self.future_list_vars.contains(&lhs.as_str())
                        || matches!(self.g.go_types.get(lhs), Some(GoType::List(_)))))
                    || self.scan_expr(value, repeated, false)
                {
                    return RunScan::Found;
                }
            }
            Stmt::Fun {
                name, dicts, value, ..
            } => {
                if self.scan_expr(value, true, false) {
                    return RunScan::Found;
                }
                if name == self.target {
                    return RunScan::Shadowed;
                }
                self.record_future_fun(name, dicts, value);
            }
            Stmt::Expr(e) => {
                if self.scan_expr(e, repeated, false) {
                    return RunScan::Found;
                }
            }
        }
        RunScan::Continue
    }

    fn scan_rec_fun_run(&mut self, run: &'g [Stmt]) -> RunScan {
        if run
            .iter()
            .any(|s| matches!(s, Stmt::Fun { name, .. } if name == self.target))
        {
            return RunScan::Shadowed;
        }
        for stmt in run {
            if let Stmt::Fun {
                name, dicts, value, ..
            } = stmt
            {
                self.record_future_fun(name, dicts, value);
            }
        }
        for stmt in run {
            if let Stmt::Fun { value, .. } = stmt
                && self.scan_expr(value, true, false)
            {
                return RunScan::Found;
            }
        }
        RunScan::Continue
    }

    fn record_future_fun(&mut self, name: &'g str, dicts: &[String], value: &Expr) {
        if let Some((params, _, types)) = self.g.typed_local_fun_shape(dicts, value) {
            self.future_funs.push((name, params, types));
        } else {
            self.future_funs.push((name, 0, Types::default()));
        }
    }

    pub(super) fn scan_expr(&mut self, e: &'g Expr, repeated: bool, in_tail: bool) -> bool {
        match &e.kind {
            ExprKind::Block(stmts, res) => self.scan_block(stmts, res, repeated, in_tail),
            ExprKind::If(cond, then, other) => {
                self.scan_expr(cond, repeated, false)
                    || self.scan_expr(then, repeated, in_tail)
                    || self.scan_expr(other, repeated, in_tail)
            }
            ExprKind::Lambda { params, body } => {
                if params.iter().any(|p| pat_binds(&p.pat, self.target)) {
                    return false;
                }
                let mark = self.future_funs.len();
                for p in params {
                    let mut binders = Vec::new();
                    p.pat.binders(&mut binders);
                    for b in binders {
                        self.future_funs.push((b, 0, Types::default()));
                    }
                }
                let hit = self.scan_expr(body, true, false);
                self.future_funs.truncate(mark);
                hit
            }
            ExprKind::Loop { condition, body } => {
                self.scan_expr(condition, true, false) || self.scan_expr(body, true, false)
            }
            ExprKind::ControlLoop {
                condition, body, ..
            } => {
                condition
                    .as_deref()
                    .is_some_and(|c| self.scan_expr(c, true, false))
                    || self.scan_expr(body, true, false)
            }
            ExprKind::Each {
                pat,
                source,
                body,
                stop,
                ..
            } => {
                if (self.is_target(source) && repeated) || self.scan_expr(source, repeated, false) {
                    return true;
                }
                if pat_binds(pat, self.target) {
                    return false;
                }
                stop.as_deref()
                    .is_some_and(|s| self.scan_expr(s, true, false))
                    || self.scan_expr(body, true, false)
            }
            ExprKind::Match(scrutinee, arms) => self.scan_match(scrutinee, arms, repeated, in_tail),
            ExprKind::Binary(BinOp::And | BinOp::Or, lhs, rhs)
                if in_tail && self.g.jumps_in(rhs) =>
            {
                self.scan_expr(lhs, repeated, false) || self.scan_expr(rhs, repeated, true)
            }
            ExprKind::Binary(BinOp::ListConcat, lhs, rhs) => {
                self.is_target(lhs)
                    || self.is_target(rhs)
                    || self.scan_expr(lhs, repeated, false)
                    || self.scan_expr(rhs, repeated, false)
            }
            ExprKind::Binary(BinOp::Eq | BinOp::NotEq, lhs, rhs) => {
                ((self.is_target(lhs) || self.is_target(rhs))
                    && self.g.compared_list(lhs, rhs).is_some())
                    || self.scan_expr(lhs, repeated, false)
                    || self.scan_expr(rhs, repeated, false)
            }
            ExprKind::App { .. } => self.scan_app(e, repeated, in_tail),
            ExprKind::Tuple(_) | ExprKind::List(_) | ExprKind::Record(_) | ExprKind::Update(..) => {
                self.scan_aggregate(e, repeated)
            }
            _ => {
                let mut found = false;
                e.each_child(&mut |c| {
                    if !found && self.scan_expr(c, repeated, false) {
                        found = true;
                    }
                });
                found
            }
        }
    }

    fn scan_match(
        &mut self,
        scrutinee: &'g Expr,
        arms: &'g [Arm],
        repeated: bool,
        in_tail: bool,
    ) -> bool {
        if self.scan_expr(scrutinee, repeated, false) {
            return true;
        }
        arms.iter().any(|arm| {
            !pat_binds(&arm.pat, self.target)
                && (arm
                    .guard
                    .as_ref()
                    .is_some_and(|g| self.scan_expr(g, repeated, false))
                    || self.scan_expr(&arm.body, repeated, in_tail))
        })
    }

    fn scan_aggregate(&mut self, e: &'g Expr, repeated: bool) -> bool {
        match &e.kind {
            ExprKind::Tuple(items) => {
                if let Some(shape) = self.g.tuple_shape_of(e.ty.as_deref())
                    && items.iter().enumerate().any(|(i, item)| {
                        self.is_target(item)
                            && matches!(shape.field_go_type(i), Some(GoType::List(_)))
                    })
                {
                    return true;
                }
                items
                    .iter()
                    .any(|item| self.scan_expr(item, repeated, false))
            }
            ExprKind::List(items) => {
                (matches!(self.g.list_elem_of(e.ty.as_deref()), Some(GoType::List(_)))
                    && items.iter().any(|item| self.is_target(item)))
                    || items
                        .iter()
                        .any(|item| self.scan_expr(item, repeated, false))
            }
            ExprKind::Record(fields) => {
                self.record_fields_take_list(e.ty.as_deref(), fields)
                    || fields
                        .iter()
                        .any(|(_, val)| self.scan_expr(val, repeated, false))
            }
            ExprKind::Update(base, fields) => {
                self.record_fields_take_list(e.ty.as_deref(), fields)
                    || self.scan_expr(base, repeated, false)
                    || fields
                        .iter()
                        .any(|(_, val)| self.scan_expr(val, repeated, false))
            }
            _ => unreachable!(),
        }
    }

    fn record_fields_take_list(&self, ty: Option<&IrType>, fields: &[(String, Expr)]) -> bool {
        let Some(shape) = self.g.record_shape_of(ty) else {
            return false;
        };
        fields.iter().any(|(label, val)| {
            self.is_target(val)
                && matches!(
                    shape.index_of(label).and_then(|i| shape.field_go_type(i)),
                    Some(GoType::List(_))
                )
        })
    }
}

fn pat_binds(pat: &Pat, name: &str) -> bool {
    let mut binders = Vec::new();
    pat.binders(&mut binders);
    binders.contains(&name)
}
