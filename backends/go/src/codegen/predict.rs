//! Static prediction of typed Go representations (`GoType`) for expressions
//! and pattern bindings, used for `match` result types and typed comparisons.

use flick_ir::{Arm, BinOp, Expr, ExprKind, Lit, Pat, Rep, Stmt};

use super::arith::Native;
use super::go_type::{GoType, OptCon, Want};
use super::{Gen, own};

pub(super) fn lit_go_type(lit: &Lit) -> Option<GoType> {
    let native = match lit {
        Lit::Int(_) => Native::Int,
        Lit::Int8(_) => Native::Int8,
        Lit::Int16(_) => Native::Int16,
        Lit::Int64(_) => Native::Int64,
        Lit::UInt8(_) => Native::UInt8,
        Lit::UInt16(_) => Native::UInt16,
        Lit::UInt32(_) => Native::UInt32,
        Lit::UInt64(_) => Native::UInt64,
        Lit::Float(x) if Native::is_native_float_lit(*x) => Native::Float,
        Lit::Float32(x) if Native::is_native_float32_lit(*x) => Native::Float32,
        Lit::String(_) => Native::String,
        Lit::Bool(_) => Native::Bool,
        Lit::BigInt(_) => Native::BigInt,
        _ => return None,
    };
    Some(GoType::Scalar(native))
}

impl Gen<'_> {
    /// Predicts the natural typed Go representation of `e` (with extra pattern
    /// bindings in scope, where `None` records a shadowed local of unknown type).
    pub(super) fn predict_go_type(
        &self,
        e: &Expr,
        extra: &[(&str, Option<GoType>)],
    ) -> Option<GoType> {
        match &e.kind {
            ExprKind::Lit(lit) => lit_go_type(lit),
            ExprKind::Global { module, name, .. } => self.predict_global(e, module, name),
            ExprKind::Lambda { params, body } if self.specialized => self
                .go_type_of(e.ty.as_deref())
                .filter(|gt| matches!(gt, GoType::Fun(_)))
                .or_else(|| self.fun_repr_from_params(params, body).map(GoType::Fun)),
            ExprKind::Dicts(inner, dicts) if self.specialized && dicts.is_empty() => {
                self.predict_go_type(inner, extra)
            }
            ExprKind::Local(name) => self.predict_local(e, name, extra),
            ExprKind::Var(name) => extra
                .iter()
                .rev()
                .find(|(k, _)| *k == name)
                .map_or_else(|| self.go_types.get(name).cloned(), |(_, b)| b.clone()),
            ExprKind::Neg(num, _) | ExprKind::Binary(BinOp::Arith(_, num), _, _) => {
                Some(GoType::Scalar(Native::of_num(*num)))
            }
            ExprKind::Binary(BinOp::Concat, lhs, rhs) => self.predict_concat(lhs, rhs, extra),
            ExprKind::Binary(BinOp::ListConcat, lhs, rhs) => {
                self.predict_list_concat(e, lhs, rhs, extra)
            }
            ExprKind::Not(_)
            | ExprKind::Binary(
                BinOp::Eq
                | BinOp::NotEq
                | BinOp::Same
                | BinOp::NotSame
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or,
                _,
                _,
            ) => Some(GoType::Scalar(Native::Bool)),
            ExprKind::Con(c) if self.opt_con(c) == Some(OptCon::None) => {
                self.opt_repr_of(e.ty.as_deref()).map(GoType::Opt)
            }
            ExprKind::Con(c) if self.ord_con(c).is_some() => Some(GoType::Ordering),
            ExprKind::Con(c) if c.arity == 0 => self
                .adt_con_target(c, e.ty.as_deref(), Want::Any)
                .map(|(shape, _)| GoType::Adt(shape)),
            ExprKind::App { func, .. } if matches!(&func.kind, ExprKind::Con(c) if self.opt_con(c) == Some(OptCon::Some)) => {
                self.opt_repr_of(e.ty.as_deref()).map(GoType::Opt)
            }
            ExprKind::App { .. } => self.typed_result_with(e, extra).or_else(|| {
                self.specialized
                    .then(|| self.predict_schema_json_call(e))
                    .flatten()
            }),
            ExprKind::Tuple(items) => self
                .tuple_shape_of(e.ty.as_deref())
                .filter(|s| s.fields.len() == items.len())
                .map(GoType::Tuple),
            ExprKind::List(_) | ExprKind::Generate { strict: true, .. } => self
                .go_type_of(e.ty.as_deref())
                .filter(|gt| matches!(gt, GoType::List(_))),
            ExprKind::Record(_)
            | ExprKind::Update(_, _)
            | ExprKind::RecordOverlay(_, _)
            | ExprKind::Field(_, _) => self.predict_record_expr(e, extra),
            ExprKind::Unwrap(inner) => match self.predict_go_type(inner, extra) {
                Some(GoType::Opt(repr)) => repr.payload_go_type(),
                _ => None,
            },
            ExprKind::Block(stmts, result) => self.predict_block(stmts, result, extra),
            ExprKind::If(_, then, other) => self.predict_if(e, then, other, extra),
            ExprKind::Match(scrutinee, arms) => {
                let s_ty = self.predict_go_type(scrutinee, extra);
                self.match_go_type(e, s_ty.as_ref(), arms, extra)
            }
            _ => None,
        }
    }

    fn predict_global(&self, e: &Expr, module: &str, name: &str) -> Option<GoType> {
        match self.shape_of(module, name) {
            super::Shape::Var(gt) => gt,
            super::Shape::Func {
                dicts: 0,
                params,
                effects,
                ..
            } if params > 0 && self.specialized => {
                self.predict_fun_chain_ty(e.ty.as_deref(), params, effects)
            }
            super::Shape::Func { .. } => None,
        }
    }

    fn predict_local(
        &self,
        e: &Expr,
        name: &str,
        extra: &[(&str, Option<GoType>)],
    ) -> Option<GoType> {
        if let Some((_, bound)) = extra.iter().rev().find(|(k, _)| *k == name) {
            bound.clone()
        } else if let Some(lf) = self.local_funcs.get(name) {
            self.specialized
                .then(|| self.predict_fun_chain_ty(e.ty.as_deref(), lf.params, lf.effects))
                .flatten()
        } else {
            self.go_types.get(name).cloned()
        }
    }

    fn predict_record_expr(&self, e: &Expr, extra: &[(&str, Option<GoType>)]) -> Option<GoType> {
        match &e.kind {
            ExprKind::Record(fields) => self
                .record_shape_of(e.ty.as_deref())
                .filter(|s| s.matches_literal(fields))
                .map(GoType::Record),
            ExprKind::Update(base, fields) => self
                .record_shape_of(e.ty.as_deref())
                .or_else(|| match self.predict_go_type(base, extra) {
                    Some(GoType::Record(s)) => Some(s),
                    _ => None,
                })
                .filter(|s| s.matches_update(fields))
                .map(GoType::Record),
            ExprKind::RecordOverlay(_, _) => {
                self.record_shape_of(e.ty.as_deref()).map(GoType::Record)
            }
            ExprKind::Field(record, label) => match self.predict_go_type(record, extra) {
                Some(GoType::Record(shape)) => {
                    shape.index_of(label).and_then(|i| shape.field_go_type(i))
                }
                Some(GoType::Adt(_) | GoType::Ordering) if label.label == "_tag" => {
                    Some(GoType::Scalar(Native::String))
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn predict_concat(
        &self,
        lhs: &Expr,
        rhs: &Expr,
        extra: &[(&str, Option<GoType>)],
    ) -> Option<GoType> {
        let (mut cur_l, mut cur_r) = (lhs, rhs);
        let s = Some(GoType::Scalar(Native::String));
        loop {
            if self.predict_go_type(cur_r, extra) != s {
                return None;
            }
            match &cur_l.kind {
                ExprKind::Binary(BinOp::Concat, l2, r2) => {
                    cur_l = l2;
                    cur_r = r2;
                }
                _ => {
                    return (self.predict_go_type(cur_l, extra) == s)
                        .then_some(GoType::Scalar(Native::String));
                }
            }
        }
    }

    fn predict_list_concat(
        &self,
        e: &Expr,
        lhs: &Expr,
        rhs: &Expr,
        extra: &[(&str, Option<GoType>)],
    ) -> Option<GoType> {
        self.go_type_of(e.ty.as_deref())
            .filter(|gt| matches!(gt, GoType::List(_)))
            .or_else(|| {
                let (mut cur_l, mut cur_r) = (lhs, rhs);
                while let ExprKind::Binary(BinOp::ListConcat, l2, r2) = &cur_l.kind {
                    if let Some(gt @ GoType::List(_)) = self.predict_go_type(cur_r, extra) {
                        return Some(gt);
                    }
                    cur_l = l2;
                    cur_r = r2;
                }
                self.predict_go_type(cur_l, extra)
                    .or_else(|| self.predict_go_type(cur_r, extra))
                    .filter(|gt| matches!(gt, GoType::List(_)))
            })
    }

    fn predict_if(
        &self,
        e: &Expr,
        then: &Expr,
        other: &Expr,
        extra: &[(&str, Option<GoType>)],
    ) -> Option<GoType> {
        let a = self.predict_go_type(then, extra);
        let b = self.predict_go_type(other, extra);
        if a.is_some() && a == b {
            a
        } else if let Some(gt) = self.go_type_of(e.ty.as_deref())
            && matches!(
                gt,
                GoType::Ordering
                    | GoType::Opt(_)
                    | GoType::Record(_)
                    | GoType::Adt(_)
                    | GoType::Tuple(_)
                    | GoType::List(_)
                    | GoType::Fun(_)
            )
            && (a.as_ref() == Some(&gt) || b.as_ref() == Some(&gt))
        {
            Some(gt)
        } else {
            None
        }
    }

    fn predict_block(
        &self,
        stmts: &[Stmt],
        result: &Expr,
        extra: &[(&str, Option<GoType>)],
    ) -> Option<GoType> {
        if stmts.is_empty() {
            return self.predict_go_type(result, extra);
        }
        let mut scoped: Vec<(&str, Option<GoType>)> = extra.to_vec();
        for (i, stmt) in stmts.iter().enumerate() {
            let rest = &stmts[i + 1..];
            match stmt {
                Stmt::Let {
                    pat: Pat::Bind(name),
                    binder_types,
                    value,
                } => {
                    let rhs_ty = self.predict_go_type(value, &scoped).or_else(|| {
                        self.should_unbox_let_list(name, binder_types, value, rest, result)
                    });
                    scoped.push((name.as_str(), rhs_ty));
                }
                Stmt::Let {
                    pat,
                    binder_types,
                    value,
                } => {
                    let rhs_ty = self.predict_go_type(value, &scoped);
                    let bound = self.pat_go_types(pat, rhs_ty.as_ref());
                    let mut binders = Vec::new();
                    pat.binders(&mut binders);
                    for b in binders {
                        let b_ty = bound
                            .iter()
                            .find(|(k, _)| *k == b)
                            .map(|(_, gt)| gt.clone())
                            .or_else(|| {
                                self.pattern_binder_unbox_type(b, binder_types, || {
                                    self.rest_uses_as_typed_list(b, rest, result)
                                })
                            });
                        scoped.push((b, b_ty));
                    }
                }
                Stmt::Var { name, ty, value } => {
                    let v_ty = self
                        .go_type_of(ty.as_deref().or(value.ty.as_deref()))
                        .or_else(|| self.predict_go_type(value, &scoped));
                    scoped.push((name.as_str(), v_ty));
                }
                Stmt::Fun {
                    name, dicts, value, ..
                } => {
                    let f_ty = if self.specialized && dicts.is_empty() {
                        self.go_type_of(value.ty.as_deref())
                            .filter(|gt| matches!(gt, GoType::Fun(_)))
                    } else {
                        None
                    };
                    scoped.push((name.as_str(), f_ty));
                }
                Stmt::Assign(_, _) | Stmt::Expr(_) => {}
            }
        }
        self.predict_go_type(result, &scoped)
    }

    /// Bindings of `pat` guaranteed to have a typed Go representation given the
    /// scrutinee's `GoType`.
    pub(super) fn pat_go_types<'p>(
        &self,
        pat: &'p Pat,
        subj: Option<&GoType>,
    ) -> Vec<(&'p str, GoType)> {
        let mut out = Vec::new();
        self.collect_pat_go_types(pat, subj, &mut out);
        out
    }

    fn collect_pat_go_types<'p>(
        &self,
        pat: &'p Pat,
        subj: Option<&GoType>,
        out: &mut Vec<(&'p str, GoType)>,
    ) {
        match pat {
            Pat::Wild | Pat::Lit(_) => {}
            Pat::Bind(name) => {
                if let Some(gt) = subj {
                    out.push((name.as_str(), gt.clone()));
                }
            }
            Pat::Tuple(items) => {
                for (i, item) in items.iter().enumerate() {
                    let slot = match subj {
                        Some(GoType::Tuple(shape)) => shape.field_go_type(i),
                        _ => None,
                    };
                    self.collect_pat_go_types(item, slot.as_ref(), out);
                }
            }
            Pat::List(items, rest) => {
                let (elem_ty, rest_ty) = match subj {
                    Some(GoType::List(elem)) => (Some(elem.as_ref()), subj),
                    _ => (None, None),
                };
                for item in items {
                    self.collect_pat_go_types(item, elem_ty, out);
                }
                if let Some(rest) = rest {
                    self.collect_pat_go_types(rest, rest_ty, out);
                }
            }
            Pat::Record(fields) => {
                for (label, p) in fields {
                    let slot = match subj {
                        Some(GoType::Record(shape)) => {
                            shape.index_of(label).and_then(|i| shape.field_go_type(i))
                        }
                        _ => None,
                    };
                    self.collect_pat_go_types(p, slot.as_ref(), out);
                }
            }
            Pat::Con(c, args) => self.collect_con_pat_go_types(c, args, subj, out),
            Pat::Or(alts) => {
                let mut iter = alts.iter();
                let Some(first) = iter.next() else {
                    return;
                };
                let mut common = Vec::new();
                self.collect_pat_go_types(first, subj, &mut common);
                for alt in iter {
                    let mut other = Vec::new();
                    self.collect_pat_go_types(alt, subj, &mut other);
                    common.retain(|pair| other.contains(pair));
                }
                out.extend(common);
            }
            Pat::As(inner, name) => {
                self.collect_pat_go_types(inner, subj, out);
                if let Some(gt) = subj {
                    out.push((name.as_str(), gt.clone()));
                }
            }
        }
    }

    fn collect_con_pat_go_types<'p>(
        &self,
        c: &flick_ir::Constructor,
        args: &'p [Pat],
        subj: Option<&GoType>,
        out: &mut Vec<(&'p str, GoType)>,
    ) {
        if let Some(GoType::Opt(repr)) = subj {
            if self.opt_con(c) == Some(OptCon::Some)
                && let Some(arg) = args.first()
            {
                let inner = repr.payload_go_type();
                self.collect_pat_go_types(arg, inner.as_ref(), out);
            }
            return;
        }
        if let Some(GoType::Adt(shape)) = subj {
            if let Some(vi) = shape.variant_index(c) {
                for (i, arg) in args.iter().enumerate() {
                    let slot = shape.field_go_type(vi, i);
                    self.collect_pat_go_types(arg, slot.as_ref(), out);
                }
            }
            return;
        }
        if c.rep == Rep::Tagged
            && let Some(own::Held::Record(shape)) = self.own_held(c)
        {
            if let Some(arg) = args.first() {
                let rec_ty = GoType::Record(shape);
                self.collect_pat_go_types(arg, Some(&rec_ty), out);
            }
            return;
        }
        let held = (c.rep == Rep::Tagged)
            .then(|| self.own_held(c))
            .flatten()
            .filter(own::Held::has_scalars);
        for (i, arg) in args.iter().enumerate() {
            let slot = held
                .as_ref()
                .and_then(|h| h.field_native(i))
                .map(GoType::Scalar);
            self.collect_pat_go_types(arg, slot.as_ref(), out);
        }
    }

    /// The Go type a non-tail `match` produces when its arms agree on a typed
    /// Go type (or when the match produces an eligible concrete `Option` and at
    /// least one arm already constructs one).
    pub(super) fn match_go_type(
        &self,
        e: &Expr,
        scrutinee_ty: Option<&GoType>,
        arms: &[Arm],
        extra: &[(&str, Option<GoType>)],
    ) -> Option<GoType> {
        let mut arm_types = Vec::with_capacity(arms.len());
        for arm in arms {
            let bound = self.pat_go_types(&arm.pat, scrutinee_ty);
            let mut binders = Vec::new();
            arm.pat.binders(&mut binders);
            let ty = if binders.is_empty() {
                self.predict_go_type(&arm.body, extra)
            } else {
                let mut scoped = Vec::with_capacity(extra.len() + binders.len());
                scoped.extend_from_slice(extra);
                for b in binders {
                    let found = bound
                        .iter()
                        .rev()
                        .find_map(|(k, v)| (*k == b).then(|| v.clone()))
                        .or_else(|| {
                            self.pattern_binder_unbox_type(b, &arm.binder_types, || {
                                self.expr_uses_as_typed_list(b, &arm.body, arm.guard.as_ref())
                            })
                        });
                    scoped.push((b, found));
                }
                self.predict_go_type(&arm.body, &scoped)
            };
            arm_types.push(ty);
        }
        let first = arm_types.first()?.as_ref();
        if let Some(gt) = first
            && arm_types.iter().all(|t| t.as_ref() == Some(gt))
        {
            return Some(gt.clone());
        }
        if let Some(gt) = self.go_type_of(e.ty.as_deref())
            && matches!(
                gt,
                GoType::Ordering
                    | GoType::Opt(_)
                    | GoType::Record(_)
                    | GoType::Adt(_)
                    | GoType::Tuple(_)
                    | GoType::List(_)
                    | GoType::Fun(_)
            )
            && arm_types.iter().any(|t| t.as_ref() == Some(&gt))
        {
            return Some(gt);
        }
        None
    }
}
