//! JS emission for specialized closed-type equality (#1068): list literals,
//! empty-list and nullary-constructor comparisons, inline structural equality,
//! and per-module `$eq_<n>` helpers.

use std::collections::HashSet;

use flick_ir::{BinOp, Expr, ExprKind, IrType, Rep, Span, TypeRef};
use flick_pretty::docvec;

use super::Gen;
use super::doc::{After, Before, Head, Js, MULTILINE, Stmt, block, call};
use super::eq::ClosedKind;
use super::names;

impl<'d> Gen<'_, 'd> {
    /// Release: compares two list literals element-by-element without allocating
    /// either list, evaluating every element once in left-to-right source order.
    pub(super) fn eq_list_literals(
        &mut self,
        span: Span,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        la: &[Expr],
        lb: &[Expr],
    ) -> Option<Js<'d>> {
        if !self.options.release {
            return None;
        }
        if la.len() != lb.len() {
            let mut all: Vec<&Expr> = Vec::with_capacity(la.len() + lb.len());
            all.extend(la);
            all.extend(lb);
            let js = self.ordered(&all);
            for v in js {
                if !self.stable(v) {
                    let _ = self.spill(v);
                }
            }
            let result = if op == BinOp::Eq { "false" } else { "true" };
            return Some(self.leaf(result).marked_by(self.a, mark!(self, span)));
        }
        if la.is_empty() {
            let result = if op == BinOp::Eq { "true" } else { "false" };
            return Some(self.leaf(result).marked_by(self.a, mark!(self, span)));
        }
        let elem_ty = self
            .list_elem_type(lhs.ty.as_deref())
            .or_else(|| self.list_elem_type(rhs.ty.as_deref()))
            .or_else(|| la.first().and_then(|e| e.ty.clone()))
            .or_else(|| lb.first().and_then(|e| e.ty.clone()))?;
        if !self.is_closed_eq(&elem_ty) {
            return None;
        }
        let n = la.len();
        let mut all: Vec<&Expr> = Vec::with_capacity(2 * n);
        all.extend(la);
        all.extend(lb);
        let mut js = self.ordered(&all);
        let multi_read = self.needs_stable_operand(&elem_ty);
        for v in &mut js {
            if (n > 1 || multi_read) && !self.stable(*v) {
                *v = self.spill(*v);
            }
        }
        let mut parts = Vec::with_capacity(n);
        for i in 0..n {
            let l = js[i];
            let r = js[n + i];
            parts.push(self.emit_closed_eq(&elem_ty, l, r));
        }
        let combined = self.and_all(&parts);
        let result = if op == BinOp::NotEq {
            self.negate_bool(combined)
        } else if n > 1 {
            self.wrap_parens(combined)
        } else {
            combined
        };
        Some(result.marked_by(self.a, mark!(self, span)))
    }

    /// Release: compares a list expression against an empty list literal `[]`
    /// via `.length === 0` / `.length !== 0`, without allocating `[]` or
    /// emitting a recursive `$eq_<n>` helper for the element type.
    pub(super) fn eq_empty_list(
        &mut self,
        span: Span,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Option<Js<'d>> {
        let other = match (&lhs.kind, &rhs.kind) {
            (ExprKind::List(empty), _) if empty.is_empty() => rhs,
            (_, ExprKind::List(empty)) if empty.is_empty() => lhs,
            _ => return None,
        };
        let list = self.expr(other).marked_by(self.a, mark!(self, span));
        let len = self.member(list, "length");
        let sym = if op == BinOp::NotEq { "!==" } else { "===" };
        Some(self.infix_op(len, sym, self.leaf("0")))
    }

    /// Release: compares a tagged ADT or `Option` expression against a nullary
    /// constructor literal (such as `None`) via `._tag === ...` / `._tag !== ...`,
    /// without emitting a recursive `$eq_<n>` helper for payload fields.
    pub(super) fn eq_nullary_con(
        &mut self,
        span: Span,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Option<Js<'d>> {
        let nullary_tag = |e: &Expr| -> Option<String> {
            let ExprKind::Con(c) = &e.kind else {
                return None;
            };
            if c.arity != 0 || c.dicts != 0 {
                return None;
            }
            if names::native(self.options.lang, c) == Some(names::Native::None) {
                return Some("\"None\"".to_owned());
            }
            if c.rep == Rep::Tagged && names::native(self.options.lang, c).is_none() {
                let package = self.options.package(&c.module);
                return Some(format!("\"{}\"", names::tag(c, package)));
            }
            None
        };
        let (other, tag_lit) = if let Some(t) = nullary_tag(rhs) {
            (lhs, t)
        } else {
            let t = nullary_tag(lhs)?;
            (rhs, t)
        };
        if matches!(&other.kind, ExprKind::Local(l) if self.unboxed_options.contains(&names::ident(l)))
        {
            return None;
        }
        let val = self.expr(other).marked_by(self.a, mark!(self, span));
        let tag = self.member(val, "_tag");
        let sym = if op == BinOp::NotEq { "!==" } else { "===" };
        let lit = self.leaf(self.a.alloc_str(&tag_lit));
        Some(self.infix_op(tag, sym, lit))
    }

    pub(super) fn stabilize_operand(&mut self, expr: &Expr, js: Js<'d>) -> Js<'d> {
        let is_immutable_atom = matches!(&expr.kind, ExprKind::Lit(_))
            || matches!(
                &expr.kind,
                ExprKind::Local(n) if !self.vars.contains(&names::ident(n))
            );
        if is_immutable_atom {
            js
        } else {
            self.spill(js)
        }
    }

    pub(super) fn emit_float_eq(&self, l: Js<'d>, r: Js<'d>) -> Js<'d> {
        let same = self.infix_op(l, "===", r);
        let l_nan = self.infix_op(l, "!==", l);
        let r_nan = self.infix_op(r, "!==", r);
        let both_nan = self.infix_op(l_nan, "&&", r_nan);
        self.infix_op(same, "||", both_nan)
    }

    pub(super) fn wrap_parens(&self, expr: Js<'d>) -> Js<'d> {
        let a = self.a;
        let doc = docvec![a, "(", expr.at(a, Before::Delimiter, After::Delimiter), ")"];
        Js::code(doc, Head::Paren, &[expr])
    }

    pub(super) fn emit_closed_eq(&mut self, ty: &IrType, l: Js<'d>, r: Js<'d>) -> Js<'d> {
        let mut visiting = HashSet::new();
        if !self.is_inline_eq(ty, 0, &mut visiting) {
            let helper = self.eq_helper(ty);
            return call(self.a, self.leaf(&helper), &[l, r]);
        }
        self.emit_inline_eq(ty, l, r)
    }

    fn emit_inline_eq(&mut self, ty: &IrType, mut l: Js<'d>, mut r: Js<'d>) -> Js<'d> {
        let Some(kind) = self.classify_eq(ty) else {
            let eq = self.rt("equals");
            return call(self.a, eq, &[l, r]);
        };
        let spill_pair = |g: &mut Self, l: &mut Js<'d>, r: &mut Js<'d>| {
            if !g.stable(*l) {
                *l = g.spill(*l);
            }
            if !g.stable(*r) {
                *r = g.spill(*r);
            }
        };
        match kind {
            ClosedKind::Identity => self.infix_op(l, "===", r),
            ClosedKind::Float => {
                spill_pair(self, &mut l, &mut r);
                self.emit_float_eq(l, r)
            }
            ClosedKind::NullaryTagged => {
                let lt = self.member(l, "_tag");
                let rt = self.member(r, "_tag");
                self.infix_op(lt, "===", rt)
            }
            ClosedKind::Unboxed(inner) => self.emit_inline_eq(&inner, l, r),
            ClosedKind::Option(inner) => {
                if !self.is_simple_eq(&inner) {
                    let helper = self.eq_helper(ty);
                    return call(self.a, self.leaf(&helper), &[l, r]);
                }
                spill_pair(self, &mut l, &mut r);
                let (lt, rt) = (self.member(l, "_tag"), self.member(r, "_tag"));
                let same_tag = self.infix_op(lt, "===", rt);
                let is_none = self.infix_op(lt, "===", self.string("None"));
                let val_eq =
                    self.emit_closed_eq(&inner, self.member(l, "value"), self.member(r, "value"));
                let payload = self.infix_op(is_none, "||", val_eq);
                self.infix_op(same_tag, "&&", payload)
            }
            ClosedKind::Result(err_ty, ok_ty) => {
                if !self.is_simple_eq(&err_ty) || !self.is_simple_eq(&ok_ty) {
                    let helper = self.eq_helper(ty);
                    return call(self.a, self.leaf(&helper), &[l, r]);
                }
                spill_pair(self, &mut l, &mut r);
                let lt = self.member(l, "_tag");
                let rt = self.member(r, "_tag");
                let same_tag = self.infix_op(lt, "===", rt);
                let is_ok = self.infix_op(lt, "===", self.string("Success"));
                let ok_eq = self.emit_closed_eq(
                    &ok_ty,
                    self.member(l, "success"),
                    self.member(r, "success"),
                );
                let err_eq = self.emit_closed_eq(
                    &err_ty,
                    self.member(l, "failure"),
                    self.member(r, "failure"),
                );
                let a = self.a;
                let ternary = Js::code(
                    docvec![
                        a,
                        is_ok.at(a, Before::Other, After::Other),
                        " ? ",
                        ok_eq.at(a, Before::Other, After::Other),
                        " : ",
                        err_eq.at(a, Before::Other, After::Other)
                    ],
                    is_ok.lead(),
                    &[is_ok, ok_eq, err_eq],
                )
                .in_parens();
                self.infix_op(same_tag, "&&", ternary)
            }
            ClosedKind::Record(fields) => self.emit_inline_record_eq(&fields, l, r),
            ClosedKind::Tuple(elems) => self.emit_inline_tuple_eq(&elems, l, r),
            ClosedKind::List(_) | ClosedKind::TaggedAdt(_) => {
                let helper = self.eq_helper(ty);
                call(self.a, self.leaf(&helper), &[l, r])
            }
        }
    }

    fn emit_inline_record_eq(
        &mut self,
        fields: &[(String, TypeRef)],
        mut l: Js<'d>,
        mut r: Js<'d>,
    ) -> Js<'d> {
        if fields.is_empty() {
            if !self.stable(l) {
                let _ = self.spill(l);
            }
            if !self.stable(r) {
                let _ = self.spill(r);
            }
            return self.leaf("true");
        }
        if fields.len() > 1 || self.needs_stable_operand(&fields[0].1) {
            if !self.stable(l) {
                l = self.spill(l);
            }
            if !self.stable(r) {
                r = self.spill(r);
            }
        }
        let parts: Vec<Js<'d>> = fields
            .iter()
            .map(|(label, fty)| {
                let lf = self.field(l, label);
                let rf = self.field(r, label);
                self.emit_closed_eq(fty, lf, rf)
            })
            .collect();
        self.and_all(&parts)
    }

    fn emit_inline_tuple_eq(&mut self, elems: &[TypeRef], mut l: Js<'d>, mut r: Js<'d>) -> Js<'d> {
        if elems.is_empty() {
            if !self.stable(l) {
                let _ = self.spill(l);
            }
            if !self.stable(r) {
                let _ = self.spill(r);
            }
            return self.leaf("true");
        }
        if elems.len() > 1 || self.needs_stable_operand(&elems[0]) {
            if !self.stable(l) {
                l = self.spill(l);
            }
            if !self.stable(r) {
                r = self.spill(r);
            }
        }
        let parts: Vec<Js<'d>> = elems
            .iter()
            .enumerate()
            .map(|(i, ety)| {
                let lf = self.index_access(l, i);
                let rf = self.index_access(r, i);
                self.emit_closed_eq(ety, lf, rf)
            })
            .collect();
        self.and_all(&parts)
    }

    /// Gets or generates the module-level helper `function $eq_<k>($a, $b) { ... }`
    /// for a closed type `ty`.
    fn eq_helper(&mut self, ty: &IrType) -> String {
        if let Some(name) = self.eq_helpers.get(ty) {
            return name.clone();
        }
        let name = format!("$eq_{}", self.eq_helpers.len());
        self.eq_helpers.insert(ty.clone(), name.clone());
        let stmts = self.build_eq_helper_body(ty);
        let a = self.a;
        let params = if self.options.typescript() {
            "($a: any, $b: any): boolean"
        } else {
            "($a, $b)"
        };
        let doc = docvec![
            a,
            "function ",
            a.alloc_str(&name),
            params,
            " ",
            block(a, &stmts)
        ];
        self.eq_defs.push(Stmt::new(doc, MULTILINE));
        name
    }

    fn ret_field_eq(&mut self, ty: &IrType, la: Js<'d>, rb: Js<'d>, field: &str) -> Vec<Stmt<'d>> {
        let (mut pre, cond) = self.block(|g| {
            let (lf, rf) = (g.member(la, field), g.member(rb, field));
            g.emit_closed_eq(ty, lf, rf)
        });
        pre.push(Stmt::ret(self.a, None, cond));
        pre
    }

    fn eq_list_helper(&mut self, elem_ty: &IrType) -> Vec<Stmt<'d>> {
        let a = self.a;
        let mut stmts = vec![self.line("if ($a.length !== $b.length) return false;")];
        let (mut body, cond) = self.block(|g| {
            let (ai, bi) = (g.leaf("$a[$i]"), g.leaf("$b[$i]"));
            if g.needs_stable_operand(elem_ty) {
                g.buf.push(g.constant("$x", ai));
                g.buf.push(g.constant("$y", bi));
                g.emit_closed_eq(elem_ty, g.leaf("$x"), g.leaf("$y"))
            } else {
                g.emit_closed_eq(elem_ty, ai, bi)
            }
        });
        let neg = self.negate_bool(cond);
        body.push(Stmt::new(
            docvec![
                a,
                "if (",
                neg.at(a, Before::Delimiter, After::Delimiter),
                ") return false;"
            ],
            neg.flags,
        ));
        let i_decl = if self.options.typescript() {
            "let $i: number = 0"
        } else {
            "let $i = 0"
        };
        stmts.push(Stmt::new(
            docvec![
                a,
                "for (",
                i_decl,
                "; $i < $a.length; $i++) ",
                block(a, &body)
            ],
            MULTILINE,
        ));
        stmts.push(self.line("return true;"));
        stmts
    }

    fn build_eq_helper_body(&mut self, ty: &IrType) -> Vec<Stmt<'d>> {
        let a = self.a;
        let mut stmts = vec![self.line("if ($a === $b) return true;")];
        let (la, rb) = (self.leaf("$a"), self.leaf("$b"));
        match self.classify_eq(ty) {
            Some(ClosedKind::List(elem_ty)) => stmts.extend(self.eq_list_helper(&elem_ty)),
            Some(ClosedKind::Option(inner)) => {
                stmts.push(self.line("if ($a._tag !== $b._tag) return false;"));
                stmts.push(self.line("if ($a._tag === \"None\") return true;"));
                stmts.extend(self.ret_field_eq(&inner, la, rb, "value"));
            }
            Some(ClosedKind::Result(err_ty, ok_ty)) => {
                stmts.push(self.line("if ($a._tag !== $b._tag) return false;"));
                let ok_body = self.ret_field_eq(&ok_ty, la, rb, "success");
                stmts.push(Stmt::new(
                    docvec![a, "if ($a._tag === \"Success\") ", block(a, &ok_body)],
                    MULTILINE,
                ));
                stmts.extend(self.ret_field_eq(&err_ty, la, rb, "failure"));
            }
            Some(ClosedKind::TaggedAdt(variants)) => {
                stmts.push(self.line("if ($a._tag !== $b._tag) return false;"));
                let mut cases = Vec::new();
                for (tag, fields) in variants {
                    if fields.is_empty() {
                        continue;
                    }
                    let (mut arm, cond) = self.block(|g| {
                        let parts: Vec<Js<'d>> = fields
                            .iter()
                            .enumerate()
                            .map(|(i, fty)| {
                                let field = format!("_{i}");
                                g.emit_closed_eq(fty, g.member(la, &field), g.member(rb, &field))
                            })
                            .collect();
                        g.and_all(&parts)
                    });
                    arm.push(Stmt::ret(a, None, cond));
                    let tag_lit = self.string(&tag);
                    cases.push(Stmt::new(
                        docvec![a, "case ", tag_lit.doc, ": ", block(a, &arm)],
                        MULTILINE,
                    ));
                }
                cases.push(self.line("default: return true;"));
                stmts.push(Stmt::new(
                    docvec![a, "switch ($a._tag) ", block(a, &cases)],
                    MULTILINE,
                ));
            }
            Some(_) => {
                let (pre, cond) = self.block(|g| g.emit_inline_eq(ty, la, rb));
                stmts.extend(pre);
                stmts.push(Stmt::ret(a, None, cond));
            }
            None => {
                let eq = self.rt("equals");
                stmts.push(Stmt::ret(a, None, call(a, eq, &[la, rb])));
            }
        }
        stmts
    }

    fn index_access(&self, target: Js<'d>, index: usize) -> Js<'d> {
        if let Some(text) = target.atom() {
            return self.leaf(&format!("{text}[{index}]"));
        }
        let a = self.a;
        let doc = docvec![
            a,
            target.at(a, Before::Other, After::Other),
            "[",
            index,
            "]"
        ];
        target.starting(doc, &[target])
    }

    pub(super) fn infix_op(&self, l: Js<'d>, sym: &'d str, r: Js<'d>) -> Js<'d> {
        let a = self.a;
        let doc = docvec![
            a,
            l.at(a, Before::Other, After::Other),
            " ",
            sym,
            " ",
            r.at(a, Before::Other, After::Other)
        ];
        l.starting(doc, &[l, r]).in_parens()
    }

    fn and_all(&self, parts: &[Js<'d>]) -> Js<'d> {
        let mut iter = parts.iter().copied();
        let Some(first) = iter.next() else {
            return self.leaf("true");
        };
        iter.fold(first, |acc, next| self.infix_op(acc, "&&", next))
    }

    pub(super) fn negate_bool(&self, expr: Js<'d>) -> Js<'d> {
        let a = self.a;
        let doc = docvec![a, "!", expr.at(a, Before::Other, After::Other)];
        Js::code(doc, Head::Other, &[expr])
    }
}
