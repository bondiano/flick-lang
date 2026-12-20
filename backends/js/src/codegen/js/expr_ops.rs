//! Specialized record literal, closed-record overlay, and direct-get `match`
//! expression lowerings.

#[cfg(feature = "release-opt")]
use flick_ir::Lit;
use flick_pretty::docvec;

use super::Gen;
#[cfg(feature = "release-opt")]
use super::call::{DirectGet, direct_get_call};
use super::doc::{After, Before, Js, call, object};
#[cfg(feature = "release-opt")]
use super::doc::{Head, Stmt, block_js};
use super::expr::key;
#[cfg(feature = "release-opt")]
use super::names;
#[cfg(feature = "release-opt")]
use crate::codegen::Known;
#[cfg(feature = "release-opt")]
use crate::ir::{Arm, Pat};
use crate::ir::{Expr, ExprKind};

impl<'d> Gen<'_, 'd> {
    /// True when evaluating `expr`/`js` later during canonical record-field
    /// reordering is unobservable (an atom, or an empty `[]`/`()` in release).
    fn reorder_safe(&self, expr: &Expr, js: Js<'d>) -> bool {
        self.stable(js)
            || (self.options.release
                && matches!(&expr.kind, ExprKind::List(xs) | ExprKind::Tuple(xs) if xs.is_empty()))
    }

    #[cfg(feature = "release-opt")]
    fn eval_direct_get_parts(&mut self, get: DirectGet<'_>) -> (Js<'d>, Js<'d>, bool) {
        let (idx_e, src_e, piped, is_string) = match get {
            DirectGet::List { idx, src, piped } => (idx, src, piped, false),
            DirectGet::StringCode { idx, src, piped } => (idx, src, piped, true),
        };
        let (idx_js, src_js) = if piped {
            let v = self.ordered_spilled(&[src_e, idx_e]);
            (v[1], v[0])
        } else {
            let v = self.ordered(&[idx_e, src_e]);
            (v[0], v[1])
        };
        let i = self.spill(idx_js);
        let s = self.spill(src_js);
        (i, s, is_string)
    }

    #[cfg(feature = "release-opt")]
    fn direct_get_cond_and_read(&self, i: Js<'d>, s: Js<'d>, is_string: bool) -> (Js<'d>, Js<'d>) {
        let a = self.a;
        let cond_doc = docvec![
            a,
            i.at(a, Before::Other, After::Other),
            " >= 0 && ",
            i.at(a, Before::Other, After::Other),
            " < ",
            s.at(a, Before::Other, After::Other),
            ".length"
        ];
        let cond = Js::code(cond_doc, Head::Other, &[i, s]);
        let read_doc = if is_string {
            docvec![
                a,
                s.at(a, Before::Other, After::Other),
                ".charCodeAt(",
                i.at(a, Before::Delimiter, After::Delimiter),
                ")"
            ]
        } else {
            docvec![
                a,
                s.at(a, Before::Other, After::Other),
                "[",
                i.at(a, Before::Delimiter, After::Delimiter),
                "]"
            ]
        };
        let read = Js::code(read_doc, Head::Other, &[i, s]);
        (cond, read)
    }

    #[cfg(feature = "release-opt")]
    fn bind_direct_get_pat(&mut self, pat: &Pat, read: Js<'d>) {
        match pat {
            Pat::Wild | Pat::Lit(Lit::Unit) => {}
            Pat::Bind(name) => {
                let ident = names::ident(name);
                self.buf.push(self.constant(&ident, read));
            }
            _ => {
                let t = self.temp();
                self.buf.push(self.constant(&t, read));
                self.destructure(pat, &t);
            }
        }
    }

    #[cfg(feature = "release-opt")]
    pub(super) fn match_direct_get_expr(
        &mut self,
        scrutinee: &Expr,
        arms: &[Arm],
        into: Option<&str>,
    ) -> Option<Js<'d>> {
        if !self.options.release {
            return None;
        }
        let get = direct_get_call(scrutinee, self.options.lang)?;
        let (some_pat, some_body, none_body) = extract_some_none_arms(arms, self.options.lang)?;
        let (i, s, is_string) = self.eval_direct_get_parts(get);
        let (cond, read) = self.direct_get_cond_and_read(i, s, is_string);
        let (mut ts, tv) = self.block(|g| {
            g.bind_direct_get_pat(some_pat, read);
            g.expr(some_body)
        });
        let (mut fs, fv) = self.block(|g| g.expr(none_body));
        let a = self.a;
        if ts.is_empty() && fs.is_empty() {
            let doc = docvec![
                a,
                cond.at(a, Before::Delimiter, After::Other),
                " ? ",
                tv.at(a, Before::Other, After::Other),
                " : ",
                fv.at(a, Before::Delimiter, After::Delimiter)
            ];
            return Some(cond.starting(doc, &[cond, tv, fv]).in_parens());
        }
        let r = into.map_or_else(|| self.temp(), str::to_owned);
        let declare = self.declare(&r);
        ts.push(self.assign(&r, tv));
        fs.push(self.assign(&r, fv));
        let then = block_js(a, &ts);
        let otherwise = block_js(a, &fs);
        let doc = docvec![
            a,
            declare.doc,
            a.line(),
            "if (",
            cond.at(a, Before::Delimiter, After::Delimiter),
            ") ",
            then.doc,
            " else ",
            otherwise.doc
        ];
        let flags = declare.flags | cond.flags | then.flags | otherwise.flags;
        self.buf.push(Stmt::new(doc, flags));
        Some(self.leaf(&r))
    }

    #[cfg(feature = "release-opt")]
    pub(super) fn match_direct_get_tail(&mut self, scrutinee: &Expr, arms: &[Arm]) -> bool {
        if !self.options.release {
            return false;
        }
        let Some(get) = direct_get_call(scrutinee, self.options.lang) else {
            return false;
        };
        let Some((some_pat, some_body, none_body)) =
            extract_some_none_arms(arms, self.options.lang)
        else {
            return false;
        };
        let (i, s, is_string) = self.eval_direct_get_parts(get);
        let (cond, read) = self.direct_get_cond_and_read(i, s, is_string);
        let (ts, ()) = self.block(|g| {
            g.bind_direct_get_pat(some_pat, read);
            g.tail_expr(some_body);
        });
        let (fs, ()) = self.block(|g| g.tail_expr(none_body));
        let stmt = self.if_else(cond, &ts, &fs);
        self.buf.push(stmt);
        true
    }

    pub(super) fn record_expr(&mut self, e: &Expr) -> Js<'d> {
        match &e.kind {
            ExprKind::Record(fields) => self.record(None, fields, true),
            ExprKind::Dictionary(fields) => self.record(None, fields, false),
            ExprKind::Update(record, fields) => {
                #[cfg(feature = "release-opt")]
                if self.options.release
                    && self.ownership_plan.exclusive_update(e).is_some()
                    && let Some(js) = self.exclusive_record_update(record, fields)
                {
                    return js;
                }
                self.record(Some(record), fields, false)
            }
            _ => unreachable!("record expression"),
        }
    }

    /// Mutates a proven-exclusive local record in place in release mode (`#1678`).
    /// Evaluates every replacement RHS in source order and spills before the
    /// first property write so read-before-write (`{ r | a = r.b; b = r.a }`)
    /// and exception semantics remain exact.
    #[cfg(feature = "release-opt")]
    fn exclusive_record_update(
        &mut self,
        base: &Expr,
        fields: &[(String, Expr)],
    ) -> Option<Js<'d>> {
        if !matches!(&base.kind, ExprKind::Local(_) | ExprKind::Var(_)) {
            return None;
        }
        let a = self.a;
        let mut all: Vec<&Expr> = Vec::with_capacity(fields.len() + 1);
        all.push(base);
        all.extend(fields.iter().map(|(_, v)| v));
        let mut js = self.ordered(&all);
        let base_js = js[0];
        if fields.is_empty() {
            return Some(base_js);
        }
        // Spill non-literal replacement expressions on multi-field updates before the
        // first write so `{ r | a = r.b; b = r.a }` reads old fields before mutating.
        if fields.len() > 1 {
            for ((_, rhs_expr), val) in fields.iter().zip(&mut js[1..]) {
                if !matches!(&rhs_expr.kind, ExprKind::Lit(_)) {
                    *val = self.spill(*val);
                }
            }
        }
        for ((label, _), val) in fields.iter().zip(&js[1..]) {
            let target = self.field(base_js, label);
            self.buf.push(Stmt::new(
                docvec![
                    a,
                    target.at(a, Before::Statement, After::Other),
                    " = ",
                    val.at(a, Before::Assign, After::Semicolon),
                    ";"
                ],
                target.flags | val.flags,
            ));
        }
        Some(base_js)
    }

    /// A record literal, a dictionary literal, or an internal same-shape update.
    /// Structural record literals (`canonical == true`) evaluate field
    /// expressions in source order and emit properties in canonical sorted
    /// UTF-16 label order so written field order is not observable.
    fn record(
        &mut self,
        base: Option<&Expr>,
        fields: &[(String, Expr)],
        canonical: bool,
    ) -> Js<'d> {
        let a = self.a;
        let mut all: Vec<&Expr> = base.into_iter().collect();
        all.extend(fields.iter().map(|(_, v)| v));
        let mut js = self.ordered(&all);
        let mut order: Option<Vec<usize>> = None;
        if canonical && base.is_none() && fields.len() > 1 {
            let ord = flick_ir::utf16_sorted_indices(fields.len(), &|i| &fields[i].0);
            let needs_spill = (0..ord.len()).any(|pos| {
                let later = ord[pos];
                !self.reorder_safe(all[later], js[later])
                    && ord[pos + 1..].iter().any(|&earlier| {
                        earlier < later && !self.reorder_safe(all[earlier], js[earlier])
                    })
            });
            if needs_spill {
                for (expr, v) in all.iter().zip(&mut js) {
                    if !self.reorder_safe(expr, *v) {
                        *v = self.spill(*v);
                    }
                }
            }
            order = Some(ord);
        }
        let values = &js[usize::from(base.is_some())..];
        let mut entries = Vec::with_capacity(js.len());
        if base.is_some() {
            entries.push(docvec![
                a,
                "...",
                js[0].at(a, Before::Other, After::Delimiter)
            ]);
        }
        for pos in 0..fields.len() {
            let i = order.as_ref().map_or(pos, |ord| ord[pos]);
            entries.push(docvec![
                a,
                key(&fields[i].0),
                ": ",
                values[i].at(a, Before::Delimiter, After::Delimiter)
            ]);
        }
        object(a, &entries, &js)
    }

    pub(super) fn record_overlay(&mut self, expr: &Expr, left: &Expr, right: &Expr) -> Js<'d> {
        #[cfg(feature = "release-opt")]
        if self.options.release
            && self.ownership_plan.exclusive_update(expr).is_some()
            && let ExprKind::Record(fields) = &right.kind
            && let Some(js) = self.exclusive_record_update(left, fields)
        {
            return js;
        }
        #[cfg(feature = "release-opt")]
        if let Some(js) = self.closed_record_overlay(left, right) {
            return js;
        }
        let values = self.ordered(&[left, right]);
        let overlay = self.rt("recordOverlay");
        call(self.a, overlay, &values)
    }

    /// Release: a closed-record overlay `{ ...left; field = val }` or
    /// `{ ...left; ...right }` compiles to a canonical object literal without
    /// allocating an intermediate right record or calling `$rt.recordOverlay`.
    #[cfg(feature = "release-opt")]
    pub(super) fn closed_record_overlay(&mut self, left: &Expr, right: &Expr) -> Option<Js<'d>> {
        if !self.options.release {
            return None;
        }
        let Some(flick_ir::IrType::Record {
            fields: left_fields,
            tail: None,
        }) = left.ty.as_deref()
        else {
            return None;
        };
        if let ExprKind::Record(rfields) = &right.kind {
            let same_shape = rfields
                .iter()
                .all(|(rk, _)| left_fields.iter().any(|(lk, _)| lk == rk));
            if same_shape && left_fields.len() > 4 {
                // Every updated label already exists in `left`, so JS spread
                // overwrites in place without altering canonical key order or
                // bloating large record updates.
                return Some(self.record(Some(left), rfields, false));
            }
            if !same_shape && left_fields.len() + rfields.len() > 8 {
                return None;
            }
            return Some(self.closed_record_overlay_literal(left, left_fields, rfields));
        }
        let Some(flick_ir::IrType::Record {
            fields: right_fields,
            tail: None,
        }) = right.ty.as_deref()
        else {
            return None;
        };
        let same_shape = right_fields
            .iter()
            .all(|(rk, _)| left_fields.iter().any(|(lk, _)| lk == rk));
        if same_shape && left_fields.len() > 4 {
            let a = self.a;
            let js = self.ordered(&[left, right]);
            let entries = [
                docvec![a, "...", js[0].at(a, Before::Other, After::Delimiter)],
                docvec![a, "...", js[1].at(a, Before::Other, After::Delimiter)],
            ];
            return Some(object(a, &entries, &js));
        }
        if left_fields.len() + right_fields.len() > 8 {
            return None;
        }
        Some(self.closed_record_overlay_values(left, left_fields, right, right_fields))
    }

    #[cfg(feature = "release-opt")]
    fn closed_record_overlay_literal(
        &mut self,
        left: &Expr,
        left_fields: &[(String, flick_ir::TypeRef)],
        rfields: &[(String, Expr)],
    ) -> Js<'d> {
        let a = self.a;
        let mut all: Vec<&Expr> = Vec::with_capacity(1 + rfields.len());
        all.push(left);
        all.extend(rfields.iter().map(|(_, v)| v));
        let mut js = self.ordered(&all);

        let mut right_last: Vec<(&str, usize)> = Vec::new();
        for (i, (label, _)) in rfields.iter().enumerate() {
            if let Some(entry) = right_last.iter_mut().find(|(l, _)| *l == label.as_str()) {
                let prev_idx = entry.1;
                if !self.stable(js[1 + prev_idx]) {
                    js[1 + prev_idx] = self.spill(js[1 + prev_idx]);
                }
                entry.1 = i;
            } else {
                right_last.push((label.as_str(), i));
            }
        }

        let mut combined: Vec<(&str, usize, bool)> = Vec::new();
        let mut left_uses = 0usize;
        for (label, _) in left_fields {
            if !right_last.iter().any(|(rk, _)| *rk == label.as_str()) {
                combined.push((label.as_str(), 0, true));
                left_uses += 1;
            }
        }
        for (label, idx) in &right_last {
            combined.push((label, 1 + *idx, false));
        }
        if (left_uses == 0 || left_uses > 1) && !self.stable(js[0]) {
            js[0] = self.spill(js[0]);
        }

        let ord = flick_ir::utf16_sorted_indices(combined.len(), &|i| combined[i].0);
        let needs_spill = (0..ord.len()).any(|pos| {
            let later_src = combined[ord[pos]].1;
            !self.reorder_safe(all[later_src], js[later_src])
                && ord[pos + 1..].iter().any(|&other| {
                    let earlier_src = combined[other].1;
                    earlier_src < later_src && !self.reorder_safe(all[earlier_src], js[earlier_src])
                })
        });
        if needs_spill {
            for (expr, v) in all.iter().zip(&mut js) {
                if !self.reorder_safe(expr, *v) {
                    *v = self.spill(*v);
                }
            }
        }

        let left_js = js[0];
        let mut entries = Vec::with_capacity(combined.len());
        let mut parts = Vec::with_capacity(combined.len());
        for pos in ord {
            let (label, src_idx, from_left) = combined[pos];
            let val = if from_left {
                self.field(left_js, label)
            } else {
                js[src_idx]
            };
            entries.push(docvec![
                a,
                key(label),
                ": ",
                val.at(a, Before::Delimiter, After::Delimiter)
            ]);
            parts.push(val);
        }
        object(a, &entries, &parts)
    }

    #[cfg(feature = "release-opt")]
    fn closed_record_overlay_values(
        &mut self,
        left: &Expr,
        left_fields: &[(String, flick_ir::TypeRef)],
        right: &Expr,
        right_fields: &[(String, flick_ir::TypeRef)],
    ) -> Js<'d> {
        let a = self.a;
        let mut js = self.ordered(&[left, right]);
        let mut combined: Vec<(&str, bool)> = Vec::new();
        let mut left_uses = 0usize;
        let mut right_uses = 0usize;
        for (label, _) in left_fields {
            if !right_fields.iter().any(|(rk, _)| rk == label) {
                combined.push((label.as_str(), true));
                left_uses += 1;
            }
        }
        for (label, _) in right_fields {
            combined.push((label.as_str(), false));
            right_uses += 1;
        }
        if (left_uses != 1 || right_uses > 0) && !self.stable(js[0]) {
            js[0] = self.spill(js[0]);
        }
        if right_uses != 1 && !self.stable(js[1]) {
            js[1] = self.spill(js[1]);
        }
        let ord = flick_ir::utf16_sorted_indices(combined.len(), &|i| combined[i].0);
        if !self.stable(js[1]) {
            let left_after_right = (0..ord.len()).any(|pos| {
                !combined[ord[pos]].1
                    && ord[pos + 1..]
                        .iter()
                        .any(|&other| combined[other].1 && !self.stable(js[0]))
            });
            if left_after_right {
                js[0] = self.spill(js[0]);
                js[1] = self.spill(js[1]);
            }
        }
        let (left_js, right_js) = (js[0], js[1]);
        let mut entries = Vec::with_capacity(combined.len());
        let mut parts = Vec::with_capacity(combined.len());
        for pos in ord {
            let (label, from_left) = combined[pos];
            let val = self.field(if from_left { left_js } else { right_js }, label);
            entries.push(docvec![
                a,
                key(label),
                ": ",
                val.at(a, Before::Delimiter, After::Delimiter)
            ]);
            parts.push(val);
        }
        object(a, &entries, &parts)
    }
}

/// Matches a 2-arm guardless `Option` match whose `Some` inner pattern is irrefutable.
#[cfg(feature = "release-opt")]
fn extract_some_none_arms<'a>(
    arms: &'a [Arm],
    lang: &Known<'_>,
) -> Option<(&'a Pat, &'a Expr, &'a Expr)> {
    let [a, b] = arms else {
        return None;
    };
    if a.guard.is_some() || b.guard.is_some() {
        return None;
    }
    let is_none_or_wild = |pat: &Pat| match pat {
        Pat::Wild => true,
        Pat::Con(c, args) if args.is_empty() => names::native(lang, c) == Some(names::Native::None),
        _ => false,
    };
    let some_inner = |pat: &'a Pat| match pat {
        Pat::Con(c, args)
            if args.len() == 1
                && names::native(lang, c) == Some(names::Native::Some)
                && args[0].irrefutable() =>
        {
            Some(&args[0])
        }
        _ => None,
    };
    if let Some(inner) = some_inner(&a.pat)
        && is_none_or_wild(&b.pat)
    {
        return Some((inner, &a.body, &b.body));
    }
    if is_none_or_wild(&a.pat)
        && let Some(inner) = some_inner(&b.pat)
    {
        return Some((inner, &b.body, &a.body));
    }
    None
}
