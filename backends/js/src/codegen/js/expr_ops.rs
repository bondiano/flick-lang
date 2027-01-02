//! Specialized record literal and closed-record overlay lowerings.

use flick_pretty::docvec;

use super::Gen;
#[cfg(feature = "release-opt")]
use super::doc::Stmt;
use super::doc::{After, Before, Js, call, object};
use super::expr::key;
use crate::ir::{Expr, ExprKind};

impl<'d> Gen<'_, 'd> {
    /// True when evaluating `expr`/`js` later during canonical record-field
    /// reordering is unobservable (an atom, or an empty `[]`/`()` in release).
    fn reorder_safe(&self, expr: &Expr, js: Js<'d>) -> bool {
        self.stable(js)
            || (self.optimize_body()
                && matches!(&expr.kind, ExprKind::List(xs) | ExprKind::Tuple(xs) if xs.is_empty()))
    }

    pub(super) fn record_expr(&mut self, e: &Expr) -> Js<'d> {
        match &e.kind {
            ExprKind::Record(fields) => self.record(None, fields, true),
            ExprKind::Dictionary(fields) => self.record(None, fields, false),
            ExprKind::Update(record, fields) => {
                #[cfg(feature = "release-opt")]
                if self.optimize_body()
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
                if matches!(&rhs_expr.kind, ExprKind::Lit(_)) {
                    continue;
                }
                // `spill` takes a property for a name that never changes
                if val.atom().is_some_and(|text| text.contains('.')) {
                    let t = self.temp();
                    let old = self.constant(&t, *val);
                    self.buf.push(old);
                    *val = self.leaf(&t);
                } else {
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
        if self.optimize_body()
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
        if !self.optimize_body() {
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
