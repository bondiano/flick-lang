//! Typed structural record overlays at the serialized IR boundary.

use std::collections::BTreeMap;

use super::Validator;
use super::agree::unfold_opaque_alias;
use crate::{Expr, ExprKind, IrType, TypeRef};

struct Fields {
    entries: BTreeMap<String, Option<TypeRef>>,
    closed: bool,
}

/// Bounds cyclic or excessively deep aliases supplied through serialized IR.
const MAX_ALIAS_STEPS: usize = 128;

impl Validator<'_> {
    fn overlay_fields(&mut self, expr: &Expr, place: &str) -> Option<Fields> {
        let Some(mut ty) = self.effective_expr_type(expr) else {
            return match &expr.kind {
                ExprKind::Record(fields) => Some(Fields {
                    entries: fields
                        .iter()
                        .map(|(label, value)| (label.clone(), self.effective_expr_type(value)))
                        .collect(),
                    closed: true,
                }),
                _ => None,
            };
        };
        for _ in 0..MAX_ALIAS_STEPS {
            if let Some(unfolded) = unfold_opaque_alias(self.types, &ty) {
                ty = unfolded;
                continue;
            }
            return match &*ty {
                IrType::Record { fields, tail } => Some(Fields {
                    entries: fields
                        .iter()
                        .map(|(label, ty)| (label.clone(), Some(ty.clone())))
                        .collect(),
                    closed: tail.is_none(),
                }),
                IrType::Var(_) => None,
                other => {
                    self.problems.push(format!(
                        "`{}` record overlay {place} has non-record type `{other}`",
                        self.module
                    ));
                    None
                }
            };
        }
        self.problems.push(format!(
            "`{}` record overlay {place} alias expansion exceeds {MAX_ALIAS_STEPS} steps",
            self.module
        ));
        None
    }

    pub(super) fn check_record_overlay(&mut self, expr: &Expr, left: &Expr, right: &Expr) {
        let left = self.overlay_fields(left, "left operand");
        let right = self.overlay_fields(right, "right operand");
        let Some(result) = self.overlay_fields(expr, "result") else {
            return;
        };
        let left_closed = left.as_ref().is_some_and(|fields| fields.closed);
        let right_closed = right.as_ref().is_some_and(|fields| fields.closed);
        let left = left.map_or_else(BTreeMap::new, |fields| fields.entries);
        let right = right.map_or_else(BTreeMap::new, |fields| fields.entries);
        if result.closed {
            for label in left
                .keys()
                .filter(|label| !right.contains_key(*label))
                .chain(right.keys())
            {
                if !result.entries.contains_key(label) {
                    self.problems.push(format!(
                        "`{}` record overlay annotation omits guaranteed field `{label}`",
                        self.module
                    ));
                }
            }
        }
        for (label, expected) in result.entries {
            match right
                .get(&label)
                .or_else(|| right_closed.then(|| left.get(&label)).flatten())
            {
                Some(actual) => {
                    if let (Some(expected), Some(actual)) = (expected, actual) {
                        self.expect_agree(
                            &expected,
                            actual,
                            &format!("record overlay field `{label}`"),
                        );
                    }
                }
                None if left_closed && right_closed => self.problems.push(format!(
                    "`{}` record overlay annotation has absent field `{label}`",
                    self.module
                )),
                None => {}
            }
        }
    }
}
