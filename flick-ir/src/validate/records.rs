//! Typed structural record overlays at the serialized IR boundary.

use std::collections::{BTreeMap, BTreeSet};

use super::Validator;
use super::agree::unfold_opaque_alias;

mod matching;
use crate::{Expr, ExprKind, IrType, TypeInterner, TypeRef};

struct Fields {
    entries: BTreeMap<String, Option<TypeRef>>,
    closed: bool,
    quantifiers: Vec<Vec<String>>,
}

/// Bounds cyclic or excessively deep aliases supplied through serialized IR.
const MAX_ALIAS_STEPS: usize = 128;

impl Validator<'_> {
    fn overlay_fields(
        &mut self,
        expr: &Expr,
        place: &str,
        names: &mut BTreeSet<String>,
    ) -> Option<Fields> {
        let Some(mut ty) = self.effective_expr_type(expr) else {
            return match &expr.kind {
                ExprKind::Record(fields) => {
                    for (_, value) in fields {
                        if let Some(ty) = self.effective_expr_type(value) {
                            collect_resolved_names(self.types, &ty, names, 0);
                        }
                    }
                    Some(Fields {
                        entries: fields
                            .iter()
                            .map(|(label, value)| (label.clone(), self.effective_expr_type(value)))
                            .collect(),
                        closed: true,
                        quantifiers: Vec::new(),
                    })
                }
                _ => None,
            };
        };
        let mut quantifiers = Vec::new();
        for _ in 0..MAX_ALIAS_STEPS {
            if let Some(unfolded) = unfold_opaque_alias(self.types, &ty) {
                ty = unfolded;
                continue;
            }
            collect_resolved_names(self.types, &ty, names, 0);
            if let IrType::Forall { vars, body, .. } = &*ty {
                quantifiers.push(vars.clone());
                ty = body.clone();
                continue;
            }
            return match &*ty {
                IrType::Record { fields, tail } => Some(Fields {
                    entries: fields
                        .iter()
                        .map(|(label, ty)| (label.clone(), Some(ty.clone())))
                        .collect(),
                    closed: tail.is_none(),
                    quantifiers,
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
        let mut names = BTreeSet::new();
        for value in [expr, left, right] {
            if let Some(ty) = self.effective_expr_type(value) {
                collect_resolved_names(self.types, &ty, &mut names, 0);
            }
        }
        let left = self.overlay_fields(left, "left operand", &mut names);
        let right = self.overlay_fields(right, "right operand", &mut names);
        let Some(mut result) = self.overlay_fields(expr, "result", &mut names) else {
            if self.in_part() {
                let why = "a record of two has a type that says no field";
                self.problems.push(why.into());
            }
            return;
        };
        let empty = || Fields {
            entries: BTreeMap::new(),
            closed: false,
            quantifiers: Vec::new(),
        };
        let mut left = left.unwrap_or_else(empty);
        let mut right = right.unwrap_or_else(empty);
        left.freshen(&mut names);
        right.freshen(&mut names);
        result.freshen(&mut names);
        if result.closed {
            for label in left
                .entries
                .keys()
                .filter(|label| !right.entries.contains_key(*label))
                .chain(right.entries.keys())
            {
                if !result.entries.contains_key(label) {
                    self.problems.push(format!(
                        "`{}` record overlay annotation omits guaranteed field `{label}`",
                        self.module
                    ));
                }
            }
        }
        let mut left_checks = Vec::new();
        let mut right_checks = Vec::new();
        for (label, expected) in &result.entries {
            let source = if let Some(actual) = right.entries.get(label) {
                Some((&right, actual, &mut right_checks))
            } else if right.closed {
                left.entries
                    .get(label)
                    .map(|actual| (&left, actual, &mut left_checks))
            } else {
                None
            };
            match source {
                Some((source, actual, checks)) => {
                    if let (Some(expected), Some(actual)) = (expected, actual) {
                        if source.quantifiers.is_empty() && result.quantifiers.is_empty() {
                            self.expect_agree(
                                expected,
                                actual,
                                &format!("record overlay field `{label}`"),
                            );
                        } else {
                            checks.push((label.clone(), expected.clone(), actual.clone()));
                        }
                    }
                }
                None if (left.closed && right.closed) || self.in_part() => {
                    self.problems.push(format!(
                        "`{}` record overlay annotation has absent field `{label}`",
                        self.module
                    ));
                }
                None => {}
            }
        }
        // Match surviving fields together: one quantified variable must have
        // the same instantiation at every retained occurrence.
        for (source, checks) in [(&left, left_checks), (&right, right_checks)] {
            self.check_kept_fields(source, checks, &mut names);
        }
    }

    /// `checks` are fields of `source` that an overlay keeps: the label, the type in
    /// the overlay and the one in `source`.
    fn check_kept_fields(
        &mut self,
        source: &Fields,
        checks: Vec<(String, TypeRef, TypeRef)>,
        names: &mut BTreeSet<String>,
    ) {
        if checks.is_empty() {
            return;
        }
        let expected = project(
            checks
                .iter()
                .map(|(label, ty, _)| (label.clone(), ty.clone()))
                .collect(),
        );
        let actual = project(
            checks
                .into_iter()
                .map(|(label, _, ty)| (label, ty))
                .collect(),
        );
        let parameters: Vec<_> = source.quantifiers.iter().flatten().cloned().collect();
        if !matching::matches(self.types, &actual, &parameters, &expected, names, true) {
            self.problems.push(format!(
                "`{}` record overlay fields have type `{actual}`, expected `{expected}`",
                self.module
            ));
        }
    }
}

/// Compare outer type arguments consistently through a nested higher-rank callback.
pub(super) fn matches_nested_scheme(
    types: &super::decls::TypeIndex<'_>,
    source: &IrType,
    parameters: &[String],
    target: &IrType,
    in_data: bool,
) -> bool {
    let mut names = parameters.iter().cloned().collect();
    collect_resolved_names(types, source, &mut names, 0);
    collect_resolved_names(types, target, &mut names, 0);
    matching::matches(
        types,
        &TypeRef::new(source.clone()),
        parameters,
        &TypeRef::new(target.clone()),
        &mut names,
        in_data,
    )
}

fn project(fields: Vec<(String, TypeRef)>) -> TypeRef {
    TypeRef::new(IrType::Record { fields, tail: None })
}

fn collect_names(ty: &IrType, names: &mut BTreeSet<String>) {
    collect_resolved_names_inner(None, ty, names, &mut BTreeSet::new(), 0);
}

impl Fields {
    fn freshen(&mut self, names: &mut BTreeSet<String>) {
        let mut interner = TypeInterner::new();
        // Inner binders shadow outer binders; rename them first.
        for vars in self.quantifiers.iter_mut().rev() {
            let fresh: Vec<_> = vars
                .iter()
                .map(|name| (name.clone(), fresh_name(names)))
                .collect();
            let replacements: Vec<_> = fresh
                .iter()
                .map(|(old, new)| (old.as_str(), interner.var(new)))
                .collect();
            let substitutions: Vec<_> = replacements.iter().map(|(name, ty)| (*name, ty)).collect();
            for ty in self.entries.values_mut().flatten() {
                *ty = ty.substitute(&substitutions, &mut interner);
            }
            *vars = fresh.into_iter().map(|(_, new)| new).collect();
        }
    }
}

fn fresh_name(names: &mut BTreeSet<String>) -> String {
    let mut index = names.len();
    loop {
        let name = format!("$overlay{index}");
        if names.insert(name.clone()) {
            return name;
        }
        index += 1;
    }
}

fn collect_resolved_names(
    types: &super::decls::TypeIndex<'_>,
    ty: &IrType,
    names: &mut BTreeSet<String>,
    depth: usize,
) {
    collect_resolved_names_inner(Some(types), ty, names, &mut BTreeSet::new(), depth);
}

fn collect_resolved_names_inner(
    types: Option<&super::decls::TypeIndex<'_>>,
    ty: &IrType,
    names: &mut BTreeSet<String>,
    seen: &mut BTreeSet<TypeRef>,
    depth: usize,
) {
    if depth > MAX_ALIAS_STEPS || !seen.insert(TypeRef::new(ty.clone())) {
        return;
    }
    match ty {
        IrType::Var(name)
        | IrType::Record {
            tail: Some(name), ..
        } => {
            names.insert(name.clone());
        }
        IrType::Exists { binder, .. } => {
            names.insert(binder.clone());
        }
        IrType::Forall { vars, .. } => {
            names.extend(vars.iter().cloned());
        }
        _ => {}
    }
    if let Some(types) = types
        && let Some(unfolded) = unfold_opaque_alias(types, ty)
    {
        collect_resolved_names_inner(Some(types), &unfolded, names, seen, depth + 1);
    }
    ty.each_child(&mut |child| collect_resolved_names_inner(types, child, names, seen, depth + 1));
}
