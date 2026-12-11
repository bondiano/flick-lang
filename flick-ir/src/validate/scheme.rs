//! Scheme-instantiation matching for IR types, including open record tails.

use std::collections::BTreeMap;

use super::agree::{record_field_pair, types_agree_env, unfold_opaque_alias};
use super::decls::TypeIndex;
use crate::{IrType, TypeRef};

/// Whether `actual` is a valid instantiation of `scheme` quantified over `params`.
pub(super) fn matches_scheme(
    types: &TypeIndex<'_>,
    scheme: &IrType,
    params: &[String],
    actual: &IrType,
    allow_var_refinement: bool,
    in_data: bool,
) -> bool {
    let mut matcher = SchemeMatcher {
        types,
        params,
        subst: SchemeBindings::default(),
        allow_var_refinement,
    };
    matcher.match_rec(scheme, actual, in_data)
        || (matcher.subst.needs_scoped_match
            && super::records::matches_nested_scheme(types, scheme, params, actual, in_data))
}

struct TailBinding<'a> {
    known: &'a [(String, TypeRef)],
    rest_fields: Vec<(&'a str, &'a TypeRef)>,
    rest_tail: Option<&'a str>,
}

#[derive(Default)]
struct SchemeBindings<'a> {
    values: BTreeMap<&'a str, &'a IrType>,
    tails: BTreeMap<&'a str, Vec<TailBinding<'a>>>,
    needs_scoped_match: bool,
}

fn tail_binding_from_type(ty: &IrType) -> Option<TailBinding<'_>> {
    match ty {
        IrType::Record { fields, tail } => Some(TailBinding {
            known: &[],
            rest_fields: fields.iter().map(|(l, t)| (l.as_str(), t)).collect(),
            rest_tail: tail.as_deref(),
        }),
        IrType::Var(v) => Some(TailBinding {
            known: &[],
            rest_fields: Vec::new(),
            rest_tail: Some(v.as_str()),
        }),
        _ => None,
    }
}

fn tail_bindings_agree(
    types: &TypeIndex<'_>,
    a: &TailBinding<'_>,
    b: &TailBinding<'_>,
    allow_var_refinement: bool,
) -> bool {
    if a.rest_tail != b.rest_tail {
        return false;
    }
    let shadowed = |label: &str| {
        a.known.iter().any(|(l, _)| l == label) || b.known.iter().any(|(l, _)| l == label)
    };
    for &(label, ty_a) in &a.rest_fields {
        if shadowed(label) {
            continue;
        }
        let Some(&(_, ty_b)) = b.rest_fields.iter().find(|&&(l, _)| l == label) else {
            return false;
        };
        if !types_agree_env(types, ty_a, ty_b, &[], allow_var_refinement, true, 0) {
            return false;
        }
    }
    for &(label, _) in &b.rest_fields {
        if shadowed(label) {
            continue;
        }
        if !a.rest_fields.iter().any(|&(l, _)| l == label) {
            return false;
        }
    }
    true
}

struct SchemeMatcher<'a, 'p> {
    types: &'p TypeIndex<'p>,
    params: &'p [String],
    subst: SchemeBindings<'a>,
    allow_var_refinement: bool,
}

impl<'a> SchemeMatcher<'a, '_> {
    fn is_param(&self, name: &str) -> bool {
        self.params.iter().any(|p| p == name)
    }

    fn bind_var(&mut self, name: &'a str, actual: &'a IrType, in_data: bool) -> bool {
        if let Some(prev) = self.subst.values.get(name) {
            return types_agree_env(
                self.types,
                prev,
                actual,
                &[],
                self.allow_var_refinement,
                in_data,
                0,
            );
        }
        if let Some(existing_tails) = self.subst.tails.get(name) {
            let Some(binding) = tail_binding_from_type(actual) else {
                return false;
            };
            if !existing_tails.iter().all(|prev| {
                tail_bindings_agree(self.types, prev, &binding, self.allow_var_refinement)
            }) {
                return false;
            }
        }
        self.subst.values.insert(name, actual);
        true
    }

    fn match_open_record(
        &mut self,
        f1: &'a [(String, TypeRef)],
        tail: &'a str,
        f2: &'a [(String, TypeRef)],
        t2: Option<&'a str>,
    ) -> bool {
        for (l1, ty1) in f1 {
            let Some((_, ty2)) = f2.iter().find(|(l2, _)| l2 == l1) else {
                return false;
            };
            if !self.match_rec(ty1, ty2, true) {
                return false;
            }
        }
        let rest_fields = f2
            .iter()
            .filter(|(l2, _)| !f1.iter().any(|(l1, _)| l1 == l2))
            .map(|(l2, ty2)| (l2.as_str(), ty2))
            .collect();
        let binding = TailBinding {
            known: f1,
            rest_fields,
            rest_tail: t2,
        };
        if let Some(prev_val) = self.subst.values.get(tail) {
            let Some(prev_binding) = tail_binding_from_type(prev_val) else {
                return false;
            };
            if !tail_bindings_agree(
                self.types,
                &prev_binding,
                &binding,
                self.allow_var_refinement,
            ) {
                return false;
            }
        }
        let entry = self.subst.tails.entry(tail).or_default();
        if !entry
            .iter()
            .all(|prev| tail_bindings_agree(self.types, prev, &binding, self.allow_var_refinement))
        {
            return false;
        }
        entry.push(binding);
        true
    }

    fn match_rec(&mut self, scheme: &'a IrType, actual: &'a IrType, in_data: bool) -> bool {
        if let IrType::Var(v) = scheme
            && self.is_param(v)
        {
            return self.bind_var(v, actual, in_data);
        }
        if self.allow_var_refinement && matches!(actual, IrType::Var(_)) {
            return true;
        }
        if let Some((x, y)) = record_field_pair(self.types, scheme, actual) {
            return self.match_rec(x, y, true);
        }
        match (scheme, actual) {
            (IrType::Forall { .. }, IrType::Forall { .. })
                if !self.params.is_empty() && !self.allow_var_refinement =>
            {
                // A substitution for an outer parameter must agree inside and
                // outside the callback, and must not capture a callback binder.
                self.subst.needs_scoped_match = true;
                false
            }
            (
                IrType::Named {
                    module: m1,
                    name: n1,
                    args: a1,
                },
                IrType::Named {
                    module: m2,
                    name: n2,
                    args: a2,
                },
            ) => {
                m1 == m2
                    && n1 == n2
                    && a1.len() == a2.len()
                    && a1.iter().zip(a2).all(|(x, y)| self.match_rec(x, y, true))
            }
            (IrType::Var(v1), IrType::Var(v2)) => v1 == v2,
            (
                IrType::Fun {
                    param: p1,
                    stage: s1,
                    result: r1,
                },
                IrType::Fun {
                    param: p2,
                    stage: s2,
                    result: r2,
                },
            ) => {
                (in_data || s1 == s2)
                    && self.match_rec(p1, p2, in_data)
                    && self.match_rec(r1, r2, in_data)
            }
            (IrType::Tuple(t1), IrType::Tuple(t2)) => {
                t1.len() == t2.len() && t1.iter().zip(t2).all(|(x, y)| self.match_rec(x, y, true))
            }
            (
                IrType::Record {
                    fields: f1,
                    tail: Some(t),
                },
                IrType::Record {
                    fields: f2,
                    tail: t2,
                },
            ) if self.is_param(t) => self.match_open_record(f1, t, f2, t2.as_deref()),
            (
                IrType::Record {
                    fields: f1,
                    tail: t1,
                },
                IrType::Record {
                    fields: f2,
                    tail: t2,
                },
            ) => {
                t1 == t2
                    && f1.len() == f2.len()
                    && f1
                        .iter()
                        .zip(f2)
                        .all(|((l1, ty1), (l2, ty2))| l1 == l2 && self.match_rec(ty1, ty2, true))
            }
            (IrType::App { head, .. }, _) if matches!(&**head, IrType::Var(v) if self.is_param(v)) => {
                true
            }
            (IrType::App { head: h1, args: a1 }, IrType::App { head: h2, args: a2 }) => {
                self.match_rec(h1, h2, in_data)
                    && a1.len() == a2.len()
                    && a1.iter().zip(a2).all(|(x, y)| self.match_rec(x, y, true))
            }
            _ => self.match_fallback(scheme, actual, in_data),
        }
    }

    fn match_fallback(&mut self, scheme: &'a IrType, actual: &'a IrType, in_data: bool) -> bool {
        if types_agree_env(
            self.types,
            scheme,
            actual,
            &[],
            self.allow_var_refinement,
            in_data,
            0,
        ) {
            return true;
        }
        if !self.params.is_empty()
            && !self.allow_var_refinement
            && (unfold_opaque_alias(self.types, scheme).is_some()
                || unfold_opaque_alias(self.types, actual).is_some())
        {
            self.subst.needs_scoped_match = true;
        }
        false
    }
}
