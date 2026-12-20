use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{Arm, Pat, Stmt, TypeRef};

use super::{Encoder, count, list, literal, node, position};
use crate::ir::identity::cbor::CborValue;

#[derive(Clone, Copy)]
enum PatMode<'m> {
    /// Ordinary pattern outside `Pat::Or`: pushes binders left-to-right onto `locals`.
    Bind,
    /// Inside a `Pat::Or` alternative: maps each binder to its canonical left-to-right slot.
    OrSlot(&'m BTreeMap<String, u64>),
}

/// Collects the canonical left-to-right binder list of `pat`, verifying linearity
/// within every branch and identical logical binder sets across every `Pat::Or`.
pub(in crate::ir::identity) fn collect_pat_binders(pat: &Pat) -> Option<Vec<String>> {
    fn visit(pat: &Pat, out: &mut Vec<String>, seen: &mut BTreeSet<String>) -> Option<()> {
        match pat {
            Pat::Wild | Pat::Lit(_) => Some(()),
            Pat::Bind(name) => {
                if !seen.insert(name.clone()) {
                    return None;
                }
                out.push(name.clone());
                Some(())
            }
            Pat::Tuple(parts) | Pat::Con(_, parts) => {
                for part in parts {
                    visit(part, out, seen)?;
                }
                Some(())
            }
            Pat::List(parts, rest) => {
                for part in parts {
                    visit(part, out, seen)?;
                }
                if let Some(rest) = rest {
                    visit(rest, out, seen)?;
                }
                Some(())
            }
            Pat::Record(fields) => {
                for (_, part) in fields {
                    visit(part, out, seen)?;
                }
                Some(())
            }
            Pat::Or(alts) => {
                let first = alts.first()?;
                let first_binders = collect_pat_binders(first)?;
                let first_set: BTreeSet<&str> = first_binders.iter().map(String::as_str).collect();
                for alt in &alts[1..] {
                    let other_binders = collect_pat_binders(alt)?;
                    let other_set: BTreeSet<&str> =
                        other_binders.iter().map(String::as_str).collect();
                    if other_set != first_set {
                        return None;
                    }
                }
                for name in first_binders {
                    if !seen.insert(name.clone()) {
                        return None;
                    }
                    out.push(name);
                }
                Some(())
            }
            Pat::As(inner, name) => {
                visit(inner, out, seen)?;
                if !seen.insert(name.clone()) {
                    return None;
                }
                out.push(name.clone());
                Some(())
            }
        }
    }
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    visit(pat, &mut out, &mut seen)?;
    Some(out)
}

impl Encoder<'_> {
    pub(super) fn pattern(&mut self, pat: &Pat) -> Option<CborValue> {
        self.pattern_in(pat, PatMode::Bind)
    }

    fn pattern_in(&mut self, pat: &Pat, mode: PatMode<'_>) -> Option<CborValue> {
        Some(match pat {
            Pat::Wild => node(0, []),
            Pat::Bind(name) => match mode {
                PatMode::Bind => {
                    self.locals.push(name.clone());
                    node(1, [])
                }
                PatMode::OrSlot(slots) => {
                    let slot = *slots.get(name)?;
                    node(8, [CborValue::Unsigned(slot)])
                }
            },
            Pat::Lit(lit) => node(2, [literal(lit)?]),
            Pat::Tuple(parts) => node(3, [list(parts, |p| self.pattern_in(p, mode))?]),
            Pat::List(parts, rest) => node(
                4,
                [
                    list(parts, |p| self.pattern_in(p, mode))?,
                    rest.as_deref()
                        .map_or(Some(CborValue::Null), |p| self.pattern_in(p, mode))?,
                ],
            ),
            Pat::Record(fields) => node(
                5,
                [list(fields, |(name, p)| {
                    Some(CborValue::Array(vec![
                        name.as_str().into(),
                        self.pattern_in(p, mode)?,
                    ]))
                })?],
            ),
            Pat::Con(ctor, parts) => node(
                6,
                [
                    self.constructor(ctor)?,
                    list(parts, |p| self.pattern_in(p, mode))?,
                ],
            ),
            Pat::Or(alts) => {
                let canonical_binders = collect_pat_binders(pat)?;
                let binder_count = count(canonical_binders.len())?;
                match mode {
                    PatMode::Bind => {
                        let mut slots = BTreeMap::new();
                        for (index, name) in canonical_binders.iter().enumerate() {
                            slots.insert(name.clone(), u64::try_from(index).ok()?);
                        }
                        let encoded =
                            list(alts, |alt| self.pattern_in(alt, PatMode::OrSlot(&slots)))?;
                        self.locals.extend(canonical_binders);
                        node(7, [binder_count, encoded])
                    }
                    PatMode::OrSlot(slots) => {
                        let encoded =
                            list(alts, |alt| self.pattern_in(alt, PatMode::OrSlot(slots)))?;
                        node(7, [binder_count, encoded])
                    }
                }
            }
            Pat::As(inner, name) => {
                let inner_encoded = self.pattern_in(inner, mode)?;
                match mode {
                    PatMode::Bind => {
                        self.locals.push(name.clone());
                        node(9, [inner_encoded])
                    }
                    PatMode::OrSlot(slots) => {
                        let slot = *slots.get(name)?;
                        node(10, [inner_encoded, CborValue::Unsigned(slot)])
                    }
                }
            }
        })
    }

    pub(super) fn bindings(&mut self, entries: &[(String, TypeRef)]) -> Option<CborValue> {
        list(entries, |(name, ty)| {
            Some(CborValue::Array(vec![
                position(&self.locals, name)?,
                self.ty(ty)?,
            ]))
        })
    }

    pub(super) fn arm(&mut self, arm: &Arm) -> Option<CborValue> {
        self.with_locals(|this| {
            Some(CborValue::Array(vec![
                this.pattern(&arm.pat)?,
                this.bindings(&arm.binder_types)?,
                arm.guard
                    .as_ref()
                    .map_or(Some(CborValue::Null), |g| this.expr(g))?,
                this.expr(&arm.body)?,
            ]))
        })
    }

    pub(super) fn statement(&mut self, stmt: &Stmt) -> Option<CborValue> {
        Some(match stmt {
            Stmt::Let {
                pat,
                binder_types,
                value,
            } => {
                let rhs = self.expr(value)?;
                node(0, [self.pattern(pat)?, self.bindings(binder_types)?, rhs])
            }
            Stmt::Var { name, ty, value } => {
                let rhs = self.expr(value)?;
                self.locals.push(name.clone());
                node(1, [self.optional_type(ty.as_ref())?, rhs])
            }
            Stmt::Assign(name, rhs) => node(2, [position(&self.locals, name)?, self.expr(rhs)?]),
            Stmt::Expr(e) => node(3, [self.expr(e)?]),
            Stmt::Fun {
                name,
                rec,
                type_params,
                dicts,
                dict_constraints,
                ty,
                value,
            } => {
                if *rec {
                    self.locals.push(name.clone());
                }
                let encoded = self.with_type_vars(type_params, |this| {
                    let constraints = list(dict_constraints, |c| this.constraint(c))?;
                    let declared_ty = this.optional_type(ty.as_ref())?;
                    let body = this.with_givens(dicts, |this| this.expr(value))?;
                    Some(node(
                        4,
                        [
                            (*rec).into(),
                            count(type_params.len())?,
                            count(dicts.len())?,
                            constraints,
                            declared_ty,
                            body,
                        ],
                    ))
                })?;
                if !*rec {
                    self.locals.push(name.clone());
                }
                encoded
            }
        })
    }
}
