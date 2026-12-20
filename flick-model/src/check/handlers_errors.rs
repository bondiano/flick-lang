//! Error-arm typing for `try … with`, including multi-error or-patterns.

use std::collections::BTreeMap;

use super::{Check, Checker, error};
use crate::syntax::{Arm, Name, Pat, Path};
use crate::types::{Row, Type};

impl Checker<'_> {
    /// The arms of a `try`, or of a handler for its body's errors, at the
    /// result `t`: what of `raised` no arm without `when` covers, and the
    /// rows the arms `x` and `_` take the errors at.
    pub(super) fn error_arms(
        &mut self,
        arms: &[Arm],
        raised: &Row,
        t: &Type,
    ) -> Check<(Row, Vec<Row>)> {
        let mut handled = Row::none();
        let mut all = false;
        let mut caught = Vec::new();
        for arm in arms {
            let (core_pat, outer_aliases) = unwrap_as_outer(&arm.pat);
            let mut alts = Vec::new();
            flatten_or_pats(core_pat, &mut alts);
            if alts.len() <= 1 {
                let head = alts.first().copied().unwrap_or(core_pat);
                let (head, _) = unwrap_as_outer(head);
                let theta = match head {
                    Pat::Var(_) | Pat::Wild => {
                        all |= arm.guard.is_none();
                        let row = self.caught_row();
                        caught.push(row.clone());
                        Type::Errors(row)
                    }
                    Pat::Con(c, _) if self.decls.errors.contains(&c.ty) => {
                        let ctor = self.constructor(&c.ty.module, &c.name)?;
                        let e = result_of(ctor);
                        if arm.guard.is_none()
                            && self.exhaustive(&e, &[&arm.pat])?
                            && let Some((name, args)) = self.error_of(&e)
                        {
                            handled.elems.insert(name, args);
                        }
                        e
                    }
                    _ => return error("Try", "a handler pattern is not an error (`FLICK-E007`)"),
                };
                self.arm(arm, &theta, t)?;
                continue;
            }
            self.multi_error_arm(
                arm,
                &alts,
                &outer_aliases,
                t,
                &mut handled,
                &mut all,
                &mut caught,
            )?;
        }
        for row in &caught {
            self.within(raised, row)?;
        }
        let rest = if all {
            Row::none()
        } else {
            self.minus(raised, &handled)?
        };
        Ok((rest, caught))
    }

    #[allow(clippy::too_many_arguments)]
    fn multi_error_arm(
        &mut self,
        arm: &Arm,
        alts: &[&Pat],
        outer_aliases: &[&Name],
        t: &Type,
        handled: &mut Row,
        all: &mut bool,
        caught: &mut Vec<Row>,
    ) -> Check<()> {
        let mut bound: Option<Vec<(Name, Type)>> = None;
        let mut groups: BTreeMap<Path, (Type, Vec<&Pat>)> = BTreeMap::new();
        let mut arm_all = false;
        for &alt in alts {
            let (head, _) = unwrap_as_outer(alt);
            let theta = match head {
                Pat::Var(_) | Pat::Wild => {
                    arm_all = true;
                    let row = self.caught_row();
                    caught.push(row.clone());
                    Type::Errors(row)
                }
                Pat::Con(c, _) if self.decls.errors.contains(&c.ty) => {
                    let ctor = self.constructor(&c.ty.module, &c.name)?;
                    let e = result_of(ctor);
                    if let Some((name, _)) = self.error_of(&e) {
                        match groups.get_mut(&name) {
                            Some((prev, pats)) => {
                                self.unify(&e, prev)?;
                                pats.push(alt);
                            }
                            None => {
                                groups.insert(name, (e.clone(), vec![alt]));
                            }
                        }
                    }
                    e
                }
                _ => return error("Try", "a handler pattern is not an error (`FLICK-E007`)"),
            };
            let alt_bound = self.pattern(alt, &theta)?;
            match &bound {
                None => bound = Some(alt_bound),
                Some(first) => {
                    if first.len() != alt_bound.len() {
                        return error(
                            "Pattern",
                            "alternatives of an or-pattern bind different names",
                        );
                    }
                    for (name, ty) in &alt_bound {
                        let Some((_, first_ty)) = first.iter().find(|(n, _)| n == name) else {
                            return error(
                                "Pattern",
                                format!("alternative binds `{name}` not bound by the first"),
                            );
                        };
                        self.unify(ty, first_ty)?;
                    }
                }
            }
        }
        let mut all_bound = bound.unwrap_or_default();
        if !outer_aliases.is_empty() {
            let alias_ty = if arm_all {
                let row = self.caught_row();
                caught.push(row.clone());
                Type::Errors(row)
            } else if groups.len() == 1 {
                groups.values().next().expect("single group").0.clone()
            } else {
                let mut row = Row::none();
                for (e, _) in groups.values() {
                    if let Some((name, args)) = self.error_of(e) {
                        row.elems.insert(name, args);
                    }
                }
                Type::Errors(row)
            };
            for &alias in outer_aliases {
                if all_bound.iter().any(|(n, _)| n == alias) {
                    return error("Pattern", format!("`{alias}` is bound twice"));
                }
                all_bound.push((alias.clone(), alias_ty.clone()));
            }
        }
        self.arm_with_bound(arm, all_bound, t)?;
        if arm.guard.is_none() {
            *all |= arm_all;
            for (_, (e, pats)) in groups {
                if self.exhaustive(&e, &pats)?
                    && let Some((name, args)) = self.error_of(&e)
                {
                    handled.elems.insert(name, args);
                }
            }
        }
        Ok(())
    }
}

/// Peels outer `Pat::As` wrappers, returning `(inner, aliases)` inner-to-outer.
fn unwrap_as_outer(mut p: &Pat) -> (&Pat, Vec<&Name>) {
    let mut aliases = Vec::new();
    while let Pat::As(inner, name) = p {
        aliases.push(name);
        p = inner;
    }
    aliases.reverse();
    (p, aliases)
}

/// Flattens nested `Pat::Or` alternatives into `out`.
fn flatten_or_pats<'a>(p: &'a Pat, out: &mut Vec<&'a Pat>) {
    match p {
        Pat::Or(ps) => {
            for alt in ps.iter() {
                flatten_or_pats(alt, out);
            }
        }
        _ => out.push(p),
    }
}

/// `T ᾱ` of `τ₁ →P … →P T ᾱ`.
pub(super) fn result_of(mut t: Type) -> Type {
    while let Type::Fun(_, _, r) = t {
        t = (*r).clone();
    }
    t
}
