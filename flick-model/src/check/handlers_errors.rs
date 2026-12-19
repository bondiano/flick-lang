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
            let mut alts = Vec::new();
            flatten_or_pats(&arm.pat, &mut alts);
            if alts.len() <= 1 {
                let theta = match alts.first().copied().unwrap_or(&arm.pat) {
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
            self.multi_error_arm(arm, &alts, t, &mut handled, &mut all, &mut caught)?;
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

    fn multi_error_arm(
        &mut self,
        arm: &Arm,
        alts: &[&Pat],
        t: &Type,
        handled: &mut Row,
        all: &mut bool,
        caught: &mut Vec<Row>,
    ) -> Check<()> {
        let mut bound: Option<Vec<(Name, Type)>> = None;
        let mut groups: BTreeMap<Path, (Type, Vec<&Pat>)> = BTreeMap::new();
        let mut arm_all = false;
        for &alt in alts {
            let theta = match alt {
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
        self.arm_with_bound(arm, bound.unwrap_or_default(), t)?;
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
