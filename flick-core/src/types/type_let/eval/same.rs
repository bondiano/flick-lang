//! Whether two calls that wait are one call. A function gives one answer for
//! one argument, so two calls of it are equal when their arguments are; an
//! argument is reduced here to be compared, though the call never asked for
//! it. An expression that waits is compared by its parts, wherever it was
//! written: a name around it stands for its value, and a name it binds for a
//! new variable, the same one on both sides.

use std::borrow::Cow;

use flick_ir::{apply_order, sort_indices};

use super::{Fuel, STEPS, Stop, suspend};
use crate::types::Checker;
use crate::types::ty::{Fun, Index, Term, Type};
use crate::types::type_let::is_call;

impl Checker<'_> {
    /// Whether two calls are the same call. The comparison has a budget of
    /// its own, so nothing checked before it changes the answer.
    pub(in crate::types) fn same_call(&self, a: &Type, b: &Type) -> Result<bool, Stop> {
        if !is_call(a) || !is_call(b) {
            return Ok(false);
        }
        self.same_normal(a, b, &mut Fuel::new(STEPS))
    }

    /// Whether `a` and `b` have one normal form. What is outside the domain
    /// of an operation has none, and is compared as it stands.
    fn same_normal(&self, a: &Type, b: &Type, fuel: &mut Fuel<'_>) -> Result<bool, Stop> {
        if a == b {
            return Ok(true);
        }
        let mut normal = |ty: &Type| match self.normalize_index(ty, fuel) {
            Err(Stop::Domain(_) | Stop::Limit(_)) => Ok(ty.clone()),
            normal => normal,
        };
        let (a, b) = (normal(a)?, normal(b)?);
        self.same_form(&a, &b, fuel)
    }

    fn same_form(&self, a: &Type, b: &Type, fuel: &mut Fuel<'_>) -> Result<bool, Stop> {
        fuel.step()?;
        fuel.enter_depth()?;
        let same = self.same_parts(a, b, fuel);
        fuel.leave_depth();
        same
    }

    fn same_parts(&self, a: &Type, b: &Type, fuel: &mut Fuel<'_>) -> Result<bool, Stop> {
        if a == b {
            return Ok(true);
        }
        if let (Type::Index(x), Type::Index(y)) = (a, b)
            && let (Index::Apply { fun: f, args: xs }, Index::Apply { fun: g, args: ys }) =
                (&**x, &**y)
        {
            if xs.len() != ys.len() || !self.same_fun(f, g, fuel)? {
                return Ok(false);
            }
            for (x, y) in xs.iter().zip(ys) {
                if !self.same_normal(x, y, fuel)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        // an opaque alias may name itself in its module, so it stays a name
        let (x, y) = (self.unfold_aliases(a, true), self.unfold_aliases(b, true));
        if matches!((&x, &y), (Cow::Owned(_), _) | (_, Cow::Owned(_))) {
            return self.same_normal(&x, &y, fuel);
        }
        let ((shape, xs), (other, ys)) = (self.taken_apart(a), self.taken_apart(b));
        if shape != other {
            return Ok(false);
        }
        for (x, y) in xs.iter().zip(&ys) {
            if !self.same_form(x, y, fuel)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// What `ty` is without its parts, and the parts.
    fn taken_apart(&self, ty: &Type) -> (Type, Vec<Type>) {
        let mut parts = Vec::new();
        let shape = self.one_row(Cow::Borrowed(ty)).map_children(&mut |part| {
            parts.push(part.clone());
            Type::Error
        });
        (shape, parts)
    }

    /// `ty`, but a row as the one form of all the ways to write it.
    fn one_row<'t>(&self, ty: Cow<'t, Type>) -> Cow<'t, Type> {
        if !matches!(*ty, Type::Row(_) | Type::Union(..) | Type::Without { .. }) {
            return ty;
        }
        let mut row = self.store.normalize(&ty);
        let shown: Vec<String> = row.tails.iter().map(|t| self.show(t)).collect();
        let order = sort_indices(shown.len(), &|i, j| shown[i].cmp(&shown[j]));
        apply_order(&mut row.tails, order);
        Cow::Owned(row.into_type())
    }

    /// `ty` as calls that are one call show it alike: without aliases, and
    /// each row in one form.
    #[cfg(not(target_arch = "wasm32"))]
    pub(in crate::types) fn spelled_out(&self, ty: &Type) -> Type {
        let head = |t: &Type| self.one_row(self.unfold_aliases(t, true)).into_owned();
        self.expand_all(ty, &head, &mut Vec::new())
    }

    fn same_fun(&self, f: &Fun, g: &Fun, fuel: &mut Fuel<'_>) -> Result<bool, Stop> {
        match (expression(f), expression(g)) {
            (Some((left, d)), Some((right, e))) => self.same_term((&left, d), (&right, e), fuel),
            _ => Ok(f == g),
        }
    }

    /// Whether two expressions, each with the values of the names around
    /// it, have the same form and parts of the same normal forms.
    fn same_term(
        &self,
        (left, env): (&Term, &[Type]),
        (right, other_env): (&Term, &[Type]),
        fuel: &mut Fuel<'_>,
    ) -> Result<bool, Stop> {
        // no name of the source, and no one of an expression around this one
        let level = fuel.depth;
        let mut same = |x: &Term, y: &Term, binds: usize| {
            let bound = (0..binds).map(|i| Type::Var(format!("\\{level}.{i}")));
            let bound: Vec<Type> = bound.collect();
            let x = suspend(x, &[env, &bound].concat(), fuel)?;
            let y = suspend(y, &[other_env, &bound].concat(), fuel)?;
            self.same_normal(&x, &y, fuel)
        };
        Ok(match (left, right) {
            (Term::Lam(f), Term::Lam(g)) => {
                f.pat == g.pat && same(&f.body, &g.body, f.pat.binds())?
            }
            (Term::App(f, x), Term::App(g, y)) => same(f, g, 0)? && same(x, y, 0)?,
            (Term::If(cond, x, y), Term::If(other, z, w)) => {
                same(cond, other, 0)? && same(x, z, 0)? && same(y, w, 0)?
            }
            (Term::Match(x, arms), Term::Match(y, others)) => {
                if arms.len() != others.len() || !same(x, y, 0)? {
                    return Ok(false);
                }
                for ((pat, x), (other, y)) in arms.iter().zip(others) {
                    if pat != other || !same(x, y, pat.binds())? {
                        return Ok(false);
                    }
                }
                true
            }
            (Term::Local(pat, x, rest), Term::Local(other, y, end)) => {
                pat == other && same(x, y, 0)? && same(rest, end, pat.binds())?
            }
            (Term::Op(op, a, b, kind), Term::Op(other, c, d, of)) => {
                op == other && kind == of && same(a, c, 0)? && same(b, d, 0)?
            }
            // a value at hand, or data of parts that wait on their own
            _ => false,
        })
    }
}

/// The expression a function keeps, with the values of the names around it.
fn expression(fun: &Fun) -> Option<(Cow<'_, Term>, &[Type])> {
    match fun {
        Fun::Thunk { term, env } => Some((Cow::Borrowed(&**term), env)),
        Fun::Closure { lam, env } => Some((Cow::Owned(Term::Lam(lam.clone())), env)),
        _ => None,
    }
}
