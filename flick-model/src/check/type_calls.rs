//! Calls of `type let`s in `≡`. A call is reduced before it is compared,
//! and never taken apart: a function may give one answer for many
//! arguments, so from `F a ≡ F b` nothing follows of `a` and `b`. A call
//! that waits, against a type that is not the same call, is decided once
//! the metas it waits for are solved, when the top-level definition is
//! finished; one still open then is an error, as is one at once that waits
//! only for rigid variables. A GADT branch learns nothing from such a call.

use std::collections::BTreeSet;
use std::mem;

use super::{Check, Checker, error};
use crate::translate::types::index::{GAP, INDEX, number, number_of};
use crate::type_let::Reducer;
use crate::types::{Type, Var};

/// The rule of a comparison with a call that cannot be decided.
const RULE: &str = "≡-Call";

impl Checker<'_> {
    /// `t` reduced at its head, if it is a call that runs.
    pub(super) fn reduce_call(&self, t: &Type) -> Option<Type> {
        if !matches!(t, Type::Stuck(..)) {
            return None;
        }
        let unfolded = |x: &Type| self.unfolded(x);
        let reducer = Reducer::new(&self.decls.type_lets, &unfolded);
        let next = reducer.head(t);
        // past its budget a call stays as written, or following it would not end
        (next != *t && !reducer.exhausted()).then_some(next)
    }

    /// `t` with its solved metas replaced and each call in it reduced.
    fn normal(&self, t: &Type) -> Type {
        let unfolded = |x: &Type| self.unfolded(x);
        Reducer::new(&self.decls.type_lets, &unfolded).normal(&self.zonk(t))
    }

    /// `τ ≡ τ'` of types followed at their heads, where one is a call, an
    /// index `Succ n` or a form the model does not have; `None` otherwise.
    pub(super) fn unify_calls(&mut self, a: &Type, b: &Type) -> Option<Check<()>> {
        for t in [a, b] {
            if let Type::Con(p) = t
                && &*p.module == GAP
            {
                return Some(error(
                    "Translation",
                    format!("{} has no λFlick form", p.name),
                ));
            }
        }
        // `Succ n ≡ k`: `Succ` builds the number after `n`
        for (x, y) in [(a, b), (b, a)] {
            if let Type::App(h, n) = x
                && **h == Type::con(INDEX, "Succ")
                && let Some(k) = number_of(y).filter(|k| *k > 0)
            {
                return Some(self.unify(n, &number(k - 1)));
            }
        }
        if !matches!(a, Type::Stuck(..)) && !matches!(b, Type::Stuck(..)) {
            return None;
        }
        // a meta is the call, unless the call waits for it
        let mut metas = BTreeSet::new();
        for (x, y) in [(a, b), (b, a)] {
            if let Type::Var(Var::Meta(m)) = x {
                self.metas(y, &mut metas);
                if !metas.contains(m) {
                    return None;
                }
            }
        }
        let (x, y) = (self.normal(a), self.normal(b));
        if x == y || self.refining {
            return Some(Ok(()));
        }
        // reduced in its parts, neither waits: the other rules compare them
        if !matches!(x, Type::Stuck(..)) && !matches!(y, Type::Stuck(..)) {
            return Some(self.unify(&x, &y));
        }
        metas.clear();
        self.metas(&x, &mut metas);
        self.metas(&y, &mut metas);
        if metas.is_empty() {
            return Some(undecided(&x, &y));
        }
        self.calls.push((x, y));
        Some(Ok(()))
    }

    /// Decides the comparisons with calls that waited, as far as their
    /// metas are solved now; one still open is an error.
    pub(super) fn settle_calls(&mut self) -> Check<()> {
        loop {
            let waiting = mem::take(&mut self.calls);
            let before = waiting.len();
            for (a, b) in waiting {
                self.unify(&a, &b)?;
            }
            if self.calls.is_empty() {
                return Ok(());
            }
            if self.calls.len() >= before {
                let (a, b) = &self.calls[0];
                return undecided(&self.zonk(a), &self.zonk(b));
            }
        }
    }
}

fn undecided(a: &Type, b: &Type) -> Check<()> {
    error(
        RULE,
        format!(
            "whether `{a}` is `{b}` waits for a type that stays unknown: a call of a `type let` is equal to a type only once it reduces"
        ),
    )
}
