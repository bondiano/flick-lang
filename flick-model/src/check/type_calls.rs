//! Calls of `type let`s, closures, thunks, and primitives in `≡`.
//!
//! Calls are normalized before comparison and are never decomposed (from
//! `F a ≡ F b` nothing follows of `a` and `b`); two waiting calls of one
//! function are equal when their arguments are. Domain stops (`Stop::Domain`)
//! and budget/limit exhaustion (`Stop::Budget`, `Stop::Limit`) fail immediately
//! prior to reflexivity (`Patch Int ≡ Patch Int` is rejected). A waiting
//! `Row.*` or `Symbol.*` primitive call equals only the same call and fails at
//! once on any other comparison rather than deferring an obligation.

use std::collections::BTreeSet;
use std::mem;

use flick_core::types as fc;

use super::{Check, Checker, error};
use crate::translate::types::index::{GAP, INDEX, number, number_of};
use crate::type_let::{Fun, Reducer, Stop, is_neutral};
use crate::types::{Type, Var};

/// Rule label for undecided, domain-rejected, or exhausted type-level calls.
const RULE: &str = "≡-Call";

impl Checker<'_> {
    /// `t` reduced at its head, if it is a call that advances within budget.
    pub(super) fn reduce_call(&self, t: &Type) -> Option<Type> {
        if !matches!(t, Type::Stuck(..)) {
            return None;
        }
        let unfolded = |x: &Type| self.unfolded(x);
        let reducer = Reducer::new(&self.decls.type_lets, &unfolded);
        match reducer.head(t) {
            Ok(next) if next != *t => Some(next),
            _ => None,
        }
    }

    /// `t` with solved metas replaced and every non-waiting call normalized.
    fn try_normal(&self, t: &Type) -> Result<Type, Stop> {
        let unfolded = |x: &Type| self.unfolded(x);
        Reducer::new(&self.decls.type_lets, &unfolded).normal(&self.zonk(t))
    }

    /// Whether two waiting calls are one call, by a reduction of its own.
    fn same_call(&self, a: &Type, b: &Type) -> bool {
        let unfolded = |x: &Type| self.unfolded(x);
        Reducer::new(&self.decls.type_lets, &unfolded).same_call(a, b) == Ok(true)
    }

    /// `τ ≡ τ'` of head-followed types where at least one is a call, an index
    /// `Succ n`, or a translation gap; `None` otherwise.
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
        // `Succ n ≡ k`: `Succ` builds the number after `n`.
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
        let x = match self.try_normal(a) {
            Ok(x) => x,
            Err(stop) => return Some(stop_error(&stop)),
        };
        let y = match self.try_normal(b) {
            Ok(y) => y,
            Err(stop) => return Some(stop_error(&stop)),
        };
        // A bare meta unifies with a well-formed waiting call unless occurs-check fails.
        let mut metas = BTreeSet::new();
        for (side, other) in [(&x, &y), (&y, &x)] {
            if let Type::Var(Var::Meta(m)) = side {
                self.metas(other, &mut metas);
                if !metas.contains(m) {
                    return None;
                }
            }
        }
        if x == y || self.refining || self.same_call(&x, &y) {
            return Some(Ok(()));
        }
        // Neither side is a waiting `Stuck` at its head: delegate to ordinary unification.
        if !matches!(x, Type::Stuck(..)) && !matches!(y, Type::Stuck(..)) {
            return Some(self.unify(&x, &y));
        }
        // A waiting `Row.*` / `Symbol.*` primitive call equals only itself and
        // fails at once against anything else rather than deferring.
        if (is_waiting_row_call(&x) || is_waiting_row_call(&y))
            && (is_neutral(&x) || is_neutral(&y))
        {
            return Some(self.mismatch(&x, &y));
        }
        // Unsaturated closures/builtins are values, not waiting neutral calls.
        if !is_neutral(&x) && !is_neutral(&y) {
            return Some(self.mismatch(&x, &y));
        }
        metas.clear();
        self.metas(&x, &mut metas);
        self.metas(&y, &mut metas);
        if metas.is_empty() {
            return Some(undecided(&x, &y));
        }
        self.calls.push((x, y, self.branch_givens()));
        Some(Ok(()))
    }

    /// Re-evaluates deferred call equalities as metas are solved, each under
    /// the facts of the branch it arose in; any remaining undecided obligation
    /// fails.
    pub(super) fn settle_calls(&mut self) -> Check<()> {
        loop {
            let waiting = mem::take(&mut self.calls);
            let before = waiting.len();
            for (a, b, facts) in waiting {
                self.under_givens(&facts, |c| c.unify(&a, &b))?;
            }
            if self.calls.is_empty() {
                return Ok(());
            }
            if self.calls.len() >= before {
                let (a, b, _) = &self.calls[0];
                return undecided(&self.zonk(a), &self.zonk(b));
            }
        }
    }
}

fn is_waiting_row_call(t: &Type) -> bool {
    matches!(t, Type::Stuck(Fun::Builtin(fc::Builtin::Row(_)), _)) && is_neutral(t)
}

fn stop_error(stop: &Stop) -> Check<()> {
    match stop {
        Stop::Domain(why) => error(RULE, format!("type-level call outside its domain: {why}")),
        Stop::Budget => error(
            RULE,
            "type-level reduction exceeded its step or depth budget",
        ),
        Stop::Limit(why) => error(RULE, format!("type-level reduction exceeded limit: {why}")),
        Stop::Stuck => error(RULE, "type-level call stayed waiting"),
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
