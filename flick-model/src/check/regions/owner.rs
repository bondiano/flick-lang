//! Storage only its owner may use, the owner element `o`: code that names a
//! local whose type reaches such storage, or a value of a type variable,
//! holds it, so its qualifier admits it. This is the premise of (Lam), (Fix)
//! and (Task) of the core: only `^{}` rules the element out, and a bare type
//! admits it (E1).

use std::collections::BTreeSet;
use std::rc::Rc;

use super::super::Checker;
use crate::subst::free_vars;
use crate::syntax::{Name, Term};
use crate::types::{Caps, Type, Var};

/// The rule of a hold that only the owner element of what code captures fills.
pub(in crate::check) const CAPTURE_OWNER: &str = "Cap-Owner";

impl Checker<'_> {
    /// The premise for code `body`, which binds `bound`, under the qualifier
    /// `allowed`: the locals it names are what it captures.
    pub(in crate::check) fn capture_owner(&mut self, body: &Term, bound: &[&Name], allowed: &Caps) {
        let names = free_vars(body);
        let mut seen: Vec<&Name> = Vec::new();
        let mut held = Vec::new();
        // the innermost local of a name is the one the body names
        for (n, s) in self.locals.iter().rev() {
            if !names.contains(n) || bound.contains(&n) || seen.contains(&n) {
                continue;
            }
            seen.push(n);
            held.push(if !s.vars.is_empty() {
                Type::Forall(Rc::new(s.clone()))
            } else if let Type::Captured(inner, row) = self.follow(&s.body)
                && matches!(*inner, Type::Fun(..))
            {
                // A captured callback stores its environment. Its parameter
                // and result variables still matter for Live, but they are
                // not values in that environment (reach_code).
                Type::Caps(row)
            } else {
                s.body.clone()
            });
        }
        if !held.is_empty() {
            self.hold(&held, &[], allowed, CAPTURE_OWNER);
        }
    }

    /// The qualifier of code `body` inferred with no expected type: an open
    /// row that grows to what it captures or joins with, closing to `∅` if
    /// nothing grows it.
    pub(in crate::check) fn inferred_qualifier(&mut self, body: &Term, bound: &[&Name]) -> Caps {
        let names = free_vars(body);
        let captures = (self.locals.iter()).any(|(n, _)| names.contains(n) && !bound.contains(&n));
        if !captures {
            return self.open_empty_qualifier();
        }
        let c = self.fresh_caps();
        self.capture_owner(body, bound, &c);
        c
    }

    /// An inferred qualifier for a value that holds nothing on its own.
    /// Close it to ∅ unless a join adds captures before settlement.
    pub(in crate::check) fn open_empty_qualifier(&mut self) -> Caps {
        let m = self.meta();
        self.inferred_caps.push(m);
        Caps::var(Var::Meta(m))
    }

    /// Code that captures a value of a type `generalized`, which becomes a
    /// variable of the scheme next, holds storage only its owner may use
    /// then: its qualifier, still open, takes the owner element now.
    pub(in crate::check) fn generalized_captures(&mut self, generalized: &BTreeSet<u32>) {
        for h in self.regions.holds.clone() {
            if h.rule != CAPTURE_OWNER {
                continue;
            }
            let mut metas = BTreeSet::new();
            for t in &h.held {
                self.metas(&self.zonk(t), &mut metas);
            }
            let waits = metas.iter().any(|m| {
                let slot = &self.slots[*m as usize];
                generalized.contains(m) && slot.level > self.level && slot.solved.is_none()
            });
            let allowed = self.zonk_caps(&h.allowed);
            if !waits || allowed.owner {
                continue;
            }
            let open = allowed.vars.iter().find_map(|v| match v {
                Var::Meta(m) if self.slots[*m as usize].solved.is_none() => Some(*m),
                _ => None,
            });
            if let Some(m) = open {
                let tail = self.meta();
                self.slots[tail as usize].level = self.slots[m as usize].level;
                let mut grow = Caps::owner();
                grow.vars.insert(Var::Meta(tail));
                // a row still open takes the element: it cannot fail
                let _ = self.bind_caps(m, grow);
            }
        }
    }

    /// What a capture hold holds of `held` and the bounded variables it
    /// reaches: the owner element, which a value of a type variable may
    /// stand for too, whatever its class constraints say (D1).
    pub(super) fn owner_held(&self, held: &Caps, bounded: &[(Var, Caps)]) -> Caps {
        let rigid = |v: &Var| matches!(v, Var::Named(_)) && !self.is_region(v);
        Caps {
            owner: held.owner
                || held.atoms.iter().any(rigid)
                || bounded.iter().any(|(v, _)| rigid(v)),
            ..Caps::default()
        }
    }
}
