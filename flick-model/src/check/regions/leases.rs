//! Leases (`docs/formal/regions.md` §2.1): the region of a parameter's `∀`
//! that bounds the parameter, as `ScopedRef.use` lends its value, and the
//! bounds by a region that `α ∈ X` does not discharge.

use crate::check::Checker;
use crate::syntax::Name;
use crate::types::{Caps, Kind, Scheme, Type, Var};

impl Checker<'_> {
    /// Whether a bound names a region, which `α ∈ X` does not discharge.
    pub(in crate::check) fn names_region(&self, c: &Caps) -> bool {
        self.zonk_caps(c).atoms.iter().any(|v| self.is_region(v))
    }

    /// Records as leases the regions a higher-rank parameter's `∀` binds
    /// that bound the parameter of its function `body`, as `ScopedRef.use`
    /// lends its value; one that bounds what a task gives back is an
    /// acquisition's.
    pub(in crate::check) fn note_leases(&mut self, body: &Type, s: &Scheme, rigid: &[Name]) {
        let Type::Fun(param, ..) = self.resolve(body) else {
            return;
        };
        // the parameter as written: resolving would look through its bound
        let (Type::Bounded(_, c) | Type::Captured(_, c)) = &*param else {
            return;
        };
        for ((_, k), r) in s.vars.iter().zip(rigid) {
            let region = Var::Named(r.clone());
            if *k == Kind::Region && c.atoms.contains(&region) {
                self.regions.leases.insert(region);
            }
        }
    }

    /// Whether `t` is a lease of a value that holds something: a value
    /// whose bound names the region of a parameter's `∀`.
    pub(in crate::check) fn lent(&self, t: &Type) -> bool {
        match self.follow(t) {
            Type::Bounded(inner, c) | Type::Captured(inner, c) => {
                (self.names_lease(&c) && !self.holds_nothing(&inner)) || self.lent(&inner)
            }
            _ => false,
        }
    }

    pub(super) fn names_lease(&self, c: &Caps) -> bool {
        self.zonk_caps(c)
            .atoms
            .iter()
            .any(|v| self.regions.leases.contains(v))
    }
}
