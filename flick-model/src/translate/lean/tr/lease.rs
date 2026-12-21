//! Leases in the translation: the value a region of a parameter's `∀`
//! lends its callback (rule 8 of `docs/formal/elaboration.md`, the scheme generator).

use flick_core::types::{self as fc, Kind};

use super::{Skip, Tr, Ty, app};

/// The binders among `names` of the `∀` `t` that are regions.
pub(super) fn regions_of(t: &fc::Type, names: &[String]) -> Vec<String> {
    let fc::Type::Forall { vars, .. } = t else {
        return Vec::new();
    };
    (vars.iter())
        .filter(|v| matches!(v.kind, Kind::Region) && names.contains(&v.name))
        .map(|v| v.name.clone())
        .collect()
}

impl Tr {
    /// The parameter of an arrow under a `∀` with the regions `leases`: a
    /// value one of them bounds alone is lent, `lease t a` for `a^{t}`, as
    /// `ScopedRef.use` lends its value to its callback. `None` translates it
    /// as any type.
    pub(super) fn lease(
        &mut self,
        param: &fc::Type,
        leases: &[String],
        neg: bool,
    ) -> Result<Option<Ty>, Skip> {
        let (fc::Type::Bounded { ty, captures } | fc::Type::Captured { ty, captures, .. }) = param
        else {
            return Ok(None);
        };
        let mut atoms = Vec::new();
        self.atoms(captures, &mut atoms)?;
        match &atoms[..] {
            [t] if leases.contains(t) => {
                let lease = self.con("lease".into());
                let a = self.ty(ty, neg)?;
                Ok(Some(app(lease, [Ty::Var(t.clone()), a])))
            }
            _ => Ok(None),
        }
    }
}
