//! `mut s`, the element of a row of services that needs local state in
//! region `s`, beside other services and an error row.

use super::STORAGE_MODULE;
use crate::diagnostics::codes;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::ty::{Effects, Norm, Row, Type};
use crate::types::unify::Store;
use crate::types::{Checker, Elem};

/// The label of `mut s` in a row of services.
pub(in crate::types) const STATE: &str = "$storage.State";

/// `mut s`, the element of a row of services that needs region `s`.
pub(in crate::types) fn state_entry(region: Type) -> (Elem, Type) {
    let state = Type::app(Type::con(STORAGE_MODULE, "State"), region);
    (Elem::named(STATE), state)
}

/// The region `s` of the element `mut s` of a row of services.
pub(in crate::types) fn state_region(element: &Type) -> Option<&Type> {
    match element {
        Type::App { head, arg } if matches!(head.as_ref(), Type::Con { module, name } if module == STORAGE_MODULE && name == "State") => {
            Some(arg)
        }
        _ => None,
    }
}

impl Effects {
    pub(in crate::types) fn local(region: Type) -> Self {
        let services = Type::Row(Row::closed(vec![state_entry(region)]));
        Self::new(services, Type::empty_row())
    }

    /// The region of the `mut s` element of the services, beside any others.
    pub(in crate::types) fn local_region(&self) -> Option<&Type> {
        if let Type::Row(row) = &self.services
            && let Some(Type::App { arg, .. }) = row.get(STATE)
        {
            return Some(arg);
        }
        None
    }

    /// The region of a local arrow, whose services are `mut s` alone and
    /// which may still fail with its errors: `->{mut s; E}`. What a call
    /// needs live is not a service.
    pub(crate) fn local_arrow(&self) -> Option<&Type> {
        match &self.services {
            Type::Row(row)
                if row.tail.is_none()
                    && row.entries.iter().filter(|(l, _)| *l != Elem::Live).count() == 1 =>
            {
                self.local_region()
            }
            _ => None,
        }
    }
}

/// `services` without the `mut s` element, which goes to its region's owner.
pub(in crate::types) fn without_state(services: &Type) -> Type {
    match services {
        Type::Row(row) if row.get(STATE).is_some() => {
            let mut row = row.clone();
            row.entries.retain(|(label, _)| label.name() != Some(STATE));
            Type::Row(row)
        }
        other => other.clone(),
    }
}

/// `services` with `mut region` removed, keeping any other services or tails.
pub(in crate::types) fn without_region_state(
    store: &Store,
    services: &Type,
    region: &Type,
) -> Type {
    let region = store.resolve(region);
    let mut norm = store.normalize(services);
    norm.entries.retain(|(label, ty)| {
        !(label.name() == Some(STATE)
            && state_region(ty).is_some_and(|r| store.resolve(r) == region))
    });
    norm.into_type()
}

/// The modules whose primitives are storage operations: local arrays, the
/// slots a buffer pool lends and the ranges of either.
const STORAGE_MODULES: [&str; 4] = [
    "Local.Array",
    "BufferPool",
    "Buffer.Range.Core",
    "Buffer.Stack",
];

impl Checker<'_> {
    /// The element of `declared` that has to allow `ty`, an element named
    /// `label`, and whether that choice is final.
    ///
    /// A `mut` block inside another, or in a function with `mut s`, runs with
    /// a `mut` element for each region, so the region of `ty` chooses. While a
    /// region is unknown the choice may still change. One that stays unknown
    /// belongs to no handle of these blocks: it takes the outermost region,
    /// which is open wherever the row is.
    pub(in crate::types) fn allowing<'n>(
        &self,
        declared: &'n Norm,
        label: &Elem,
        ty: &Type,
    ) -> Option<(&'n Type, bool)> {
        let found = declared.get(label)?;
        // an inner region stands before an outer one
        let mut states = (declared.entries.iter().rev())
            .filter(|(l, _)| l == label)
            .filter_map(|(_, t)| Some((t, self.store.resolve(state_region(t)?))));
        let Some(region) = state_region(ty).filter(|_| states.clone().nth(1).is_some()) else {
            return Some((found, true));
        };
        let region = self.store.resolve(region);
        if let Some((same, _)) = states.clone().find(|(_, r)| *r == region) {
            return Some((same, true));
        }
        let open = |r: &Type| matches!(r, Type::Meta(_));
        let later = states.find(|(_, r)| open(&region) || open(r));
        Some(later.map_or((found, true), |(state, _)| (state, false)))
    }

    /// Whether the foreign `decl` is a storage primitive: a binding of the
    /// reserved `flick:storage`, which only `STORAGE_MODULES` declare and
    /// which lowers to a storage operation, so its arrow may be a local one.
    pub(in crate::types) fn storage_primitive(&mut self, decl: &Node) -> bool {
        let binds = (decl.tokens().into_iter())
            .any(|t| t.kind == K::String && t.text(self.text) == "\"flick:storage\"");
        if binds && !STORAGE_MODULES.contains(&self.env.module.as_str()) {
            let message = "`flick:storage` is reserved for the storage primitives of the core";
            self.error(codes::F001, self.span(decl), message.to_owned());
        }
        binds
    }
}
