//! `mut s`, the element of a row of services that needs local state in
//! region `s`, beside other services and an error row.

use super::STORAGE_MODULE;
use crate::types::Elem;
use crate::types::ty::{Effects, Row, Type};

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
    pub(in crate::types) fn local_arrow(&self) -> Option<&Type> {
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
