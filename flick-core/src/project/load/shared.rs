//! Interfaces that many modules of a run read.

use std::ops::Deref;
use std::ptr;
use std::sync::Arc;

use crate::resolve::Interface;

/// An interface as its readers hold it: a built-in one where the compiler
/// keeps it, any other counted, so neither is copied for each reader.
#[derive(Clone)]
pub(super) enum Shared {
    BuiltIn(&'static Interface),
    Counted(Arc<Interface>),
}

impl Shared {
    /// Whether both are one interface in memory, so equal without a look.
    pub(super) fn same_place(&self, other: &Self) -> bool {
        ptr::eq(
            ptr::from_ref::<Interface>(self),
            ptr::from_ref::<Interface>(other),
        )
    }

    pub(super) fn into_counted(self) -> Arc<Interface> {
        match self {
            Self::BuiltIn(interface) => Arc::new(interface.clone()),
            Self::Counted(interface) => interface,
        }
    }
}

impl From<Interface> for Shared {
    fn from(interface: Interface) -> Self {
        Self::Counted(Arc::new(interface))
    }
}

impl Deref for Shared {
    type Target = Interface;

    fn deref(&self) -> &Interface {
        match self {
            Self::BuiltIn(interface) => interface,
            Self::Counted(interface) => interface,
        }
    }
}
