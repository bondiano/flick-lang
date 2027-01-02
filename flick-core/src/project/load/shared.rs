//! Interfaces that many modules of a run read.

use std::ops::Deref;
use std::ptr;

use crate::project::KeptInterface;
use crate::resolve::Interface;

/// An interface as its readers hold it: a built-in one where the compiler
/// keeps it, any other counted, so neither is copied for each reader.
#[derive(Clone)]
pub(super) enum Shared {
    BuiltIn(&'static Interface),
    Counted(KeptInterface),
}

impl Shared {
    /// Whether both are one interface in memory, so equal without a look.
    pub(super) fn same_place(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::BuiltIn(one), Self::BuiltIn(other)) => ptr::eq(*one, *other),
            (Self::Counted(one), Self::Counted(other)) => one.ptr_eq(other),
            _ => false,
        }
    }

    pub(super) fn into_counted(self) -> KeptInterface {
        match self {
            Self::BuiltIn(interface) => interface.clone().into(),
            Self::Counted(interface) => interface,
        }
    }

    /// See [`KeptInterface::outline`].
    pub(super) fn outline(&self) -> &Interface {
        match self {
            Self::BuiltIn(interface) => interface,
            Self::Counted(interface) => interface.outline(),
        }
    }
}

impl From<Interface> for Shared {
    fn from(interface: Interface) -> Self {
        Self::Counted(interface.into())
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
