//! What of a manifest the layers below the project read: its name, its
//! `[target.<name>.dependencies]`, which an implicit package has too, and
//! the `roles` and `[dependencies]` an implicit package names.

#[cfg(feature = "native-project")]
mod roles;
#[cfg(feature = "native-project")]
mod target;
#[cfg(feature = "native-project")]
mod uses;

#[cfg(feature = "native-project")]
pub(crate) use roles::{compat_in, compiles_with};
#[cfg(feature = "native-project")]
pub(crate) use target::{package_abi_in, target_dependencies_in};
#[cfg(feature = "native-project")]
pub(crate) use uses::dependencies_in;

use crate::source::Span;

/// The manifest of a project or a package, in its root.
pub const CONFIG_FILE: &str = "flick.toml";

/// A package of the ecosystem of the backend `target` that a manifest
/// needs, under `[target.<target>.dependencies]`; that backend checks it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetDependency {
    pub target: String,
    pub name: String,
    /// A version or range, as the backend's ecosystem writes one.
    pub version: String,
    pub span: Span,
}
