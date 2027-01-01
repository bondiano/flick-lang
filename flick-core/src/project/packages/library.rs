//! What a library of `[dependencies]` brings besides its modules.

use crate::project::config::{Source, TargetDependency};

/// What the modules of a library of `[dependencies]` depend on besides the
/// project: its sources and the libraries it depends on.
#[derive(Debug)]
pub struct Library {
    /// Locked fetch origin, including its resolved revision and subdirectory.
    pub origin: Option<String>,
    /// What `flick.lock` pins its sources by. None for those in another place
    /// than the fetched package, such as a checkout that stands for it.
    pub checksum: Option<String>,
    /// The version `flick.lock` pins, else its `[package]` version.
    pub version: Option<String>,
    /// Where its dependent says it comes from.
    pub source: Source,
    pub dependencies: Vec<String>,
    /// Every package its manifest declares, official ones among them.
    pub declares: Vec<String>,
    /// The target ecosystem packages it needs under `[target.<name>.dependencies]`.
    pub target_dependencies: Vec<TargetDependency>,
}
