//! What a host gives a run of the packages that earlier runs checked, and what
//! it gets back.

use std::path::Path;

use super::CachedModule;

/// Of the name of a package, its source directory and the checksum that
/// `flick.lock` pins, if any.
pub type Identity<'a> = dyn Fn(&str, &Path, Option<&str>) -> Option<String> + 'a;

/// What a host keeps of source packages between runs.
pub struct PackageCache<'a> {
    /// What checking any package depends on besides its sources and the
    /// project: the compiler and its `std`, as the host identifies them.
    pub salt: &'a str,
    /// What identifies the sources of a package. One that nothing does is not
    /// saved whole: its modules change one by one, as those of the project do.
    pub identity: &'a Identity<'a>,
    /// The modules an earlier run saved under a key.
    pub saved: &'a dyn Fn(&str) -> Option<Vec<CachedModule>>,
}

/// The modules of a package after a run that checked some of them from
/// their sources, to save under the package's key.
pub struct Fresh {
    pub key: String,
    pub modules: Vec<CachedModule>,
}
