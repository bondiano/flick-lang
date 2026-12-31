//! The names of the files that keep the built-in modules between runs.

use std::fs;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

use flick_core::iface::IFACE_VERSION;
use flick_core::implicit_packages::IMPLICIT_PACKAGES;
use flick_core::project::store;
use flick_core::types;
use flick_core::world::PerWorld;
use sha2::{Digest, Sha256};

use super::{INDEXED_MODULES, INTERFACES, PREFIX, PREFLIGHT};
use crate::{fetch, toolchain};

/// How many sets of implicit packages this binary keeps its files of.
const KEPT: usize = 8;

/// The files in `dir` that start with `binary` and end with `end`, with when
/// each was written.
fn written(dir: &Path, binary: &str, end: &str) -> Vec<(SystemTime, PathBuf)> {
    (fs::read_dir(dir).into_iter().flatten().flatten())
        .filter(|entry| {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            name.starts_with(binary) && name.ends_with(end)
        })
        .filter_map(|entry| Some((entry.metadata().ok()?.modified().ok()?, entry.path())))
        .collect()
}

/// Removes the files of all but the implicit packages whose interfaces were
/// saved last.
pub(super) fn forget_old(dir: &Path, binary: &str) {
    let mut all = written(dir, binary, INTERFACES);
    all.sort_unstable_by(|a, b| b.cmp(a));
    for (_, path) in all.into_iter().skip(KEPT) {
        for extension in [INDEXED_MODULES, PREFLIGHT, INTERFACES] {
            let _ = fs::remove_file(path.with_extension(extension));
        }
    }
}

/// The file with `extension` that this binary wrote last for other implicit
/// packages, in the same mode.
pub(super) fn earlier(stages_by_class: bool, extension: &str) -> Option<PathBuf> {
    let (dir, binary, own) = location(stages_by_class)?;
    let own = dir.join(own).with_extension(extension);
    let by_class = format!("{BY_CLASS}.{extension}");
    (written(&dir, &binary, &format!(".{extension}")).into_iter())
        .filter(|(_, path)| {
            let name = path.to_string_lossy();
            *path != own && name.ends_with(&by_class) == stages_by_class
        })
        .max()
        .map(|(_, path)| path)
}

/// The cache directory, the prefix of this binary's files and the file
/// name for its implicit packages: the interfaces depend on the checker as
/// much as on the sources, so the name follows the executable, not only the
/// version, and the hash of the sources of those packages, which a project picks.
pub(super) fn location(stages_by_class: bool) -> Option<(PathBuf, String, String)> {
    let dir = store::cache_dir()?;
    let binary = format!("{PREFIX}{}-", toolchain::fingerprint()?);
    let name = format!("{binary}{}", packages_name(stages_by_class));
    Some((dir, binary, name))
}

/// The name of the interfaces a release brings for this binary.
pub(super) fn seed_name(stages_by_class: bool) -> Option<PathBuf> {
    let release = toolchain::release()?;
    let packages = packages_name(stages_by_class);
    Some(PathBuf::from(format!("{PREFIX}{release}-{packages}")))
}

const BY_CLASS: &str = "-by-class";

fn mode(stages_by_class: bool) -> &'static str {
    if stages_by_class { BY_CLASS } else { "" }
}

/// The part of a file name that says which implicit packages it is of.
fn packages_name(stages_by_class: bool) -> String {
    let mode = mode(stages_by_class);
    format!(
        "v{IFACE_VERSION}-{}{mode}.{INTERFACES}",
        &implicit_hash()[..16]
    )
}

/// The hash of the names and texts of the built-in modules of every implicit
/// package, of the tables that bind them on go, each with its package, of
/// what their manifests require and of which packages are trusted: the
/// providers and the role table of the run, what a cache of anything checked
/// or emitted against them keys on.
pub fn implicit_hash() -> &'static str {
    static HASH: PerWorld<String> = PerWorld::new();
    HASH.get_or_init(|| {
        let mut hasher = Sha256::new();
        for (name, text) in types::builtin_sources() {
            hasher.update(
                types::implicit_package_of(name)
                    .unwrap_or("core")
                    .as_bytes(),
            );
            hasher.update([0]);
            hasher.update(name.as_bytes());
            hasher.update([0]);
            hasher.update(text.as_bytes());
            hasher.update([0]);
        }
        for (package, file, text) in types::implicit_go_bindings() {
            for part in [package, file, text] {
                hasher.update(part.as_bytes());
                hasher.update([0]);
            }
        }
        for (package, target, name, version) in types::implicit_target_dependencies() {
            for part in [package, target, name, version] {
                hasher.update(part.as_bytes());
                hasher.update([0]);
            }
        }
        // the providers of the run: an untrusted official package loads as an
        // ordinary one, and its roles are no longer the compiler's
        for name in IMPLICIT_PACKAGES {
            hasher.update([u8::from(types::is_untrusted_package(name))]);
        }
        // what the package check reads of them
        for package in IMPLICIT_PACKAGES {
            let Some((abi, when)) = types::implicit_package_abi(package) else {
                continue;
            };
            for part in abi.iter().flat_map(|(abi, req)| [abi, req]) {
                hasher.update(part.as_bytes());
                hasher.update([0]);
            }
            hasher.update(when.unwrap_or_default().as_bytes());
            hasher.update([0]);
        }
        fetch::hex(&hasher.finalize())
    })
}
