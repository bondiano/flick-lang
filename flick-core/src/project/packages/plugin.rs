//! Resolve plugin components for library dependencies.

use std::io;
use std::path::{Path, PathBuf};

use sha2::{Digest, Sha256};

use super::{Dependency, Fetched, Host, Lock, Packages, Source, config, store};

impl Packages {
    /// Each library that ships a VM plugin, with its directory, in the
    /// order of the dependencies.
    pub fn vm_plugins(&self) -> Vec<(String, PathBuf)> {
        (self.packages.iter())
            .filter_map(|p| Some((p.name.clone(), p.vm_plugin.clone()?)))
            .collect()
    }
}

impl Fetched {
    pub(super) fn plugin(
        &self,
        host: &dyn Host,
        dir: &Path,
        dependency: &Dependency,
        package: Option<&config::Package>,
    ) -> Result<Option<PathBuf>, String> {
        let Some(package) = package else {
            return Ok(None);
        };
        // A legacy path dependency can use a local rebuild before install records its digest.
        if matches!(dependency.source, Source::Path(_))
            && package.plugin_source.is_none()
            && package.plugin_sha256.is_none()
        {
            return Ok(package.plugin.as_ref().map(|component| dir.join(component)));
        }
        library_plugin(
            host,
            dir,
            dependency,
            package,
            &self.lock,
            self.store.as_deref(),
        )
    }
}

/// Resolve a dependency's plugin from its package or the content-addressed store,
/// verifying the manifest and lockfile digests before returning a path.
pub fn library_plugin(
    host: &dyn Host,
    dir: &Path,
    dependency: &Dependency,
    package: &config::Package,
    lock: &Lock,
    store: Option<&Path>,
) -> Result<Option<PathBuf>, String> {
    let Some(file) = &package.plugin else {
        return Ok(None);
    };
    let published = dir.join(file);
    let lock = lock.plugins.iter().find(|p| p.name == dependency.name);
    let expected = package
        .plugin_sha256
        .as_deref()
        .or_else(|| lock.map(|p| p.checksum.trim_start_matches("sha256:")));
    if let (Some(manifest), Some(locked)) = (&package.plugin_sha256, lock)
        && !manifest.eq_ignore_ascii_case(locked.checksum.trim_start_matches("sha256:"))
    {
        return Err(format!(
            "plugin {} manifest digest disagrees with flick.lock",
            dependency.name
        ));
    }
    let read = |path: &Path| match host.read(path) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(format!(
            "cannot read plugin {} at {}: {error}",
            dependency.name,
            path.display()
        )),
    };
    let Some(hash) = expected else {
        if package.plugin_source.is_some() && read(&published)?.is_none() {
            return Err(format!(
                "run flick install to build the plugin of {}",
                dependency.name
            ));
        }
        return Ok(Some(published));
    };
    let cached = store.and_then(|store| store::plugin_component(store, hash));
    let check = |bytes: &[u8]| {
        let hash_read = format!("{:x}", Sha256::digest(bytes));
        if hash.eq_ignore_ascii_case(&hash_read) {
            Ok(())
        } else {
            Err(format!(
                "plugin component digest mismatch for {}: expected sha256:{hash}, found sha256:{hash_read}",
                dependency.name
            ))
        }
    };
    if let Some(bytes) = read(&published)? {
        check(&bytes)?;
        return Ok(Some(published));
    }
    if let Some(path) = cached
        && let Some(bytes) = read(&path)?
    {
        check(&bytes)?;
        return Ok(Some(path));
    }
    Err(format!(
        "pinned plugin {} is missing; run flick install",
        dependency.name
    ))
}
