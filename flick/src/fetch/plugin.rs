//! Install a source-built or content-pinned compiler guest without modifying its source package.

use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs, io};

use flick_core::project::{
    CONFIG_FILE,
    config::{Config, Package},
    lock::{LOCK_FILE, Lock, LockedPlugin},
    store,
};
use sha2::{Digest, Sha256};

use super::{Options, PLUGIN_BUILD_STATE, hex, manifest, relative};
#[cfg(feature = "wasm-backends")]
use crate::backends;
use crate::{plugins, saved};

fn digest(bytes: &[u8]) -> String {
    hex(&Sha256::digest(bytes))
}

fn read_if_present(path: &Path) -> Result<Option<Vec<u8>>, String> {
    match fs::read(path) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("cannot read {}: {e}", path.display())),
    }
}

/// A missing final component is allowed for a source-only publication. Existing ancestors
/// must remain in the canonical package directory.
pub(super) fn inside(package: &Path, relative: &str) -> Result<PathBuf, String> {
    let root = package.canonicalize().map_err(|e| e.to_string())?;
    let path = root.join(relative);
    let mut existing = path.as_path();
    while fs::symlink_metadata(existing).is_err_and(|e| e.kind() == io::ErrorKind::NotFound) {
        existing = existing.parent().ok_or("missing package directory")?;
    }
    if !existing
        .canonicalize()
        .map_err(|e| e.to_string())?
        .starts_with(&root)
    {
        return Err(format!("plugin input {relative} escapes the package"));
    }
    Ok(path)
}

fn check_digest(name: &str, bytes: &[u8], expected: Option<&str>) -> Result<String, String> {
    let observed = digest(bytes);
    if let Some(expected) = expected
        && !observed.eq_ignore_ascii_case(expected.trim_start_matches("sha256:"))
    {
        return Err(format!(
            "component digest mismatch for plugin {name}: expected {expected}, found sha256:{observed}"
        ));
    }
    Ok(observed)
}

/// The component of the VM plugin the library `name` in `library` ships,
/// for the lock of the project at `root`; a missing one is the run's to
/// report.
pub(super) fn vm_component(
    root: &Path,
    library: &Path,
    config: &Config,
    name: &str,
) -> Result<Option<LockedPlugin>, String> {
    let Some(dir) = config.package.as_ref().and_then(|p| p.vm_plugin.as_ref()) else {
        return Ok(None);
    };
    let path = library.join(dir).join("component.wasm");
    Ok(read_if_present(&path)?.map(|bytes| LockedPlugin {
        name: name.to_owned(),
        component: relative(root, &path),
        checksum: format!("sha256:{}", digest(&bytes)),
    }))
}

/// Why `--locked` refuses to write `lock` over `old`.
pub(super) fn stale(lock: &Lock, old: &Lock) -> String {
    let rebuilt = |new: &[LockedPlugin], old: &[LockedPlugin]| {
        (new.iter())
            .find(|p| !old.contains(p) && old.iter().any(|o| o.name == p.name))
            .map(|p| p.name.clone())
    };
    let plugin = rebuilt(&lock.plugins, &old.plugins).map(|name| ("plugin", name));
    let found = plugin
        .or_else(|| rebuilt(&lock.vm_plugins, &old.vm_plugins).map(|name| ("VM plugin", name)));
    match found {
        Some((kind, name)) if lock.packages == old.packages => format!(
            "the component of the {kind} of `{name}` is not the one `{LOCK_FILE}` was written with: \
             run `flick install` without `--locked`"
        ),
        _ => format!(
            "`{LOCK_FILE}` does not pin what the manifests name: run `flick install` without `--locked`"
        ),
    }
}

pub(super) struct Context<'a> {
    pub store: &'a Path,
    pub lock: &'a mut Lock,
    pub options: Options,
}

impl Context<'_> {
    pub(super) fn prepare(
        &mut self,
        dir: &Path,
        package: &Package,
        name: &str,
        relative: String,
        old: Option<&LockedPlugin>,
    ) -> Result<Option<LockedPlugin>, String> {
        let storage = self.store;
        let options = self.options;
        let Some(component) = &package.plugin else {
            return Ok(None);
        };
        let published = read_if_present(&inside(dir, component)?)?;
        let pinned = package.plugin_sha256.as_deref();
        if let Some(bytes) = &published {
            check_digest(name, bytes, pinned)?;
            if options.locked && (pinned.is_some() || package.plugin_source.is_some()) {
                check_digest(name, bytes, old.map(|p| p.checksum.as_str()))?;
            }
        }
        let bytes = if let Some(source) = &package.plugin_source {
            let author = inside(dir, source)?;
            if author.join(CONFIG_FILE).is_file() {
                #[cfg(feature = "wasm-backends")]
                backends::pin_authoring_backend(self.lock, options.locked, options.offline)
                    .map_err(|diagnostic| diagnostic.message)?;
                let built = build(&author, storage, self.lock)?;
                if let Some(bytes) = &published {
                    check_digest(name, bytes, Some(&digest(&built)))?;
                }
                Some(built)
            } else if published.is_some() {
                published
            } else {
                let path = old
                .and_then(|p| store::plugin_component(storage, &p.checksum))
                .ok_or_else(|| format!("source project {source} and prebuilt component {component} of {name} are missing"))?;
                let cached = fs::read(&path)
                    .map_err(|e| format!("cannot restore cached plugin {name}: {e}"))?;
                check_digest(name, &cached, old.map(|p| p.checksum.as_str()))?;
                Some(cached)
            }
        } else {
            published
        };
        let Some(bytes) = bytes else {
            return if pinned.is_some() {
                Err(format!("pinned plugin component {component} is missing"))
            } else {
                Ok(None)
            };
        };
        let hash = check_digest(name, &bytes, pinned)?;
        if package.plugin_source.is_some() || pinned.is_some() {
            if options.locked {
                check_digest(name, &bytes, old.map(|p| p.checksum.as_str()))?;
            }
            plugins::validate_artifact(&bytes)?;
            let destination =
                store::plugin_component(storage, &hash).ok_or("invalid component checksum")?;
            if read_if_present(&destination)?.as_deref() != Some(&bytes) {
                saved::write(&destination, &bytes)
                    .map_err(|e| format!("cannot cache plugin {name}: {e}"))?;
            }
        }
        Ok(Some(LockedPlugin {
            name: name.into(),
            component: relative,
            checksum: format!("sha256:{hash}"),
        }))
    }
}

fn build(source: &Path, storage: &Path, resolved: &Lock) -> Result<Vec<u8>, String> {
    let config = manifest(source)
        .ok_or_else(|| format!("invalid plugin source project {}", source.display()))?;
    if config.build.backend.is_some()
        || !config
            .build
            .environment
            .as_ref()
            .is_some_and(|e| e.backend == "wasm" && e.platform == "component")
    {
        return Err(format!(
            "{} must select the official wasm/component environment to build a source plugin",
            source.display()
        ));
    }
    let key = digest(source.as_os_str().as_encoded_bytes());
    fs::create_dir_all(storage).map_err(|e| e.to_string())?;
    let dir = storage
        .canonicalize()
        .map_err(|e| e.to_string())?
        .join("plugin-builds")
        .join(key);
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let lock = File::options()
        .write(true)
        .create(true)
        .truncate(false)
        .open(dir.join("build.lock"))
        .map_err(|e| e.to_string())?;
    lock.lock().map_err(|e| e.to_string())?;
    saved::write(&dir.join(LOCK_FILE), resolved.render().as_bytes())
        .map_err(|e| format!("cannot prepare plugin dependency lock: {e}"))?;
    let out = dir.join("output");
    let compiler = env::current_exe().map_err(|e| e.to_string())?;
    let output = Command::new(compiler)
        .current_dir(source)
        .env(PLUGIN_BUILD_STATE, &dir)
        .args([
            "--offline",
            "build",
            "--target",
            "wasm",
            "--world",
            "plugin",
            "--profile",
            "release",
            "--out-dir",
        ])
        .arg(&out)
        .output()
        .map_err(|e| format!("cannot start Flick plugin compiler: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "cannot compile the plugin in {}: {}",
            source.display(),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    fs::read(out.join("component.wasm"))
        .map_err(|e| format!("missing compiled plugin component: {e}"))
}
