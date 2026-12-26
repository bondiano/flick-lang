//! Descriptor cache (`<store>/descriptors/<sha256>.cbor`) and backend
//! descriptor lookup.

use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock, PoisonError};

use flick_backend::host::{Budget, WasmBackend};
use flick_backend::{Backend as _, BackendId, BackendPin, Descriptor, Limits};
use flick_core::diagnostics::Diagnostic;
use flick_core::project::{BackendTags, Project, store};
use semver::Version;

use super::{
    OFFICIAL_GO, OFFICIAL_JS, OFFICIAL_NATIVE, OFFICIAL_WASM, TargetChoice, descriptor_tags,
    short_name,
};
use crate::backends::official;
use crate::cache::verified;
use crate::component;
use crate::vm;

/// The kind of a cached descriptor, which a checksum binds to the digest of
/// its component.
const RECORD: &str = "backend-descriptor-cbor-v1";

/// The size past which a file is no descriptor.
const LIMIT: usize = 16 << 20;

fn descriptor_cache_path(sha256: &str) -> Option<PathBuf> {
    Some(
        store::store_dir()?
            .join("descriptors")
            .join(format!("{sha256}.cbor")),
    )
}

fn descriptor_mem_cache() -> &'static Mutex<HashMap<String, Descriptor>> {
    static CACHE: OnceLock<Mutex<HashMap<String, Descriptor>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

/// The descriptor cached at `path`, whose name says which component it is of.
fn read_descriptor_file(path: &Path) -> Option<Descriptor> {
    // a scan of the directory also meets files another process is writing
    let sha256 = path.file_name()?.to_str()?.strip_suffix(".cbor")?;
    let bytes = verified::read(path, RECORD, sha256, LIMIT)?;
    ciborium::from_reader(bytes.as_slice()).ok()
}

pub(crate) fn read_descriptor(sha256: &str) -> Option<Descriptor> {
    if let Some(cached) = descriptor_mem_cache()
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .get(sha256)
        .cloned()
    {
        return Some(cached);
    }
    let desc = read_descriptor_file(&descriptor_cache_path(sha256)?)?;
    descriptor_mem_cache()
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .insert(sha256.to_owned(), desc.clone());
    Some(desc)
}

pub(crate) fn save_descriptor(sha256: &str, descriptor: &Descriptor) {
    descriptor_mem_cache()
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .insert(sha256.to_owned(), descriptor.clone());
    let Some(path) = descriptor_cache_path(sha256) else {
        return;
    };
    let mut bytes = Vec::new();
    if ciborium::into_writer(descriptor, &mut bytes).is_ok() {
        let _ = verified::write(&path, RECORD, sha256, bytes);
    }
}

fn load_and_cache_descriptor(pin: BackendPin, bytes: &[u8]) -> Option<Descriptor> {
    let engine = component::engine().ok()?;
    let cancel = component::cancellation().ok()?.clone();
    let sha = pin.sha256.clone();
    let backend =
        WasmBackend::load_with_cancellation(engine, pin, bytes, Budget::default(), cancel).ok()?;
    let descriptor = backend.describe();
    save_descriptor(&sha, &descriptor);
    Some(descriptor)
}

fn read_cached_descriptor_by_id(id: &str) -> Option<Descriptor> {
    let dir = store::store_dir()?.join("descriptors");
    let mut best: Option<(Version, String, Descriptor)> = None;
    for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
        let path = entry.path();
        let Some(desc) = read_descriptor_file(&path) else {
            continue;
        };
        if desc.identity.id != id {
            continue;
        }
        if !official::accepts(&desc.backend_api, flick_backend::VERSION)
            || !official::accepts(&desc.ir, flick_ir::VERSION)
        {
            continue;
        }
        let Ok(version) = Version::parse(&desc.identity.version) else {
            continue;
        };
        let name = path.to_string_lossy().into_owned();
        let replace = match &best {
            None => true,
            Some((best_ver, best_name, _)) => (&version, &name) > (best_ver, best_name),
        };
        if replace {
            best = Some((version, name, desc));
        }
    }
    best.map(|(_, _, desc)| desc)
}

/// Obtain the descriptor for `target`. When `allow_fetch` is false (such as
/// `--help` or cross-backend suggestions), never reaches the network.
pub(super) fn descriptor_for(
    target: &TargetChoice,
    project: Option<&Project>,
    allow_fetch: bool,
    offline: bool,
) -> (Option<Descriptor>, Option<Diagnostic>) {
    match target {
        TargetChoice::Pinned { package, .. } => {
            if let Some(cached) = read_descriptor(&package.sha256) {
                return (Some(cached), None);
            }
            let Some(project) = project else {
                return (None, None);
            };
            let limit = Limits::default().artifact_bytes;
            let mut bytes = Vec::new();
            let ok = fs::File::open(project.root.join(&package.component))
                .and_then(|f| {
                    f.take(u64::try_from(limit).unwrap_or(u64::MAX) + 1)
                        .read_to_end(&mut bytes)
                })
                .is_ok();
            if !ok || bytes.len() > limit {
                return (None, None);
            }
            let pin = BackendPin {
                identity: BackendId {
                    id: package.id.clone(),
                    version: package.version.clone(),
                },
                sha256: package.sha256.clone(),
            };
            (load_and_cache_descriptor(pin, &bytes), None)
        }
        TargetChoice::Vm => (Some(vm::descriptor()), None),
        TargetChoice::Official { id, .. } => {
            let known_pin = official::known(id, project);
            if let Some(pin) = &known_pin
                && let Some(cached) = read_descriptor(&pin.sha256)
            {
                return (Some(cached), None);
            }
            if let Some((pin, bytes)) = official::local_bytes(id, project) {
                return (load_and_cache_descriptor(pin, &bytes), None);
            }
            if known_pin.is_none()
                && let Some(cached) = read_cached_descriptor_by_id(id)
            {
                return (Some(cached), None);
            }
            if allow_fetch {
                return match official::fetch_for_descriptor(id, project, offline) {
                    Ok((pin, bytes)) => (load_and_cache_descriptor(pin, &bytes), None),
                    Err(diag) => (None, Some(diag)),
                };
            }
            (read_cached_descriptor_by_id(id), None)
        }
    }
}

pub(super) fn all_known_descriptors(project: Option<&Project>) -> Vec<Descriptor> {
    let mut by_id: BTreeMap<String, Descriptor> = BTreeMap::new();
    let vm_desc = vm::descriptor();
    by_id.insert(vm_desc.identity.id.clone(), vm_desc);
    for (id, short) in [
        (OFFICIAL_JS, "js"),
        (OFFICIAL_GO, "go"),
        (OFFICIAL_WASM, "wasm"),
        (OFFICIAL_NATIVE, "native"),
    ] {
        let choice = TargetChoice::Official { id, short };
        if let (Some(desc), _) = descriptor_for(&choice, project, false, true) {
            by_id.insert(desc.identity.id.clone(), desc);
        }
    }
    if let Some(dir) = store::store_dir().map(|d| d.join("descriptors")) {
        for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
            if let Some(desc) = read_descriptor_file(&entry.path()) {
                by_id.entry(desc.identity.id.clone()).or_insert(desc);
            }
        }
    }
    by_id.into_values().collect()
}

/// Offline-only descriptor lookup for `project`'s selected target backend,
/// honoring an explicit `--target` override when present.
pub(crate) fn descriptor_for_target(
    project: &Project,
    target_override: Option<&str>,
) -> Option<Descriptor> {
    let (choice, _) = super::resolve_target(target_override, Some(project)).ok()?;
    descriptor_for(&choice, Some(project), false, true).0
}

/// Offline-only descriptor lookup for `project`'s default target backend.
pub(crate) fn descriptor_for_project(project: &Project) -> Option<Descriptor> {
    descriptor_for_target(project, None)
}

/// Reads a cached backend descriptor from `<store>/descriptors/` without
/// ever loading or instantiating a WebAssembly backend component.
pub(crate) fn cached_descriptor_for_project(project: &Project) -> Option<Descriptor> {
    let (choice, _) = super::resolve_target(None, Some(project)).ok()?;
    match choice {
        TargetChoice::Pinned { package, .. } => read_descriptor(&package.sha256),
        TargetChoice::Vm => Some(vm::descriptor()),
        TargetChoice::Official { id, .. } => {
            if let Some(pin) = official::known(id, Some(project))
                && let Some(cached) = read_descriptor(&pin.sha256)
            {
                return Some(cached);
            }
            read_cached_descriptor_by_id(id)
        }
    }
}

/// Environment tag metadata for the project's pinned third-party
/// `[build.backend]`, without scanning the global descriptor store, hitting the
/// network, or compiling official components (whose tags come strictly from
/// `flick_core::project::official_backends()`).
pub(crate) fn project_backend_tags(project: &Project, allow_load: bool) -> Vec<BackendTags> {
    let Some(package) = &project.config.build.backend else {
        return Vec::new();
    };
    if matches!(
        package.id.as_str(),
        OFFICIAL_JS | OFFICIAL_GO | OFFICIAL_WASM | OFFICIAL_NATIVE
    ) {
        return Vec::new();
    }
    let descriptor = read_descriptor(&package.sha256).or_else(|| {
        if !allow_load {
            return None;
        }
        let choice = TargetChoice::Pinned {
            short: short_name(&package.id).to_owned(),
            package: package.clone(),
        };
        descriptor_for(&choice, Some(project), false, true).0
    });
    descriptor
        .as_ref()
        .map_or_default(|desc| vec![descriptor_tags(desc)])
}
