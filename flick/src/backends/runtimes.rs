//! The runtime pins of a build, from the report of the backend that makes
//! it: when it is loaded, and again when a launch rechecks its build.

use std::path::Path;
use std::sync::{Arc, Mutex, PoisonError};

use flick_backend::Backend;
use flick_backend::host::WasmBackend;
use flick_backend::{BackendPin, OptionValue, RuntimeDependency};

use super::component::Lazy;
use super::packages;

/// The components this process loaded, by pin: a launch verifies the
/// runtime of a build with the backend that made it.
static LOADED: Mutex<Vec<(BackendPin, Arc<WasmBackend>)>> = Mutex::new(Vec::new());

pub(super) fn loaded(pin: &BackendPin, backend: &Arc<WasmBackend>) {
    let mut all = LOADED.lock().unwrap_or_else(PoisonError::into_inner);
    if !all.iter().any(|(p, _)| p == pin) {
        all.push((pin.clone(), Arc::clone(backend)));
    }
}

/// The components this process selected, loaded or not: they answer about
/// packages from the store, so a launch after a cache hit loads none.
static SELECTED: Mutex<Vec<(BackendPin, Arc<Lazy>)>> = Mutex::new(Vec::new());

pub(super) fn selected(pin: &BackendPin, backend: &Arc<Lazy>) {
    let mut all = SELECTED.lock().unwrap_or_else(PoisonError::into_inner);
    if !all.iter().any(|(p, _)| p == pin) {
        all.push((pin.clone(), Arc::clone(backend)));
    }
}

/// The backend of `pin`, if this process loaded it.
pub(super) fn find(pin: &BackendPin) -> Option<Arc<WasmBackend>> {
    let all = LOADED.lock().unwrap_or_else(PoisonError::into_inner);
    (all.iter().find(|(p, _)| p == pin)).map(|(_, backend)| Arc::clone(backend))
}

/// The pins of the runtime packages `names`, as the backend of `pin`,
/// loaded by this process, resolves them from the directory `dir` bounded
/// within the enclosing scope of `scope_root`.
pub(super) fn runtime_from(
    pin: &BackendPin,
    dir: &Path,
    scope_root: &Path,
    names: &[String],
) -> Result<Vec<RuntimeDependency>, String> {
    let selected = {
        let all = SELECTED.lock().unwrap_or_else(PoisonError::into_inner);
        (all.iter().find(|(p, _)| p == pin)).map(|(_, backend)| Arc::clone(backend))
    };
    let backend: Arc<dyn Backend> = match selected {
        Some(selected) => selected,
        None => find(pin).ok_or("the backend of this build is not loaded")?,
    };
    let options = [
        OptionValue {
            key: "packages".into(),
            value: names.join(","),
        },
        OptionValue {
            key: "root".into(),
            value: packages::canonical_slashed(dir),
        },
    ];
    packages::report_in(&*backend, dir, scope_root, &[], &options).map(|report| report.runtime)
}

/// The pins of the runtime packages `backend` reports for the project at
/// `root` with the backend's resolved options.
pub(super) fn runtime(
    backend: &dyn Backend,
    root: &Path,
    options: &[OptionValue],
) -> Result<Vec<RuntimeDependency>, String> {
    let mut all = options.to_vec();
    all.push(OptionValue {
        key: "root".into(),
        value: packages::canonical_slashed(root),
    });
    packages::report(backend, root, &[], &all).map(|report| report.runtime)
}

/// The pins of all runtime packages installed for the project at `root`,
/// which a kept build has to agree with.
pub(super) fn installed(
    backend: &dyn Backend,
    root: &Path,
) -> Result<Vec<RuntimeDependency>, String> {
    let all = [OptionValue {
        key: "all-runtimes".into(),
        value: "true".into(),
    }];
    runtime(backend, root, &all)
}
