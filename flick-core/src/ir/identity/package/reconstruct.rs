//! A package snapshot read back from a verified store alone: no sources, no
//! lock and no network, as an offline consumer of a pinned package needs.

use std::collections::BTreeMap;

use super::{ForeignResource, PackageError, PackageLocation, PackageManifest};
use crate::ir::identity::address::ManifestHash;
use crate::ir::identity::cbor::DecodeLimits;
use crate::ir::identity::manifest::ModuleManifest;
use crate::ir::identity::store::{ContentId, ContentStore, StoreHost, VerifiedObject};

/// A package snapshot and everything it pins, each object verified.
#[derive(Debug)]
pub struct PackageClosure {
    /// The snapshot read.
    pub snapshot: ManifestHash,
    /// Every package of the closure by snapshot, this one included.
    pub packages: BTreeMap<ManifestHash, PackageManifest>,
    /// Every module manifest of the closure by address.
    pub modules: BTreeMap<ManifestHash, ModuleManifest>,
    /// Every object the closure references, manifests included.
    pub objects: BTreeMap<ContentId, VerifiedObject>,
}

impl PackageClosure {
    /// The package the closure was read from.
    #[must_use]
    pub fn package(&self) -> &PackageManifest {
        &self.packages[&self.snapshot]
    }
}

/// Reads the package `snapshot` names, its module manifests with every
/// object they reference, its present foreign libraries and, the same way,
/// each package it depends on.
///
/// # Errors
///
/// The first reference the store lacks, as [`PackageError::Dangling`] with
/// the package and its place in it; an object the store cannot read or
/// verify, as [`PackageError::Store`]; a frame of another kind, such as a
/// module manifest named as a package, as [`PackageError::Manifest`]; and a
/// module manifest that does not materialize, as [`PackageError::Module`].
pub fn reconstruct_package<H: StoreHost>(
    store: &ContentStore<H>,
    snapshot: ManifestHash,
    limits: DecodeLimits,
) -> Result<PackageClosure, PackageError> {
    let mut closure = PackageClosure {
        snapshot,
        packages: BTreeMap::new(),
        modules: BTreeMap::new(),
        objects: BTreeMap::new(),
    };
    let mut pending = vec![(String::new(), PackageLocation::Snapshot, snapshot)];
    while let Some((dependent, location, snapshot)) = pending.pop() {
        if closure.packages.contains_key(&snapshot) {
            continue;
        }
        let object = fetch(store, &dependent, location, snapshot.into())?;
        let package = PackageManifest::from_object(&object, limits)?;
        closure.objects.insert(object.id(), object);
        let name = &package.identity.name;
        for (module, &address) in &package.modules {
            let location = PackageLocation::Module(module.clone());
            let object = fetch(store, name, location, address.into())?;
            let failed = |error| PackageError::Module {
                module: module.clone(),
                error,
            };
            let manifest = ModuleManifest::from_object(&object, limits).map_err(failed)?;
            let materialized = manifest.materialize(store).map_err(failed)?;
            for (_, id) in manifest.references() {
                let object = materialized.object(id).expect("materialized").clone();
                closure.objects.insert(id, object);
            }
            closure.objects.insert(object.id(), object);
            closure.modules.insert(address, manifest);
        }
        for (i, resource) in package.foreign.iter().enumerate() {
            if let ForeignResource::Present { library, .. } = resource {
                let object = fetch(store, name, PackageLocation::Foreign(i), (*library).into())?;
                closure.objects.insert(object.id(), object);
            }
        }
        for (dependency, &address) in &package.dependencies {
            let location = PackageLocation::Dependency(dependency.clone());
            pending.push((name.clone(), location, address));
        }
        closure.packages.insert(snapshot, package);
    }
    Ok(closure)
}

fn fetch<H: StoreHost>(
    store: &ContentStore<H>,
    package: &str,
    location: PackageLocation,
    id: ContentId,
) -> Result<VerifiedObject, PackageError> {
    match store.get(id) {
        Ok(Some(object)) => Ok(object),
        Ok(None) => Err(PackageError::Dangling {
            package: package.to_owned(),
            location,
            id,
        }),
        Err(error) => Err(PackageError::Store {
            package: package.to_owned(),
            location,
            error,
        }),
    }
}
