//! The closure of a program manifest read back from a verified store:
//! every package, module manifest, code group and object the program needs,
//! each checked, before anything of it is trusted.

use std::collections::BTreeMap;

use super::{ProgramError, ProgramManifest, ProgramPlace};
use crate::iface::Namespace;
use crate::ir::identity::address::{CodeHash, ManifestHash};
use crate::ir::identity::cbor::DecodeLimits;
use crate::ir::identity::closed::{CodeGroup, CodeRef, CodeTarget, LocalCodeDigest};
use crate::ir::identity::manifest::{ManifestExport, ModuleManifest};
use crate::ir::identity::package::{PackageManifest, reconstruct_package};
use crate::ir::identity::store::{ContentId, ContentStore, StoreHost, VerifiedObject};

/// A program manifest and everything it pins, each object verified.
#[derive(Debug)]
pub struct ProgramClosure {
    pub manifest: ProgramManifest,
    /// Every package of the closure by snapshot, dependencies included.
    pub packages: BTreeMap<ManifestHash, PackageManifest>,
    /// Every module manifest of the closure by address.
    pub modules: BTreeMap<ManifestHash, ModuleManifest>,
    /// Every object the closure references, manifests and code groups
    /// included; the root is not among them.
    pub objects: BTreeMap<ContentId, VerifiedObject>,
}

pub(super) fn read<H: StoreHost>(
    manifest: &ProgramManifest,
    store: &ContentStore<H>,
    limits: DecodeLimits,
) -> Result<ProgramClosure, ProgramError> {
    let mut closure = ProgramClosure {
        manifest: manifest.clone(),
        packages: BTreeMap::new(),
        modules: BTreeMap::new(),
        objects: BTreeMap::new(),
    };
    // The module manifest each package pins, by module name.
    let mut pinned = BTreeMap::new();
    for (name, &snapshot) in &manifest.packages {
        let package = reconstruct_package(store, snapshot, limits).map_err(|error| {
            ProgramError::Package {
                name: name.clone(),
                error: Box::new(error),
            }
        })?;
        for read in package.packages.values() {
            pinned.extend(read.modules.iter().map(|(m, &a)| (m.clone(), a)));
        }
        closure.packages.extend(package.packages);
        closure.modules.extend(package.modules);
        closure.objects.extend(package.objects);
    }
    for &(ref module, address) in &manifest.modules {
        if let Some(&package) = pinned.get(module)
            && package != address
        {
            return Err(ProgramError::Mixed {
                module: module.clone(),
                program: address,
                package,
            });
        }
        if !closure.modules.contains_key(&address) {
            read_module(store, module, address, limits, &mut closure)?;
        }
    }
    let mut groups = BTreeMap::new();
    for entry in &manifest.entrypoints {
        let unknown = || ProgramError::Entry {
            module: entry.module.clone(),
            name: entry.name.clone(),
        };
        let address = (manifest.modules.iter())
            .find(|(module, _)| *module == entry.module)
            .map(|&(_, address)| address)
            .ok_or_else(unknown)?;
        match closure.modules[&address].export(Namespace::Value, &entry.name) {
            Some(ManifestExport::Entity { def_id, .. }) if *def_id == entry.def_id => {}
            _ => return Err(unknown()),
        }
        if let Some(code) = entry.code {
            read_code(store, code, limits, &mut groups, &mut closure.objects)?;
        }
    }
    Ok(closure)
}

fn read_module<H: StoreHost>(
    store: &ContentStore<H>,
    module: &str,
    address: ManifestHash,
    limits: DecodeLimits,
    closure: &mut ProgramClosure,
) -> Result<(), ProgramError> {
    let place = ProgramPlace::Module(module.to_owned());
    let object = fetch(store, place, address.into())?;
    let failed = |error| ProgramError::Module {
        module: module.to_owned(),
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
    Ok(())
}

/// Reads the group `code` names and, depth first, every group and local
/// code object its members reach.
fn read_code<H: StoreHost>(
    store: &ContentStore<H>,
    code: CodeRef,
    limits: DecodeLimits,
    groups: &mut BTreeMap<CodeHash, usize>,
    objects: &mut BTreeMap<ContentId, VerifiedObject>,
) -> Result<(), ProgramError> {
    let missing = |group, member| ProgramError::Code {
        group,
        reason: format!("it has no member {member}"),
    };
    let mut pending = vec![code];
    while let Some(CodeRef { group, member }) = pending.pop() {
        let index = usize::try_from(member).unwrap_or(usize::MAX);
        if let Some(&members) = groups.get(&group) {
            if index >= members {
                return Err(missing(group, member));
            }
            continue;
        }
        let object = fetch(store, ProgramPlace::Code(group), group.into())?;
        let decoded =
            CodeGroup::decode(object.bytes(), limits).map_err(|error| ProgramError::Code {
                group,
                reason: error.to_string(),
            })?;
        if index >= decoded.members().len() {
            return Err(missing(group, member));
        }
        groups.insert(group, decoded.members().len());
        for member in decoded.members().iter().rev() {
            let local = match member.digest {
                LocalCodeDigest::Body(body) => ContentId::from(body),
                LocalCodeDigest::Instance(instance) => ContentId::from(instance),
            };
            let local = fetch(store, ProgramPlace::Code(group), local)?;
            objects.insert(local.id(), local);
            for target in member.targets.iter().rev() {
                if let CodeTarget::External(external) = *target {
                    pending.push(external);
                }
            }
        }
        objects.insert(object.id(), object);
    }
    Ok(())
}

pub(super) fn fetch<H: StoreHost>(
    store: &ContentStore<H>,
    place: ProgramPlace,
    id: ContentId,
) -> Result<VerifiedObject, ProgramError> {
    match store.get(id) {
        Ok(Some(object)) => Ok(object),
        Ok(None) => Err(ProgramError::Dangling { place, id }),
        Err(error) => Err(ProgramError::Store { place, error }),
    }
}
