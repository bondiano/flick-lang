//! A module's manifest from its checked interface, its portable IR and the
//! program's semantic sidecar.

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

use flick_ir::{ItemKind, Module, Program};

use super::{
    DeclarationEntry, InitStep, InstanceEntry, ManifestError, ManifestExport, ModuleManifest,
    Resource,
};
use crate::iface::{Interface, Namespace};
use crate::ir::identity::address::{ArtifactHash, BodyHash, InstanceHash};
use crate::ir::identity::canonical_body;
use crate::ir::identity::evidence::{InstanceId, origins_from_provenance};
use crate::ir::identity::logical::DefId;
use crate::ir::identity::sidecar::{
    InstanceEvidenceKind, ItemRef, ModuleContracts, SemanticSidecar, SidecarError,
};
use crate::ir::identity::store::{ContentId, VerifiedObject};
use crate::ir::identity::types::canonical_export_with_provenance;

/// A manifest and the objects it references, as its producer holds them.
#[derive(Debug)]
pub struct ManifestBuild {
    pub manifest: ModuleManifest,
    /// One per address, sorted; publish them with the manifest.
    pub objects: Vec<VerifiedObject>,
}

/// Builds the manifest of `program.modules[module_index]`, which `interface`
/// describes and `sidecar` covers.
///
/// # Errors
///
/// [`ManifestError::Unsupported`] when an item has no canonical identity yet:
/// a value without a body of the v1 schema, a destructuring or a foreign
/// definition. The module then keeps the compiler's ordinary path.
pub fn build_module_manifest(
    program: &Program,
    sidecar: &SemanticSidecar,
    module_index: u32,
    interface: &Interface,
) -> Result<ManifestBuild, ManifestError> {
    let module = usize::try_from(module_index)
        .ok()
        .and_then(|index| program.modules.get(index))
        .filter(|module| module.name == interface.module)
        .ok_or(ManifestError::InvalidStructure(
            "the interface describes another module",
        ))?;
    let contracts =
        sidecar
            .contracts
            .module_by_index(module_index)
            .ok_or(ManifestError::InvalidStructure(
                "the sidecar has no contracts for the module",
            ))?;
    let mut builder = Builder {
        module,
        module_index,
        sidecar,
        contracts,
        objects: BTreeMap::new(),
    };
    let items = builder.items()?;
    let declarations = builder.declarations(&items.bodies)?;
    let instances = builder.instances(&items.implementations)?;
    let exports = builder.exports(interface)?;
    let resources = module
        .preambles
        .iter()
        .map(|preamble| {
            let code = ArtifactHash::from_payload(preamble.code.as_bytes());
            builder.payload(code, preamble.code.as_bytes())?;
            Ok(Resource::Preamble(code))
        })
        .collect::<Result<_, ManifestError>>()?;
    let metadata = builder.metadata()?;
    builder.payload(
        contracts.exposed_interface_hash,
        &contracts.exposed_interface_payload()?,
    )?;
    Ok(ManifestBuild {
        manifest: ModuleManifest {
            module: contracts.module_identity.clone(),
            interface: contracts.exposed_interface_hash,
            exports,
            declarations,
            instances,
            initialization: items.initialization,
            resources,
            metadata,
        },
        objects: builder.objects.into_values().collect(),
    })
}

struct Builder<'a> {
    module: &'a Module,
    module_index: u32,
    sidecar: &'a SemanticSidecar,
    contracts: &'a ModuleContracts,
    objects: BTreeMap<ContentId, VerifiedObject>,
}

#[derive(Default)]
struct Items {
    bodies: BTreeMap<DefId, BodyHash>,
    implementations: BTreeMap<InstanceId, InstanceHash>,
    initialization: Vec<InitStep>,
}

impl Builder<'_> {
    /// The bodies, instance implementations and initializers of the items.
    fn items(&mut self) -> Result<Items, ManifestError> {
        let origins = origins_from_provenance(&self.sidecar.provenance)?;
        let mut items = Items::default();
        for (index, item) in self.module.items.iter().enumerate() {
            let index = u32::try_from(index)
                .map_err(|_| ManifestError::InvalidStructure("item index overflow"))?;
            let item_ref = ItemRef {
                module_index: self.module_index,
                item_index: index,
            };
            let unsupported = |name: Option<&str>, reason| ManifestError::Unsupported {
                module: self.module.name.clone(),
                item: index,
                name: name.map(str::to_owned),
                reason,
            };
            match &item.kind {
                ItemKind::Value { name, .. } => {
                    let entry = (self.sidecar.bodies.by_item(item_ref)).ok_or_else(|| {
                        unsupported(Some(name), "a value without a canonical body")
                    })?;
                    let body = canonical_body(item, &origins)
                        .filter(|body| body.hash() == entry.body_hash)
                        .ok_or(ManifestError::InvalidStructure(
                            "a body differs from the sidecar's",
                        ))?;
                    let object = VerifiedObject::new(body.hash().into(), body.bytes().to_vec())?;
                    self.objects.entry(object.id()).or_insert(object);
                    items.bodies.insert(entry.def_id.clone(), entry.body_hash);
                    items
                        .initialization
                        .push(InitStep::Value(entry.def_id.clone()));
                }
                ItemKind::Instance { info, .. } => {
                    let entry = (self.sidecar.evidence.instances.iter())
                        .find(|entry| entry.item_ref == item_ref)
                        .ok_or_else(|| {
                            unsupported(Some(&info.name), "an instance without an implementation")
                        })?;
                    let InstanceEvidenceKind::Declared { instance_id, .. } = &entry.kind else {
                        return Err(unsupported(
                            Some(&info.name),
                            "an instance with dictionary evidence",
                        ));
                    };
                    self.payload(entry.instance_hash, &entry.instance_bytes)?;
                    (items.implementations).insert(instance_id.clone(), entry.instance_hash);
                    items
                        .initialization
                        .push(InitStep::Instance(instance_id.clone()));
                }
                ItemKind::Destructure { .. } => {
                    return Err(unsupported(None, "a destructuring definition"));
                }
                ItemKind::Foreign(foreign) => {
                    return Err(unsupported(Some(&foreign.name), "a foreign definition"));
                }
                ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
            }
        }
        // The IR sorts prefixes by source offset; only their rank is semantic,
        // the offset itself moves with formatting.
        let prefixes = self.module.initialization.prefixes.iter();
        (items.initialization)
            .extend(prefixes.map(|prefix| InitStep::Scope(prefix.bindings.clone())));
        Ok(items)
    }

    fn declarations(
        &mut self,
        bodies: &BTreeMap<DefId, BodyHash>,
    ) -> Result<Vec<DeclarationEntry>, ManifestError> {
        let contracts = self.contracts;
        (contracts.declarations.iter())
            .map(|declaration| {
                self.payload(declaration.interface_hash, &declaration.export_bytes)?;
                Ok(DeclarationEntry {
                    def_id: declaration.def_id.clone(),
                    interface: declaration.interface_hash,
                    body: bodies.get(&declaration.def_id).copied(),
                })
            })
            .collect()
    }

    fn instances(
        &mut self,
        implementations: &BTreeMap<InstanceId, InstanceHash>,
    ) -> Result<Vec<InstanceEntry>, ManifestError> {
        let contracts = self.contracts;
        (contracts.instances.iter())
            .map(|instance| {
                self.payload(instance.interface_hash, &instance.instance_bytes)?;
                let implementation = implementations.get(&instance.instance_id).ok_or(
                    ManifestError::InvalidStructure("an instance contract has no instance item"),
                )?;
                Ok(InstanceEntry {
                    id: instance.instance_id.clone(),
                    interface: instance.interface_hash,
                    implementation: *implementation,
                })
            })
            .collect()
    }

    /// The checker's exports and re-exported modules, then the host's names.
    fn exports(&mut self, interface: &Interface) -> Result<Vec<ManifestExport>, ManifestError> {
        let provenance = &self.sidecar.provenance;
        let mut exports = Vec::new();
        for export in &interface.exports {
            let def_id = DefId::from_export(export, provenance)
                .ok_or_else(|| ManifestError::UnresolvedExport(export.entity.name.clone()))?;
            let contract = canonical_export_with_provenance(export, provenance)?;
            self.payload(contract.hash(), contract.bytes())?;
            exports.push(ManifestExport::Entity {
                namespace: export.entity.namespace,
                name: export.entity.name.clone(),
                def_id,
                interface: contract.hash(),
            });
        }
        for path in &interface.qualifiers {
            let module = (provenance.get(path))
                .ok_or_else(|| ManifestError::UnresolvedExport(path.clone()))?;
            exports.push(ManifestExport::Module {
                path: path.clone(),
                module: module.clone(),
            });
        }
        for host in &self.module.exports.host {
            let def_id = (self.contracts.declarations.iter())
                .map(|declaration| &declaration.def_id)
                .find(|id| {
                    id.entity().namespace == Namespace::Value && id.entity().name == host.name
                })
                .ok_or_else(|| ManifestError::UnresolvedExport(host.export_name.clone()))?;
            exports.push(ManifestExport::Host {
                name: host.export_name.clone(),
                def_id: def_id.clone(),
            });
        }
        exports.sort_by(|a, b| a.key().cmp(&b.key()));
        Ok(exports)
    }

    fn metadata(&mut self) -> Result<Option<ArtifactHash>, ManifestError> {
        let Some(entry) = self.sidecar.metadata.module_by_index(self.module_index) else {
            return Ok(None);
        };
        let bytes = (entry.metadata.encode_canonical()).map_err(SidecarError::Metadata)?;
        self.payload(entry.artifact_hash, &bytes)?;
        Ok(Some(entry.artifact_hash))
    }

    fn payload(&mut self, id: impl Into<ContentId>, payload: &[u8]) -> Result<(), ManifestError> {
        let id = id.into();
        if let Entry::Vacant(slot) = self.objects.entry(id) {
            slot.insert(VerifiedObject::from_payload(id, payload)?);
        }
        Ok(())
    }
}
