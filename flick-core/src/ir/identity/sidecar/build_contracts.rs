//! Projection 1 (semantic contracts) extraction and module-level `InterfaceHash` derivation.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{Item, ItemKind, Module};

use super::error::SidecarError;
use super::model::{
    CanonicalContractBytes, ContractVisibility, DeclarationContract, InstanceContract, ItemRef,
    ModuleContracts, SupportTypeContract, TypeDeclRef,
};
use super::scope::def_id_matches_module;
use crate::iface::{Decl, Export, Interface, Namespace};
use crate::ir::identity::address::{InterfaceHash, TypeHash};
use crate::ir::identity::body::collect_pat_binders;
use crate::ir::identity::cbor::{CborValue, encode_canonical};
use crate::ir::identity::evidence::InstanceId;
use crate::ir::identity::logical::{DefId, ModuleIdentity, TypeId, namespace_tag};
use crate::ir::identity::types::{
    canonical_export_reading, canonical_instance_with_provenance,
    canonical_module_signature_with_provenance, canonical_type_def_with_provenance,
    canonical_type_with_provenance,
};
use crate::types::Instance;

const MODULE_HASH_SCOPE_EXPOSED: u64 = 0;
const MODULE_HASH_SCOPE_PRIVATE: u64 = 1;

pub(super) struct ModuleItemTables {
    pub(super) item_defs: BTreeMap<u32, DefId>,
    pub(super) instance_type_params: BTreeMap<u32, Vec<String>>,
}

type CollectedInstances = (Vec<InstanceContract>, BTreeMap<u32, Vec<String>>);

pub(super) fn build_module_contracts(
    module_index: u32,
    ir_module: &Module,
    module_identity: &ModuleIdentity,
    interface: &Interface,
    declarations: &Interface,
    provenance: &BTreeMap<String, ModuleIdentity>,
    read: &mut BTreeSet<String>,
) -> Result<(ModuleContracts, ModuleItemTables), SidecarError> {
    let module_signature = match &interface.parameterized {
        Some(sig) => {
            let encoded = canonical_module_signature_with_provenance(sig, provenance)?;
            Some(CanonicalContractBytes {
                interface_hash: encoded.hash(),
                bytes: encoded.bytes().to_vec(),
            })
        }
        None => None,
    };

    let (decls, item_defs) = collect_declarations(
        module_index,
        ir_module,
        module_identity,
        interface,
        declarations,
        provenance,
        read,
    )?;
    let support_types = collect_support_types(interface, provenance)?;
    let (instances, instance_type_params) =
        collect_instance_contracts(module_index, ir_module, interface, declarations, provenance)?;
    let suspended = collect_suspended(interface)?;

    let exposed_interface_hash = compute_module_interface_hash(
        module_identity,
        &decls,
        Some(ContractVisibility::Exposed),
        &support_types,
        &instances,
        module_signature.as_ref(),
        &suspended,
    )?;
    let private_interface_hash = compute_module_interface_hash(
        module_identity,
        &decls,
        None,
        &support_types,
        &instances,
        module_signature.as_ref(),
        &suspended,
    )?;

    Ok((
        ModuleContracts {
            module_index,
            module_name: ir_module.name.clone(),
            module_identity: module_identity.clone(),
            exposed_interface_hash,
            private_interface_hash,
            module_signature,
            declarations: decls,
            support_types,
            instances,
            suspended,
        },
        ModuleItemTables {
            item_defs,
            instance_type_params,
        },
    ))
}

fn collect_declarations(
    module_index: u32,
    ir_module: &Module,
    module_identity: &ModuleIdentity,
    interface: &Interface,
    declarations: &Interface,
    provenance: &BTreeMap<String, ModuleIdentity>,
    read: &mut BTreeSet<String>,
) -> Result<(Vec<DeclarationContract>, BTreeMap<u32, DefId>), SidecarError> {
    let mut decl_map: BTreeMap<DefId, DeclarationContract> = BTreeMap::new();
    let mut exposed_keys: BTreeSet<(Namespace, String)> = BTreeSet::new();
    let mut item_defs: BTreeMap<u32, DefId> = BTreeMap::new();

    // A consumer canonicalizes each export and names each re-exported
    // module, so their modules stay in the sidecar's provenance.
    read.extend(interface.qualifiers.iter().cloned());
    for export in &interface.exports {
        if export.entity.module != ir_module.name {
            read.insert(export.entity.module.clone());
            if let Ok((_, modules)) = canonical_export_reading(export, provenance) {
                read.extend(modules);
            }
            continue;
        }
        exposed_keys.insert((export.entity.namespace, export.entity.name.clone()));
        let contract = build_declaration_contract(
            module_index,
            ir_module,
            module_identity,
            export,
            ContractVisibility::Exposed,
            provenance,
            read,
        )?;
        if let Some(item_ref) = contract.item_ref {
            item_defs.insert(item_ref.item_index, contract.def_id.clone());
        }
        decl_map.insert(contract.def_id.clone(), contract);
    }

    for export in &declarations.exports {
        if export.entity.module != ir_module.name
            || exposed_keys.contains(&(export.entity.namespace, export.entity.name.clone()))
        {
            continue;
        }
        // `Checker::declarations` tags all value-namespace entries as `Decl::Let`,
        // distinguishing class methods via `parent: Some(class_name)`.
        let normalized;
        let effective = if export.entity.namespace == Namespace::Value
            && export.decl == Decl::Let
            && export.parent.is_some()
        {
            normalized = Export {
                decl: Decl::Method,
                ..export.clone()
            };
            &normalized
        } else {
            export
        };
        let contract = build_declaration_contract(
            module_index,
            ir_module,
            module_identity,
            effective,
            ContractVisibility::Private,
            provenance,
            read,
        )?;
        if let Some(item_ref) = contract.item_ref {
            item_defs
                .entry(item_ref.item_index)
                .or_insert_with(|| contract.def_id.clone());
        }
        decl_map.entry(contract.def_id.clone()).or_insert(contract);
    }

    Ok((decl_map.into_values().collect(), item_defs))
}

fn collect_support_types(
    interface: &Interface,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<Vec<SupportTypeContract>, SidecarError> {
    let mut support_types = Vec::with_capacity(interface.support_types.len());
    for st in &interface.support_types {
        let encoded = canonical_type_def_with_provenance(&st.definition, provenance)?;
        support_types.push(SupportTypeContract {
            entity: st.entity.clone(),
            owner_path: st.owner_path.clone(),
            interface_hash: encoded.hash(),
            type_def_bytes: encoded.bytes().to_vec(),
        });
    }
    support_types.sort_by(|a, b| {
        a.entity
            .cmp(&b.entity)
            .then_with(|| a.owner_path.cmp(&b.owner_path))
    });
    support_types.dedup_by(|a, b| a.entity == b.entity && a.owner_path == b.owner_path);
    Ok(support_types)
}

fn collect_suspended(interface: &Interface) -> Result<BTreeMap<String, Vec<u32>>, SidecarError> {
    let mut suspended = BTreeMap::new();
    for (name, positions) in &interface.suspended {
        let mut converted = Vec::with_capacity(positions.len());
        for &pos in positions {
            converted.push(
                u32::try_from(pos)
                    .map_err(|_| SidecarError::InvalidStructure("suspended position overflow"))?,
            );
        }
        suspended.insert(name.clone(), converted);
    }
    Ok(suspended)
}

fn collect_instance_contracts(
    module_index: u32,
    ir_module: &Module,
    interface: &Interface,
    declarations: &Interface,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CollectedInstances, SidecarError> {
    let mut checked_instances: BTreeMap<String, &Instance> = BTreeMap::new();
    for inst in interface.instances.iter().chain(&declarations.instances) {
        if inst.module == ir_module.name {
            checked_instances.entry(inst.name.clone()).or_insert(inst);
        }
    }

    let mut instance_type_params: BTreeMap<u32, Vec<String>> = BTreeMap::new();
    for (item_idx, item) in ir_module.items.iter().enumerate() {
        let ItemKind::Instance { info, .. } = &item.kind else {
            continue;
        };
        if info.module != ir_module.name {
            continue;
        }
        if let Some(inst) = checked_instances.get(&info.name) {
            let item_index = u32::try_from(item_idx)
                .map_err(|_| SidecarError::InvalidStructure("item index overflow"))?;
            instance_type_params.insert(
                item_index,
                inst.vars.iter().map(|b| b.name.clone()).collect(),
            );
        }
    }

    let mut map: BTreeMap<InstanceId, InstanceContract> = BTreeMap::new();
    for (name, inst) in &checked_instances {
        let instance_id = InstanceId::from_provenance(&inst.module, name, provenance)?;
        let encoded = canonical_instance_with_provenance(inst, provenance)?;
        let item_ref = find_instance_item_ref(module_index, ir_module, name)?;
        map.insert(
            instance_id.clone(),
            InstanceContract {
                instance_id,
                item_ref,
                interface_hash: encoded.hash(),
                instance_bytes: encoded.bytes().to_vec(),
            },
        );
    }
    Ok((map.into_values().collect(), instance_type_params))
}

fn build_declaration_contract(
    module_index: u32,
    ir_module: &Module,
    module_identity: &ModuleIdentity,
    export: &Export,
    visibility: ContractVisibility,
    provenance: &BTreeMap<String, ModuleIdentity>,
    read: &mut BTreeSet<String>,
) -> Result<DeclarationContract, SidecarError> {
    let def_id = DefId::from_export(export, provenance).ok_or(SidecarError::InvalidStructure(
        "unable to derive DefId from checked export",
    ))?;
    if !def_id_matches_module(&def_id, module_identity) {
        return Err(SidecarError::DanglingDefId(Box::new(def_id)));
    }
    let (canonical, modules) = canonical_export_reading(export, provenance)?;
    read.extend(modules);
    let type_hash: Option<TypeHash> = match &export.scheme {
        Some(scheme) => Some(canonical_type_with_provenance(scheme, provenance)?.hash()),
        None => None,
    };
    let type_def_hash: Option<InterfaceHash> = match &export.definition {
        Some(def) => Some(canonical_type_def_with_provenance(def, provenance)?.hash()),
        None => None,
    };
    let type_id = TypeId::from_definition(def_id.clone());
    let item_ref = find_decl_item_ref(module_index, ir_module, export)?;
    let type_decl_ref = find_type_decl_ref(module_index, ir_module, export)?;

    Ok(DeclarationContract {
        def_id,
        visibility,
        item_ref,
        type_decl_ref,
        type_id,
        interface_hash: canonical.hash(),
        type_hash,
        type_def_hash,
        export_bytes: canonical.bytes().to_vec(),
    })
}

fn find_decl_item_ref(
    module_index: u32,
    ir_module: &Module,
    export: &Export,
) -> Result<Option<ItemRef>, SidecarError> {
    let name = export.entity.name.as_str();
    let matched =
        ir_module
            .items
            .iter()
            .position(|item| match (export.entity.namespace, &item.kind) {
                (Namespace::Value, ItemKind::Value { name: n, .. }) => n == name,
                (Namespace::Value, ItemKind::Foreign(f)) => f.name == name,
                (Namespace::Value, ItemKind::Destructure { pattern, .. }) => {
                    collect_pat_binders(pattern)
                        .is_some_and(|binders| binders.iter().any(|b| b == name))
                }
                (Namespace::Type, ItemKind::Service { name: n, .. })
                    if export.decl == Decl::Service =>
                {
                    n == name
                }
                (Namespace::Constructor, ItemKind::Constructor(c)) => c.name == name,
                _ => false,
            });
    match matched {
        Some(idx) => Ok(Some(ItemRef {
            module_index,
            item_index: u32::try_from(idx)
                .map_err(|_| SidecarError::InvalidStructure("item index overflow"))?,
        })),
        None => Ok(None),
    }
}

fn find_type_decl_ref(
    module_index: u32,
    ir_module: &Module,
    export: &Export,
) -> Result<Option<TypeDeclRef>, SidecarError> {
    if export.entity.namespace != Namespace::Type {
        return Ok(None);
    }
    let matched = ir_module
        .types
        .iter()
        .position(|td| td.name == export.entity.name);
    match matched {
        Some(idx) => Ok(Some(TypeDeclRef {
            module_index,
            type_index: u32::try_from(idx)
                .map_err(|_| SidecarError::InvalidStructure("type decl index overflow"))?,
        })),
        None => Ok(None),
    }
}

fn find_instance_item_ref(
    module_index: u32,
    ir_module: &Module,
    instance_name: &str,
) -> Result<Option<ItemRef>, SidecarError> {
    let matched = ir_module.items.iter().position(|item| {
        matches!(
            &item.kind,
            ItemKind::Instance { info, .. } if info.name == instance_name
        )
    });
    match matched {
        Some(idx) => Ok(Some(ItemRef {
            module_index,
            item_index: u32::try_from(idx)
                .map_err(|_| SidecarError::InvalidStructure("item index overflow"))?,
        })),
        None => Ok(None),
    }
}

impl ModuleContracts {
    /// The canonical octets [`exposed_interface_hash`](Self::exposed_interface_hash) addresses.
    pub fn exposed_interface_payload(&self) -> Result<Vec<u8>, SidecarError> {
        module_interface_payload(
            &self.module_identity,
            &self.declarations,
            Some(ContractVisibility::Exposed),
            &self.support_types,
            &self.instances,
            self.module_signature.as_ref(),
            &self.suspended,
        )
    }
}

/// Deterministically derives a module's exposed or private [`InterfaceHash`] from its
/// canonical contract entries, shared identically between builder and cross-validator.
pub(super) fn compute_module_interface_hash(
    module_identity: &ModuleIdentity,
    declarations: &[DeclarationContract],
    visibility_filter: Option<ContractVisibility>,
    support_types: &[SupportTypeContract],
    instances: &[InstanceContract],
    module_signature: Option<&CanonicalContractBytes>,
    suspended: &BTreeMap<String, Vec<u32>>,
) -> Result<InterfaceHash, SidecarError> {
    let payload = module_interface_payload(
        module_identity,
        declarations,
        visibility_filter,
        support_types,
        instances,
        module_signature,
        suspended,
    )?;
    Ok(InterfaceHash::from_payload(&payload))
}

fn module_interface_payload(
    module_identity: &ModuleIdentity,
    declarations: &[DeclarationContract],
    visibility_filter: Option<ContractVisibility>,
    support_types: &[SupportTypeContract],
    instances: &[InstanceContract],
    module_signature: Option<&CanonicalContractBytes>,
    suspended: &BTreeMap<String, Vec<u32>>,
) -> Result<Vec<u8>, SidecarError> {
    let scope_tag = match visibility_filter {
        Some(ContractVisibility::Exposed) => MODULE_HASH_SCOPE_EXPOSED,
        Some(ContractVisibility::Private) | None => MODULE_HASH_SCOPE_PRIVATE,
    };
    let encoded_decls: Vec<CborValue> = declarations
        .iter()
        .filter(|d| visibility_filter.is_none_or(|vis| d.visibility == vis))
        .map(|d| {
            CborValue::Array(vec![
                d.def_id.to_cbor(),
                CborValue::semantic_ref(d.interface_hash),
            ])
        })
        .collect();
    let encoded_support: Vec<CborValue> = support_types
        .iter()
        .map(|st| {
            CborValue::Array(vec![
                CborValue::Array(vec![
                    CborValue::from(st.entity.module.as_str()),
                    CborValue::Unsigned(namespace_tag(st.entity.namespace)),
                    CborValue::from(st.entity.name.as_str()),
                ]),
                CborValue::Array(
                    st.owner_path
                        .iter()
                        .map(|s| CborValue::from(s.as_str()))
                        .collect(),
                ),
                CborValue::semantic_ref(st.interface_hash),
            ])
        })
        .collect();
    let encoded_instances: Vec<CborValue> = instances
        .iter()
        .map(|inst| {
            Ok(CborValue::Array(vec![
                inst.instance_id.to_cbor()?,
                CborValue::semantic_ref(inst.interface_hash),
            ]))
        })
        .collect::<Result<Vec<_>, SidecarError>>()?;
    let encoded_sig = match module_signature {
        Some(sig) => CborValue::semantic_ref(sig.interface_hash),
        None => CborValue::Null,
    };
    let encoded_suspended: Vec<CborValue> = suspended
        .iter()
        .map(|(name, positions)| {
            CborValue::Array(vec![
                CborValue::from(name.as_str()),
                CborValue::Array(positions.iter().copied().map(CborValue::from).collect()),
            ])
        })
        .collect();

    let payload = CborValue::Array(vec![
        CborValue::Unsigned(scope_tag),
        module_identity.to_cbor()?,
        CborValue::Array(encoded_decls),
        CborValue::Array(encoded_support),
        CborValue::Array(encoded_instances),
        encoded_sig,
        CborValue::Array(encoded_suspended),
    ]);
    Ok(encode_canonical(&payload))
}

pub(super) fn item_matches_def(item: &Item, def_id: &DefId) -> bool {
    let name = def_id.entity().name.as_str();
    match (def_id.entity().namespace, &item.kind) {
        (Namespace::Value, ItemKind::Value { name: n, .. }) => n == name,
        (Namespace::Value, ItemKind::Foreign(f)) => f.name == name,
        (Namespace::Value, ItemKind::Destructure { pattern, .. }) => {
            collect_pat_binders(pattern).is_some_and(|binders| binders.iter().any(|b| b == name))
        }
        (Namespace::Type, ItemKind::Service { name: n, .. }) => {
            def_id.declaration() == Decl::Service && n == name
        }
        (Namespace::Constructor, ItemKind::Constructor(c)) => {
            def_id.declaration() == Decl::Constructor && c.name == name
        }
        _ => false,
    }
}
