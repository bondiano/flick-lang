//! Canonical D04 CBOR encoder for [`SemanticSidecar`](super::SemanticSidecar) and its projections.

use std::cmp::Ordering;

use super::error::SidecarError;
use super::model::{
    BodiesProjection, BodyEntry, CanonicalContractBytes, ContractVisibility, ContractsProjection,
    DeclarationContract, EvidenceProjection, EvidenceSite, EvidenceSiteKind, ExprRoot,
    InstanceContract, InstanceEvidenceEntry, InstanceEvidenceKind, ItemRef, MetadataProjection,
    ModuleContracts, ModuleMetadataEntry, NodeRef, SupportTypeContract, TypeDeclRef,
};
use super::{SIDECAR_DOMAIN, SIDECAR_PROTOCOL, SIDECAR_SCHEMA, SemanticSidecar};
use crate::ir::identity::cbor::{CborValue, encode_canonical, encode_frame};
use crate::ir::identity::closed::ValueId;
use crate::ir::identity::evidence::EvidenceMode;
use crate::ir::identity::logical::{DefId, TypeId, namespace_tag};

pub(super) const EXPR_ROOT_BODY: u64 = 0;
pub(super) const EXPR_ROOT_INSTANCE_METHOD: u64 = 1;
pub(super) const EXPR_ROOT_FOREIGN_CATCH: u64 = 2;

pub(super) const VIS_EXPOSED: u64 = 0;
pub(super) const VIS_PRIVATE: u64 = 1;

pub(super) const SITE_KIND_METHOD: u64 = 0;
pub(super) const SITE_KIND_DICT_ARG: u64 = 1;

pub(super) const MODE_STATIC: u64 = 0;
pub(super) const MODE_DYNAMIC: u64 = 1;
pub(super) const MODE_PARAMETERIZED: u64 = 2;

pub(super) const INST_KIND_DECLARED: u64 = 0;
pub(super) const INST_KIND_EXPLICIT_DICT: u64 = 1;

pub(super) fn encode_sidecar(sidecar: &SemanticSidecar) -> Result<Vec<u8>, SidecarError> {
    if sidecar.protocol != SIDECAR_PROTOCOL {
        return Err(SidecarError::UnsupportedProtocol {
            expected: SIDECAR_PROTOCOL,
            found: sidecar.protocol,
        });
    }
    if sidecar.schema != SIDECAR_SCHEMA {
        return Err(SidecarError::MixedSchema {
            section: "sidecar",
            expected: SIDECAR_SCHEMA,
            found: sidecar.schema,
        });
    }
    let provenance = encode_provenance(sidecar)?;
    let contracts = encode_contracts_projection(&sidecar.contracts)?;
    let evidence = encode_evidence_projection(&sidecar.evidence)?;
    let bodies = encode_bodies_projection(&sidecar.bodies)?;
    let metadata = encode_metadata_projection(&sidecar.metadata)?;

    let payload = CborValue::Array(vec![
        CborValue::Unsigned(u64::from(sidecar.protocol)),
        CborValue::from(sidecar.ir_version.as_str()),
        provenance,
        contracts,
        evidence,
        bodies,
        metadata,
    ]);
    Ok(encode_frame(SIDECAR_DOMAIN, sidecar.schema, &payload)?)
}

/// Encodes only the semantic projections (`contracts`, `evidence`, `bodies`), excluding
/// `metadata`, so formatting and comment edits preserve the resulting bytes and `FactHash`.
pub(super) fn encode_semantic_core(sidecar: &SemanticSidecar) -> Result<Vec<u8>, SidecarError> {
    if sidecar.protocol != SIDECAR_PROTOCOL {
        return Err(SidecarError::UnsupportedProtocol {
            expected: SIDECAR_PROTOCOL,
            found: sidecar.protocol,
        });
    }
    if sidecar.schema != SIDECAR_SCHEMA {
        return Err(SidecarError::MixedSchema {
            section: "sidecar",
            expected: SIDECAR_SCHEMA,
            found: sidecar.schema,
        });
    }
    let payload = CborValue::Array(vec![
        CborValue::Unsigned(u64::from(sidecar.protocol)),
        CborValue::Unsigned(u64::from(sidecar.schema)),
        CborValue::from(sidecar.ir_version.as_str()),
        encode_provenance(sidecar)?,
        encode_contracts_projection(&sidecar.contracts)?,
        encode_evidence_projection(&sidecar.evidence)?,
        encode_bodies_projection(&sidecar.bodies)?,
    ]);
    Ok(encode_canonical(&payload))
}

fn encode_provenance(sidecar: &SemanticSidecar) -> Result<CborValue, SidecarError> {
    let entries = sidecar
        .provenance
        .iter()
        .map(|(name, identity)| {
            Ok(CborValue::Array(vec![
                CborValue::from(name.as_str()),
                identity.to_cbor()?,
            ]))
        })
        .collect::<Result<Vec<_>, SidecarError>>()?;
    Ok(CborValue::Array(entries))
}

pub(super) fn encode_contracts_projection(
    contracts: &ContractsProjection,
) -> Result<CborValue, SidecarError> {
    check_strictly_sorted(&contracts.modules, "contracts.modules", |a, b| {
        a.module_index.cmp(&b.module_index)
    })?;
    let modules = contracts
        .modules
        .iter()
        .map(encode_module_contracts)
        .collect::<Result<Vec<_>, SidecarError>>()?;
    Ok(CborValue::Array(vec![
        CborValue::Unsigned(u64::from(contracts.schema)),
        CborValue::Array(modules),
    ]))
}

fn encode_module_contracts(mc: &ModuleContracts) -> Result<CborValue, SidecarError> {
    check_strictly_sorted(&mc.declarations, "contracts.declarations", |a, b| {
        a.def_id.cmp(&b.def_id)
    })?;
    check_strictly_sorted(&mc.support_types, "contracts.support_types", |a, b| {
        a.entity
            .cmp(&b.entity)
            .then_with(|| a.owner_path.cmp(&b.owner_path))
    })?;
    check_strictly_sorted(&mc.instances, "contracts.instances", |a, b| {
        a.instance_id.cmp(&b.instance_id)
    })?;

    let sig = match &mc.module_signature {
        Some(bytes) => encode_contract_bytes(bytes),
        None => CborValue::Null,
    };
    let declarations: Vec<CborValue> = mc
        .declarations
        .iter()
        .map(encode_declaration_contract)
        .collect();
    let support_types: Vec<CborValue> = mc
        .support_types
        .iter()
        .map(encode_support_type_contract)
        .collect();
    let instances = mc
        .instances
        .iter()
        .map(encode_instance_contract)
        .collect::<Result<Vec<_>, SidecarError>>()?;
    let suspended: Vec<CborValue> = mc
        .suspended
        .iter()
        .map(|(name, positions)| {
            CborValue::Array(vec![
                CborValue::from(name.as_str()),
                CborValue::Array(positions.iter().copied().map(CborValue::from).collect()),
            ])
        })
        .collect();

    Ok(CborValue::Array(vec![
        CborValue::from(mc.module_index),
        CborValue::from(mc.module_name.as_str()),
        mc.module_identity.to_cbor()?,
        CborValue::semantic_ref(mc.exposed_interface_hash),
        CborValue::semantic_ref(mc.private_interface_hash),
        sig,
        CborValue::Array(declarations),
        CborValue::Array(support_types),
        CborValue::Array(instances),
        CborValue::Array(suspended),
    ]))
}

fn encode_contract_bytes(cb: &CanonicalContractBytes) -> CborValue {
    CborValue::Array(vec![
        CborValue::semantic_ref(cb.interface_hash),
        CborValue::Bytes(cb.bytes.clone()),
    ])
}

fn encode_declaration_contract(decl: &DeclarationContract) -> CborValue {
    let visibility = match decl.visibility {
        ContractVisibility::Exposed => VIS_EXPOSED,
        ContractVisibility::Private => VIS_PRIVATE,
    };
    CborValue::Array(vec![
        decl.def_id.to_cbor(),
        CborValue::Unsigned(visibility),
        decl.item_ref.map_or(CborValue::Null, encode_item_ref),
        decl.type_decl_ref
            .map_or(CborValue::Null, encode_type_decl_ref),
        decl.type_id
            .as_ref()
            .map_or(CborValue::Null, TypeId::to_cbor),
        CborValue::semantic_ref(decl.interface_hash),
        decl.type_hash
            .map_or(CborValue::Null, CborValue::semantic_ref),
        decl.type_def_hash
            .map_or(CborValue::Null, CborValue::semantic_ref),
        CborValue::Bytes(decl.export_bytes.clone()),
    ])
}

fn encode_support_type_contract(st: &SupportTypeContract) -> CborValue {
    CborValue::Array(vec![
        CborValue::Array(vec![
            CborValue::from(st.entity.module.as_str()),
            CborValue::Unsigned(namespace_tag(st.entity.namespace)),
            CborValue::from(st.entity.name.as_str()),
        ]),
        CborValue::Array(
            st.owner_path
                .iter()
                .map(|segment| CborValue::from(segment.as_str()))
                .collect(),
        ),
        CborValue::semantic_ref(st.interface_hash),
        CborValue::Bytes(st.type_def_bytes.clone()),
    ])
}

fn encode_instance_contract(inst: &InstanceContract) -> Result<CborValue, SidecarError> {
    Ok(CborValue::Array(vec![
        inst.instance_id.to_cbor()?,
        inst.item_ref.map_or(CborValue::Null, encode_item_ref),
        CborValue::semantic_ref(inst.interface_hash),
        CborValue::Bytes(inst.instance_bytes.clone()),
    ]))
}

pub(super) fn encode_evidence_projection(
    evidence: &EvidenceProjection,
) -> Result<CborValue, SidecarError> {
    check_strictly_sorted(&evidence.instances, "evidence.instances", |a, b| {
        a.item_ref.cmp(&b.item_ref)
    })?;
    check_strictly_sorted(&evidence.sites, "evidence.sites", |a, b| {
        a.node
            .cmp(&b.node)
            .then_with(|| a.kind.cmp(&b.kind))
            .then_with(|| a.dict_index.cmp(&b.dict_index))
    })?;

    let instances = evidence
        .instances
        .iter()
        .map(encode_instance_evidence_entry)
        .collect::<Result<Vec<_>, SidecarError>>()?;
    let sites: Vec<CborValue> = evidence.sites.iter().map(encode_evidence_site).collect();

    Ok(CborValue::Array(vec![
        CborValue::Unsigned(u64::from(evidence.schema)),
        CborValue::Array(instances),
        CborValue::Array(sites),
    ]))
}

fn encode_instance_evidence_entry(
    entry: &InstanceEvidenceEntry,
) -> Result<CborValue, SidecarError> {
    let kind = match &entry.kind {
        InstanceEvidenceKind::Declared {
            instance_id,
            type_params,
        } => CborValue::Array(vec![
            CborValue::Unsigned(INST_KIND_DECLARED),
            instance_id.to_cbor()?,
            CborValue::Array(
                type_params
                    .iter()
                    .map(|p| CborValue::from(p.as_str()))
                    .collect(),
            ),
        ]),
        InstanceEvidenceKind::ExplicitDictionary { def_id } => CborValue::Array(vec![
            CborValue::Unsigned(INST_KIND_EXPLICIT_DICT),
            def_id.to_cbor(),
        ]),
    };
    Ok(CborValue::Array(vec![
        encode_item_ref(entry.item_ref),
        kind,
        CborValue::semantic_ref(entry.instance_hash),
        CborValue::Bytes(entry.instance_bytes.clone()),
    ]))
}

fn encode_evidence_site(site: &EvidenceSite) -> CborValue {
    let kind_tag = match site.kind {
        EvidenceSiteKind::Method => SITE_KIND_METHOD,
        EvidenceSiteKind::DictArg => SITE_KIND_DICT_ARG,
    };
    let mode_tag = match site.mode {
        EvidenceMode::Static => MODE_STATIC,
        EvidenceMode::Dynamic => MODE_DYNAMIC,
        EvidenceMode::Parameterized => MODE_PARAMETERIZED,
    };
    CborValue::Array(vec![
        encode_node_ref(&site.node),
        site.owner.as_ref().map_or(CborValue::Null, DefId::to_cbor),
        CborValue::Unsigned(kind_tag),
        CborValue::from(site.dict_index),
        CborValue::Unsigned(mode_tag),
        CborValue::semantic_ref(site.evidence_hash),
        site.instance_hash
            .map_or(CborValue::Null, CborValue::semantic_ref),
        CborValue::Bytes(site.evidence_bytes.clone()),
    ])
}

pub(super) fn encode_bodies_projection(
    bodies: &BodiesProjection,
) -> Result<CborValue, SidecarError> {
    check_strictly_sorted(&bodies.items, "bodies.items", |a, b| {
        a.item_ref.cmp(&b.item_ref)
    })?;
    let items = bodies
        .items
        .iter()
        .map(encode_body_entry)
        .collect::<Result<Vec<_>, SidecarError>>()?;
    Ok(CborValue::Array(vec![
        CborValue::Unsigned(u64::from(bodies.schema)),
        CborValue::Array(items),
    ]))
}

fn encode_body_entry(entry: &BodyEntry) -> Result<CborValue, SidecarError> {
    check_strictly_sorted(&entry.references, "bodies.references", Ord::cmp)?;
    let refs: Vec<CborValue> = entry.references.iter().map(ValueId::wire).collect();
    Ok(CborValue::Array(vec![
        encode_item_ref(entry.item_ref),
        entry.def_id.to_cbor(),
        entry.value_id.wire(),
        CborValue::semantic_ref(entry.body_hash),
        CborValue::Array(refs),
    ]))
}

pub(super) fn encode_metadata_projection(
    metadata: &MetadataProjection,
) -> Result<CborValue, SidecarError> {
    check_strictly_sorted(&metadata.modules, "metadata.modules", |a, b| {
        a.module_index.cmp(&b.module_index)
    })?;
    let modules = metadata
        .modules
        .iter()
        .map(encode_module_metadata_entry)
        .collect::<Result<Vec<_>, SidecarError>>()?;
    Ok(CborValue::Array(vec![
        CborValue::Unsigned(u64::from(metadata.schema)),
        CborValue::Array(modules),
    ]))
}

fn encode_module_metadata_entry(entry: &ModuleMetadataEntry) -> Result<CborValue, SidecarError> {
    let bytes = entry.metadata.encode_canonical()?;
    Ok(CborValue::Array(vec![
        CborValue::from(entry.module_index),
        CborValue::from(entry.module_name.as_str()),
        CborValue::semantic_ref(entry.artifact_hash),
        CborValue::Bytes(bytes),
    ]))
}

fn encode_item_ref(item: ItemRef) -> CborValue {
    CborValue::Array(vec![
        CborValue::from(item.module_index),
        CborValue::from(item.item_index),
    ])
}

fn encode_type_decl_ref(td: TypeDeclRef) -> CborValue {
    CborValue::Array(vec![
        CborValue::from(td.module_index),
        CborValue::from(td.type_index),
    ])
}

fn encode_expr_root(root: &ExprRoot) -> CborValue {
    match root {
        ExprRoot::Body => CborValue::Array(vec![CborValue::Unsigned(EXPR_ROOT_BODY)]),
        ExprRoot::InstanceMethod(name) => CborValue::Array(vec![
            CborValue::Unsigned(EXPR_ROOT_INSTANCE_METHOD),
            CborValue::from(name.as_str()),
        ]),
        ExprRoot::ForeignCatch => {
            CborValue::Array(vec![CborValue::Unsigned(EXPR_ROOT_FOREIGN_CATCH)])
        }
    }
}

fn encode_node_ref(node: &NodeRef) -> CborValue {
    CborValue::Array(vec![
        encode_item_ref(node.item),
        encode_expr_root(&node.root),
        CborValue::Array(node.steps.iter().copied().map(CborValue::from).collect()),
    ])
}

fn check_strictly_sorted<T>(
    items: &[T],
    field: &'static str,
    cmp: impl Fn(&T, &T) -> Ordering,
) -> Result<(), SidecarError> {
    for pair in items.windows(2) {
        if cmp(&pair[0], &pair[1]) != Ordering::Less {
            return Err(SidecarError::NonCanonicalOrder(field));
        }
    }
    Ok(())
}
