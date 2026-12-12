//! Canonical D04 CBOR projection decoders for contracts, evidence, bodies, and metadata.

use std::collections::BTreeMap;

use super::codec_decode::{
    decode_bytes, decode_item_ref, decode_node_ref, decode_ref, decode_section_schema,
    decode_sorted_vec, decode_text, decode_type_decl_ref, decode_u32, decode_value_id,
    expect_array,
};
use super::codec_encode::{
    INST_KIND_DECLARED, INST_KIND_EXPLICIT_DICT, MODE_DYNAMIC, MODE_PARAMETERIZED, MODE_STATIC,
    SITE_KIND_DICT_ARG, SITE_KIND_METHOD, VIS_EXPOSED, VIS_PRIVATE,
};
use super::error::SidecarError;
use super::model::{
    BodiesProjection, BodyEntry, CanonicalContractBytes, ContractVisibility, ContractsProjection,
    DeclarationContract, EvidenceProjection, EvidenceSite, EvidenceSiteKind, InstanceContract,
    InstanceEvidenceEntry, InstanceEvidenceKind, MetadataProjection, ModuleContracts,
    ModuleMetadataEntry, SupportTypeContract,
};
use crate::iface::{Entity, Namespace};
use crate::ir::identity::address::{
    ArtifactHash, BodyHash, EvidenceHash, InstanceHash, InterfaceHash, TypeHash,
};
use crate::ir::identity::cbor::{CborValue, DecodeLimits};
use crate::ir::identity::evidence::{EvidenceMode, InstanceId};
use crate::ir::identity::logical::{DefId, ModuleIdentity, TypeId};
use crate::ir::identity::metadata::SourceMetadata;

pub(super) fn decode_contracts_projection(
    value: &CborValue,
) -> Result<ContractsProjection, SidecarError> {
    let [schema_v, modules_v] = expect_array(value, "expected [schema, modules] contracts")? else {
        return Err(SidecarError::InvalidStructure(
            "expected [schema, modules] contracts",
        ));
    };
    let schema = decode_section_schema(schema_v, "contracts")?;
    let modules = decode_sorted_vec(
        modules_v,
        "contracts.modules",
        decode_module_contracts,
        |a, b| a.module_index.cmp(&b.module_index),
    )?;
    Ok(ContractsProjection { schema, modules })
}

fn decode_module_contracts(value: &CborValue) -> Result<ModuleContracts, SidecarError> {
    let [
        index_v,
        name_v,
        identity_v,
        exposed_v,
        private_v,
        sig_v,
        decls_v,
        support_v,
        insts_v,
        susp_v,
    ] = expect_array(value, "expected 10-element module_contracts")?
    else {
        return Err(SidecarError::InvalidStructure(
            "expected 10-element module_contracts",
        ));
    };
    let module_index = decode_u32(index_v, "expected u32 module_index")?;
    let module_name = decode_text(name_v)?;
    let module_identity = ModuleIdentity::from_cbor(identity_v)?;
    let exposed_interface_hash = decode_ref::<InterfaceHash>(exposed_v)?;
    let private_interface_hash = decode_ref::<InterfaceHash>(private_v)?;
    let module_signature = if sig_v.is_null() {
        None
    } else {
        Some(decode_contract_bytes(sig_v)?)
    };
    let declarations = decode_sorted_vec(
        decls_v,
        "contracts.declarations",
        decode_declaration_contract,
        |a, b| a.def_id.cmp(&b.def_id),
    )?;
    let support_types = decode_sorted_vec(
        support_v,
        "contracts.support_types",
        decode_support_type_contract,
        |a, b| {
            a.entity
                .cmp(&b.entity)
                .then_with(|| a.owner_path.cmp(&b.owner_path))
        },
    )?;
    let instances = decode_sorted_vec(
        insts_v,
        "contracts.instances",
        decode_instance_contract,
        |a, b| a.instance_id.cmp(&b.instance_id),
    )?;
    let suspended = decode_suspended(susp_v)?;

    Ok(ModuleContracts {
        module_index,
        module_name,
        module_identity,
        exposed_interface_hash,
        private_interface_hash,
        module_signature,
        declarations,
        support_types,
        instances,
        suspended,
    })
}

fn decode_contract_bytes(value: &CborValue) -> Result<CanonicalContractBytes, SidecarError> {
    let [hash_v, bytes_v] = expect_array(value, "expected [interface_hash, bytes]")? else {
        return Err(SidecarError::InvalidStructure(
            "expected [interface_hash, bytes]",
        ));
    };
    Ok(CanonicalContractBytes {
        interface_hash: decode_ref::<InterfaceHash>(hash_v)?,
        bytes: decode_bytes(bytes_v)?,
    })
}

fn decode_declaration_contract(value: &CborValue) -> Result<DeclarationContract, SidecarError> {
    let [
        def_v,
        vis_v,
        item_v,
        td_v,
        type_id_v,
        iface_v,
        type_hash_v,
        type_def_v,
        export_v,
    ] = expect_array(value, "expected 9-element declaration_contract")?
    else {
        return Err(SidecarError::InvalidStructure(
            "expected 9-element declaration_contract",
        ));
    };
    let def_id = DefId::from_cbor(def_v)?;
    let visibility = match vis_v.as_u64() {
        Some(VIS_EXPOSED) => ContractVisibility::Exposed,
        Some(VIS_PRIVATE) => ContractVisibility::Private,
        _ => {
            return Err(SidecarError::InvalidStructure(
                "unknown ContractVisibility tag",
            ));
        }
    };
    let item_ref = if item_v.is_null() {
        None
    } else {
        Some(decode_item_ref(item_v)?)
    };
    let type_decl_ref = if td_v.is_null() {
        None
    } else {
        Some(decode_type_decl_ref(td_v)?)
    };
    let type_id = if type_id_v.is_null() {
        None
    } else {
        Some(TypeId::from_cbor(type_id_v)?)
    };
    let interface_hash = decode_ref::<InterfaceHash>(iface_v)?;
    let type_hash = if type_hash_v.is_null() {
        None
    } else {
        Some(decode_ref::<TypeHash>(type_hash_v)?)
    };
    let type_def_hash = if type_def_v.is_null() {
        None
    } else {
        Some(decode_ref::<InterfaceHash>(type_def_v)?)
    };
    let export_bytes = decode_bytes(export_v)?;
    Ok(DeclarationContract {
        def_id,
        visibility,
        item_ref,
        type_decl_ref,
        type_id,
        interface_hash,
        type_hash,
        type_def_hash,
        export_bytes,
    })
}

fn decode_support_type_contract(value: &CborValue) -> Result<SupportTypeContract, SidecarError> {
    let [entity_v, owner_v, hash_v, bytes_v] =
        expect_array(value, "expected 4-element support_type_contract")?
    else {
        return Err(SidecarError::InvalidStructure(
            "expected 4-element support_type_contract",
        ));
    };
    let [mod_v, ns_v, name_v] = expect_array(entity_v, "expected [module, ns, name] entity")?
    else {
        return Err(SidecarError::InvalidStructure(
            "expected [module, ns, name] entity",
        ));
    };
    let namespace = match ns_v.as_u64() {
        Some(0) => Namespace::Value,
        Some(1) => Namespace::Type,
        Some(2) => Namespace::Constructor,
        _ => return Err(SidecarError::InvalidStructure("unknown Namespace tag")),
    };
    let entity = Entity {
        module: decode_text(mod_v)?,
        namespace,
        name: decode_text(name_v)?,
    };
    let owner_path = expect_array(owner_v, "expected owner_path array")?
        .iter()
        .map(decode_text)
        .collect::<Result<Vec<_>, _>>()?;
    Ok(SupportTypeContract {
        entity,
        owner_path,
        interface_hash: decode_ref::<InterfaceHash>(hash_v)?,
        type_def_bytes: decode_bytes(bytes_v)?,
    })
}

fn decode_instance_contract(value: &CborValue) -> Result<InstanceContract, SidecarError> {
    let [id_v, item_v, hash_v, bytes_v] =
        expect_array(value, "expected 4-element instance_contract")?
    else {
        return Err(SidecarError::InvalidStructure(
            "expected 4-element instance_contract",
        ));
    };
    Ok(InstanceContract {
        instance_id: InstanceId::from_cbor(id_v)?,
        item_ref: if item_v.is_null() {
            None
        } else {
            Some(decode_item_ref(item_v)?)
        },
        interface_hash: decode_ref::<InterfaceHash>(hash_v)?,
        instance_bytes: decode_bytes(bytes_v)?,
    })
}

fn decode_suspended(value: &CborValue) -> Result<BTreeMap<String, Vec<u32>>, SidecarError> {
    let entries = expect_array(value, "expected suspended array")?;
    let mut map = BTreeMap::new();
    for entry in entries {
        let [name_v, pos_v] = expect_array(entry, "expected [name, positions]")? else {
            return Err(SidecarError::InvalidStructure("expected [name, positions]"));
        };
        let name = decode_text(name_v)?;
        let positions = expect_array(pos_v, "expected positions array")?
            .iter()
            .map(|p| decode_u32(p, "expected u32 suspended position"))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some((prev, _)) = map.last_key_value()
            && &name <= prev
        {
            return Err(SidecarError::NonCanonicalOrder("contracts.suspended"));
        }
        map.insert(name, positions);
    }
    Ok(map)
}

pub(super) fn decode_evidence_projection(
    value: &CborValue,
) -> Result<EvidenceProjection, SidecarError> {
    let [schema_v, instances_v, sites_v] =
        expect_array(value, "expected [schema, instances, sites] evidence")?
    else {
        return Err(SidecarError::InvalidStructure(
            "expected [schema, instances, sites] evidence",
        ));
    };
    let schema = decode_section_schema(schema_v, "evidence")?;
    let instances = decode_sorted_vec(
        instances_v,
        "evidence.instances",
        decode_instance_evidence_entry,
        |a, b| a.item_ref.cmp(&b.item_ref),
    )?;
    let sites = decode_sorted_vec(sites_v, "evidence.sites", decode_evidence_site, |a, b| {
        a.node
            .cmp(&b.node)
            .then_with(|| a.kind.cmp(&b.kind))
            .then_with(|| a.dict_index.cmp(&b.dict_index))
    })?;
    Ok(EvidenceProjection {
        schema,
        instances,
        sites,
    })
}

fn decode_instance_evidence_entry(
    value: &CborValue,
) -> Result<InstanceEvidenceEntry, SidecarError> {
    let [item_v, kind_v, hash_v, bytes_v] =
        expect_array(value, "expected 4-element instance_evidence_entry")?
    else {
        return Err(SidecarError::InvalidStructure(
            "expected 4-element instance_evidence_entry",
        ));
    };
    let item_ref = decode_item_ref(item_v)?;
    let kind_items = expect_array(kind_v, "expected tagged InstanceEvidenceKind")?;
    let kind = match kind_items {
        [CborValue::Unsigned(INST_KIND_DECLARED), inst_v, tps_v] => {
            let instance_id = InstanceId::from_cbor(inst_v)?;
            let type_params = expect_array(tps_v, "expected type_params array")?
                .iter()
                .map(decode_text)
                .collect::<Result<Vec<_>, _>>()?;
            InstanceEvidenceKind::Declared {
                instance_id,
                type_params,
            }
        }
        [CborValue::Unsigned(INST_KIND_EXPLICIT_DICT), def_v] => {
            InstanceEvidenceKind::ExplicitDictionary {
                def_id: DefId::from_cbor(def_v)?,
            }
        }
        _ => {
            return Err(SidecarError::InvalidStructure(
                "unknown InstanceEvidenceKind tag or arity",
            ));
        }
    };
    Ok(InstanceEvidenceEntry {
        item_ref,
        kind,
        instance_hash: decode_ref::<InstanceHash>(hash_v)?,
        instance_bytes: decode_bytes(bytes_v)?,
    })
}

fn decode_evidence_site(value: &CborValue) -> Result<EvidenceSite, SidecarError> {
    let [
        node_v,
        owner_v,
        kind_v,
        dict_idx_v,
        mode_v,
        ev_hash_v,
        inst_hash_v,
        ev_bytes_v,
    ] = expect_array(value, "expected 8-element evidence_site")?
    else {
        return Err(SidecarError::InvalidStructure(
            "expected 8-element evidence_site",
        ));
    };
    let node = decode_node_ref(node_v)?;
    let owner = if owner_v.is_null() {
        None
    } else {
        Some(DefId::from_cbor(owner_v)?)
    };
    let kind = match kind_v.as_u64() {
        Some(SITE_KIND_METHOD) => EvidenceSiteKind::Method,
        Some(SITE_KIND_DICT_ARG) => EvidenceSiteKind::DictArg,
        _ => {
            return Err(SidecarError::InvalidStructure(
                "unknown EvidenceSiteKind tag",
            ));
        }
    };
    let dict_index = decode_u32(dict_idx_v, "expected u32 dict_index")?;
    let mode = match mode_v.as_u64() {
        Some(MODE_STATIC) => EvidenceMode::Static,
        Some(MODE_DYNAMIC) => EvidenceMode::Dynamic,
        Some(MODE_PARAMETERIZED) => EvidenceMode::Parameterized,
        _ => return Err(SidecarError::InvalidStructure("unknown EvidenceMode tag")),
    };
    let evidence_hash = decode_ref::<EvidenceHash>(ev_hash_v)?;
    let instance_hash = if inst_hash_v.is_null() {
        None
    } else {
        Some(decode_ref::<InstanceHash>(inst_hash_v)?)
    };
    let evidence_bytes = decode_bytes(ev_bytes_v)?;
    Ok(EvidenceSite {
        node,
        owner,
        kind,
        dict_index,
        mode,
        evidence_hash,
        instance_hash,
        evidence_bytes,
    })
}

pub(super) fn decode_bodies_projection(
    value: &CborValue,
) -> Result<BodiesProjection, SidecarError> {
    let [schema_v, items_v] = expect_array(value, "expected [schema, items] bodies")? else {
        return Err(SidecarError::InvalidStructure(
            "expected [schema, items] bodies",
        ));
    };
    let schema = decode_section_schema(schema_v, "bodies")?;
    let items = decode_sorted_vec(items_v, "bodies.items", decode_body_entry, |a, b| {
        a.item_ref.cmp(&b.item_ref)
    })?;
    Ok(BodiesProjection { schema, items })
}

fn decode_body_entry(value: &CborValue) -> Result<BodyEntry, SidecarError> {
    let [item_v, def_v, val_v, hash_v, refs_v] =
        expect_array(value, "expected 5-element body_entry")?
    else {
        return Err(SidecarError::InvalidStructure(
            "expected 5-element body_entry",
        ));
    };
    let item_ref = decode_item_ref(item_v)?;
    let def_id = DefId::from_cbor(def_v)?;
    let value_id = decode_value_id(val_v)?;
    let body_hash = decode_ref::<BodyHash>(hash_v)?;
    let references = decode_sorted_vec(refs_v, "bodies.references", decode_value_id, Ord::cmp)?;
    Ok(BodyEntry {
        item_ref,
        def_id,
        value_id,
        body_hash,
        references,
    })
}

pub(super) fn decode_metadata_projection(
    value: &CborValue,
    limits: DecodeLimits,
) -> Result<MetadataProjection, SidecarError> {
    let [schema_v, modules_v] = expect_array(value, "expected [schema, modules] metadata")? else {
        return Err(SidecarError::InvalidStructure(
            "expected [schema, modules] metadata",
        ));
    };
    let schema = decode_section_schema(schema_v, "metadata")?;
    let modules = decode_sorted_vec(
        modules_v,
        "metadata.modules",
        |v| decode_module_metadata_entry(v, limits),
        |a, b| a.module_index.cmp(&b.module_index),
    )?;
    Ok(MetadataProjection { schema, modules })
}

fn decode_module_metadata_entry(
    value: &CborValue,
    limits: DecodeLimits,
) -> Result<ModuleMetadataEntry, SidecarError> {
    let [idx_v, name_v, hash_v, bytes_v] =
        expect_array(value, "expected 4-element module_metadata_entry")?
    else {
        return Err(SidecarError::InvalidStructure(
            "expected 4-element module_metadata_entry",
        ));
    };
    let module_index = decode_u32(idx_v, "expected u32 metadata module_index")?;
    let module_name = decode_text(name_v)?;
    let artifact_hash = decode_ref::<ArtifactHash>(hash_v)?;
    let raw = decode_bytes(bytes_v)?;
    let metadata = SourceMetadata::decode_canonical(&raw, limits)?;
    Ok(ModuleMetadataEntry {
        module_index,
        module_name,
        artifact_hash,
        metadata,
    })
}
