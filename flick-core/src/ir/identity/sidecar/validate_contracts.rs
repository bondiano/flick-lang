//! Strict cross-validation of Projection 1 (semantic contracts) against [`flick_ir::Program`].

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{ItemKind, Module, Program};

use super::SemanticSidecar;
use super::build_contracts::{compute_module_interface_hash, item_matches_def};
use super::error::SidecarError;
use super::model::{ContractVisibility, ContractsProjection, DeclarationContract, ModuleContracts};
use super::scope::{def_id_matches_module, resolve_item};
use super::validate::check_order;
use crate::iface::{Decl, Namespace};
use crate::ir::identity::address::{InterfaceHash, TypeHash};
use crate::ir::identity::cbor::{CborValue, DecodeLimits, decode_frame, encode_frame};
use crate::ir::identity::evidence::InstanceId;
use crate::ir::identity::logical::{DefId, ModuleIdentity, TypeId, decl_tag, namespace_tag};
use crate::ir::identity::types::{
    INTERFACE_TAG_EXPORT, INTERFACE_TAG_INSTANCE, INTERFACE_TAG_MODULE_SIGNATURE,
    INTERFACE_TAG_TYPE_DEF,
};

pub(super) type InstanceContractShape = (usize, Vec<CborValue>);

pub(super) struct ValidatedContracts {
    pub(super) defs_by_module: BTreeMap<u32, BTreeSet<DefId>>,
    pub(super) instance_shapes: BTreeMap<InstanceId, InstanceContractShape>,
}

pub(super) fn validate_contracts(
    program: &Program,
    sidecar: &SemanticSidecar,
    contracts: &ContractsProjection,
) -> Result<ValidatedContracts, SidecarError> {
    check_order(&contracts.modules, "contracts.modules", |a, b| {
        a.module_index.cmp(&b.module_index)
    })?;
    let mut defs_by_module = BTreeMap::new();
    let mut instance_shapes = BTreeMap::new();
    for mc in &contracts.modules {
        let module_defs = validate_module_contracts(program, sidecar, mc, &mut instance_shapes)?;
        defs_by_module.insert(mc.module_index, module_defs);
    }
    Ok(ValidatedContracts {
        defs_by_module,
        instance_shapes,
    })
}

fn validate_module_contracts(
    program: &Program,
    sidecar: &SemanticSidecar,
    mc: &ModuleContracts,
    instance_shapes: &mut BTreeMap<InstanceId, InstanceContractShape>,
) -> Result<BTreeSet<DefId>, SidecarError> {
    let ir_module = program
        .modules
        .get(mc.module_index as usize)
        .filter(|m| m.name == mc.module_name)
        .ok_or_else(|| SidecarError::DanglingModuleRef {
            module_index: mc.module_index,
            module_name: mc.module_name.clone(),
        })?;
    if sidecar.provenance.get(&mc.module_name) != Some(&mc.module_identity) {
        return Err(SidecarError::ContradictoryFact {
            kind: "module_identity",
            detail: format!(
                "module `{}` identity disagrees with sidecar provenance",
                mc.module_name
            ),
        });
    }
    if let Some(sig) = &mc.module_signature {
        validate_interface_frame(
            &sig.bytes,
            INTERFACE_TAG_MODULE_SIGNATURE,
            sig.interface_hash,
            "module_signature",
        )?;
    }

    check_order(&mc.declarations, "contracts.declarations", |a, b| {
        a.def_id.cmp(&b.def_id)
    })?;
    let mut module_defs = BTreeSet::new();
    for decl in &mc.declarations {
        validate_declaration_contract(program, ir_module, mc, decl)?;
        module_defs.insert(decl.def_id.clone());
    }

    check_order(&mc.support_types, "contracts.support_types", |a, b| {
        a.entity
            .cmp(&b.entity)
            .then_with(|| a.owner_path.cmp(&b.owner_path))
    })?;
    for st in &mc.support_types {
        validate_interface_frame(
            &st.type_def_bytes,
            INTERFACE_TAG_TYPE_DEF,
            st.interface_hash,
            "support_type",
        )?;
    }

    validate_module_instance_contracts(program, sidecar, mc, instance_shapes)?;
    validate_module_hashes(mc)?;
    Ok(module_defs)
}

fn validate_module_instance_contracts(
    program: &Program,
    sidecar: &SemanticSidecar,
    mc: &ModuleContracts,
    instance_shapes: &mut BTreeMap<InstanceId, InstanceContractShape>,
) -> Result<(), SidecarError> {
    check_order(&mc.instances, "contracts.instances", |a, b| {
        a.instance_id.cmp(&b.instance_id)
    })?;
    for inst in &mc.instances {
        if inst.instance_id.module != mc.module_identity {
            return Err(SidecarError::DanglingInstanceId(Box::new(
                inst.instance_id.clone(),
            )));
        }
        let payload = validate_interface_frame(
            &inst.instance_bytes,
            INTERFACE_TAG_INSTANCE,
            inst.interface_hash,
            "instance_contract",
        )?;
        instance_shapes.insert(
            inst.instance_id.clone(),
            extract_instance_contract_shape(&payload)?,
        );
        if let Some(item_ref) = inst.item_ref {
            if item_ref.module_index != mc.module_index {
                return Err(SidecarError::DanglingItemRef(item_ref));
            }
            let (_, item) = resolve_item(program, item_ref)?;
            let ItemKind::Instance { info, .. } = &item.kind else {
                return Err(SidecarError::DanglingItemRef(item_ref));
            };
            let resolved =
                InstanceId::from_provenance(&info.module, &info.name, &sidecar.provenance)?;
            if resolved != inst.instance_id {
                return Err(SidecarError::DanglingInstanceId(Box::new(
                    inst.instance_id.clone(),
                )));
            }
        }
    }
    Ok(())
}

fn validate_module_hashes(mc: &ModuleContracts) -> Result<(), SidecarError> {
    let expected_exposed = compute_module_interface_hash(
        &mc.module_identity,
        &mc.declarations,
        Some(ContractVisibility::Exposed),
        &mc.support_types,
        &mc.instances,
        mc.module_signature.as_ref(),
        &mc.suspended,
    )?;
    if expected_exposed != mc.exposed_interface_hash {
        return Err(SidecarError::ContradictoryFact {
            kind: "exposed_interface_hash",
            detail: format!("module `{}` exposed hash mismatch", mc.module_name),
        });
    }
    let expected_private = compute_module_interface_hash(
        &mc.module_identity,
        &mc.declarations,
        None,
        &mc.support_types,
        &mc.instances,
        mc.module_signature.as_ref(),
        &mc.suspended,
    )?;
    if expected_private != mc.private_interface_hash {
        return Err(SidecarError::ContradictoryFact {
            kind: "private_interface_hash",
            detail: format!("module `{}` private hash mismatch", mc.module_name),
        });
    }
    Ok(())
}

fn validate_declaration_contract(
    program: &Program,
    ir_module: &Module,
    mc: &ModuleContracts,
    decl: &DeclarationContract,
) -> Result<(), SidecarError> {
    if !def_id_matches_module(&decl.def_id, &mc.module_identity) {
        return Err(SidecarError::DanglingDefId(Box::new(decl.def_id.clone())));
    }
    let export_node = validate_interface_frame(
        &decl.export_bytes,
        INTERFACE_TAG_EXPORT,
        decl.interface_hash,
        "declaration_interface_hash",
    )?;
    let CborValue::Array(fields) = &export_node else {
        return Err(SidecarError::InvalidStructure("expected export array"));
    };
    let [entity_v, d_tag_v, _parent, scheme_v, def_v, _blocked] = fields.as_slice() else {
        return Err(SidecarError::InvalidStructure("expected 6-element export"));
    };
    verify_export_entity_matches_def(entity_v, d_tag_v, &decl.def_id, &mc.module_identity)?;
    validate_decl_derived_hashes(decl, scheme_v, def_v)?;
    validate_decl_program_links(program, ir_module, mc, decl)
}

fn validate_decl_derived_hashes(
    decl: &DeclarationContract,
    scheme_v: &CborValue,
    def_v: &CborValue,
) -> Result<(), SidecarError> {
    let expected_type_hash = if scheme_v.is_null() {
        None
    } else {
        let framed = encode_frame(TypeHash::DOMAIN, TypeHash::SCHEMA, scheme_v)?;
        Some(TypeHash::from_payload(&framed))
    };
    if decl.type_hash != expected_type_hash {
        return Err(SidecarError::ContradictoryFact {
            kind: "type_hash",
            detail: format!(
                "declaration `{}` TypeHash disagrees with canonical export scheme",
                decl.def_id.entity().name
            ),
        });
    }
    if def_v.is_null() {
        if decl.type_def_hash.is_some() {
            return Err(SidecarError::ContradictoryFact {
                kind: "type_def_hash",
                detail: format!(
                    "declaration `{}` carries TypeDef hash despite null definition",
                    decl.def_id.entity().name
                ),
            });
        }
    } else if scheme_v.is_null() {
        let wrapped =
            CborValue::Array(vec![CborValue::from(INTERFACE_TAG_TYPE_DEF), def_v.clone()]);
        let framed = encode_frame(InterfaceHash::DOMAIN, InterfaceHash::SCHEMA, &wrapped)?;
        if decl.type_def_hash != Some(InterfaceHash::from_payload(&framed)) {
            return Err(SidecarError::ContradictoryFact {
                kind: "type_def_hash",
                detail: format!(
                    "declaration `{}` TypeDef InterfaceHash disagrees with canonical export",
                    decl.def_id.entity().name
                ),
            });
        }
    } else if decl.type_def_hash.is_none() {
        return Err(SidecarError::ContradictoryFact {
            kind: "type_def_hash",
            detail: format!(
                "declaration `{}` missing TypeDef InterfaceHash for non-null definition",
                decl.def_id.entity().name
            ),
        });
    }
    if decl.type_id != TypeId::from_definition(decl.def_id.clone()) {
        return Err(SidecarError::ContradictoryFact {
            kind: "type_id",
            detail: format!(
                "declaration `{}` nominal TypeId disagrees with DefId",
                decl.def_id.entity().name
            ),
        });
    }
    Ok(())
}

fn validate_decl_program_links(
    program: &Program,
    ir_module: &Module,
    mc: &ModuleContracts,
    decl: &DeclarationContract,
) -> Result<(), SidecarError> {
    if let Some(item_ref) = decl.item_ref {
        if item_ref.module_index != mc.module_index {
            return Err(SidecarError::DanglingItemRef(item_ref));
        }
        let (_, item) = resolve_item(program, item_ref)?;
        if !item_matches_def(item, &decl.def_id) {
            return Err(SidecarError::DanglingItemRef(item_ref));
        }
    } else if mc.module_signature.is_none()
        && !module_supports_unlinked_decl(ir_module, &decl.def_id)
    {
        return Err(SidecarError::DanglingDefId(Box::new(decl.def_id.clone())));
    }

    if let Some(td_ref) = decl.type_decl_ref {
        if td_ref.module_index != mc.module_index {
            return Err(SidecarError::DanglingTypeDeclRef(td_ref));
        }
        let td = ir_module
            .types
            .get(td_ref.type_index as usize)
            .ok_or(SidecarError::DanglingTypeDeclRef(td_ref))?;
        if decl.def_id.entity().namespace != Namespace::Type || td.name != decl.def_id.entity().name
        {
            return Err(SidecarError::DanglingTypeDeclRef(td_ref));
        }
    }
    Ok(())
}

fn module_supports_unlinked_decl(ir_module: &Module, def_id: &DefId) -> bool {
    let name = def_id.entity().name.as_str();
    match def_id.declaration() {
        Decl::Let | Decl::Foreign => ir_module
            .items
            .iter()
            .any(|item| item_matches_def(item, def_id)),
        Decl::Service => ir_module
            .items
            .iter()
            .any(|item| matches!(&item.kind, ItemKind::Service { name: n, .. } if n == name)),
        Decl::Constructor => {
            ir_module
                .items
                .iter()
                .any(|item| matches!(&item.kind, ItemKind::Constructor(c) if c.name == name))
                || ir_module
                    .types
                    .iter()
                    .any(|td| td.constructors.iter().any(|c| c.name == name))
        }
        _ => true,
    }
}

fn verify_export_entity_matches_def(
    entity_v: &CborValue,
    d_tag_v: &CborValue,
    def_id: &DefId,
    module_identity: &ModuleIdentity,
) -> Result<(), SidecarError> {
    let CborValue::Array(parts) = entity_v else {
        return Err(SidecarError::InvalidStructure(
            "expected export entity array",
        ));
    };
    let [mod_v, CborValue::Unsigned(ns), CborValue::Text(name)] = parts.as_slice() else {
        return Err(SidecarError::InvalidStructure(
            "expected [module, ns, name]",
        ));
    };
    let CborValue::Array(mod_parts) = mod_v else {
        return Err(SidecarError::InvalidStructure("expected tagged module ref"));
    };
    let [CborValue::Unsigned(1), id_cbor] = mod_parts.as_slice() else {
        return Err(SidecarError::ContradictoryFact {
            kind: "export_entity",
            detail: "export entity must carry provenance-resolved ModuleIdentity".into(),
        });
    };
    let decoded_id = ModuleIdentity::from_cbor(id_cbor)?;
    if &decoded_id != module_identity
        || *ns != namespace_tag(def_id.entity().namespace)
        || name != &def_id.entity().name
        || d_tag_v.as_u64() != Some(decl_tag(def_id.declaration()))
    {
        return Err(SidecarError::ContradictoryFact {
            kind: "export_entity",
            detail: format!(
                "canonical export bytes disagree with DefId `{}`",
                def_id.entity().name
            ),
        });
    }
    Ok(())
}

fn validate_interface_frame(
    bytes: &[u8],
    expected_tag: u8,
    expected_hash: InterfaceHash,
    kind: &'static str,
) -> Result<CborValue, SidecarError> {
    let frame = decode_frame(
        bytes,
        InterfaceHash::DOMAIN,
        InterfaceHash::SCHEMA,
        DecodeLimits::DEFAULT,
    )?;
    if InterfaceHash::from_payload(bytes) != expected_hash {
        return Err(SidecarError::ContradictoryFact {
            kind,
            detail: "stored InterfaceHash disagrees with canonical interface bytes".into(),
        });
    }
    let CborValue::Array(items) = frame.payload else {
        return Err(SidecarError::InvalidStructure(
            "expected [tag, payload] interface node",
        ));
    };
    let [CborValue::Unsigned(tag), payload] = items.as_slice() else {
        return Err(SidecarError::InvalidStructure(
            "expected [tag, payload] interface node",
        ));
    };
    if *tag != u64::from(expected_tag) {
        return Err(SidecarError::ContradictoryFact {
            kind,
            detail: format!("expected interface tag {expected_tag}, found {tag}"),
        });
    }
    Ok(payload.clone())
}

fn extract_instance_contract_shape(
    payload: &CborValue,
) -> Result<InstanceContractShape, SidecarError> {
    let CborValue::Array(fields) = payload else {
        return Err(SidecarError::InvalidStructure(
            "expected 5-element instance contract",
        ));
    };
    let [_implicit, _module, vars_v, _context, head_v] = fields.as_slice() else {
        return Err(SidecarError::InvalidStructure(
            "expected 5-element instance contract",
        ));
    };
    let vars_len = vars_v
        .as_array()
        .ok_or(SidecarError::InvalidStructure(
            "expected instance vars array",
        ))?
        .len();
    Ok((vars_len, peel_cbor_app_args(head_v)))
}

fn peel_cbor_app_args(mut value: &CborValue) -> Vec<CborValue> {
    let mut args = Vec::new();
    while let CborValue::Array(items) = value {
        if let [CborValue::Unsigned(8), func, arg] = items.as_slice() {
            args.push(arg.clone());
            value = func;
        } else {
            break;
        }
    }
    args.reverse();
    args
}
