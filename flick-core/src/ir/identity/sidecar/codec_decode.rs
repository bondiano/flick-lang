//! Canonical D04 CBOR decoder for [`SemanticSidecar`](super::SemanticSidecar) envelope and primitives.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use super::codec_decode_entries::{
    decode_bodies_projection, decode_contracts_projection, decode_evidence_projection,
    decode_metadata_projection,
};
use super::codec_encode::{EXPR_ROOT_BODY, EXPR_ROOT_FOREIGN_CATCH, EXPR_ROOT_INSTANCE_METHOD};
use super::error::SidecarError;
use super::model::{ExprRoot, ItemRef, NodeRef, TypeDeclRef};
use super::{SIDECAR_DOMAIN, SIDECAR_PROTOCOL, SIDECAR_SCHEMA, SemanticSidecar};
use crate::ir::identity::address::{AddressError, SemanticRef};
use crate::ir::identity::cbor::{CborError, CborValue, DecodeLimits, decode_frame};
use crate::ir::identity::closed::ValueId;
use crate::ir::identity::logical::ModuleIdentity;

pub(super) fn decode_sidecar(
    bytes: &[u8],
    limits: DecodeLimits,
) -> Result<SemanticSidecar, SidecarError> {
    let frame = decode_frame(bytes, SIDECAR_DOMAIN, SIDECAR_SCHEMA, limits)?;
    let [
        protocol_v,
        ir_version_v,
        provenance_v,
        contracts_v,
        evidence_v,
        bodies_v,
        metadata_v,
    ] = expect_array(&frame.payload, "expected 7-element sidecar payload")?
    else {
        return Err(SidecarError::InvalidStructure(
            "expected 7-element sidecar payload",
        ));
    };

    let protocol = decode_u8(protocol_v, "expected u8 sidecar protocol")?;
    if protocol != SIDECAR_PROTOCOL {
        return Err(SidecarError::UnsupportedProtocol {
            expected: SIDECAR_PROTOCOL,
            found: protocol,
        });
    }
    let ir_version = decode_text(ir_version_v)?;
    let provenance = decode_provenance(provenance_v)?;
    let contracts = decode_contracts_projection(contracts_v)?;
    let evidence = decode_evidence_projection(evidence_v)?;
    let bodies = decode_bodies_projection(bodies_v)?;
    let metadata = decode_metadata_projection(metadata_v, limits)?;

    Ok(SemanticSidecar {
        protocol,
        schema: frame.schema,
        ir_version,
        provenance,
        contracts,
        evidence,
        bodies,
        metadata,
    })
}

fn decode_provenance(value: &CborValue) -> Result<BTreeMap<String, ModuleIdentity>, SidecarError> {
    let entries = expect_array(value, "expected provenance entry array")?;
    let mut map = BTreeMap::new();
    for entry in entries {
        let [name_v, id_v] = expect_array(entry, "expected [module_name, module_identity]")? else {
            return Err(SidecarError::InvalidStructure(
                "expected [module_name, module_identity]",
            ));
        };
        let name = decode_text(name_v)?;
        let identity = ModuleIdentity::from_cbor(id_v)?;
        if let Some((prev, _)) = map.last_key_value()
            && &name <= prev
        {
            return Err(SidecarError::NonCanonicalOrder("provenance"));
        }
        map.insert(name, identity);
    }
    Ok(map)
}

pub(super) fn decode_item_ref(value: &CborValue) -> Result<ItemRef, SidecarError> {
    let [m_v, i_v] = expect_array(value, "expected [module_index, item_index] ItemRef")? else {
        return Err(SidecarError::InvalidStructure(
            "expected [module_index, item_index] ItemRef",
        ));
    };
    Ok(ItemRef {
        module_index: decode_u32(m_v, "expected u32 ItemRef.module_index")?,
        item_index: decode_u32(i_v, "expected u32 ItemRef.item_index")?,
    })
}

pub(super) fn decode_type_decl_ref(value: &CborValue) -> Result<TypeDeclRef, SidecarError> {
    let [m_v, t_v] = expect_array(value, "expected [module_index, type_index] TypeDeclRef")? else {
        return Err(SidecarError::InvalidStructure(
            "expected [module_index, type_index] TypeDeclRef",
        ));
    };
    Ok(TypeDeclRef {
        module_index: decode_u32(m_v, "expected u32 TypeDeclRef.module_index")?,
        type_index: decode_u32(t_v, "expected u32 TypeDeclRef.type_index")?,
    })
}

pub(super) fn decode_node_ref(value: &CborValue) -> Result<NodeRef, SidecarError> {
    let [item_v, root_v, steps_v] = expect_array(value, "expected [item, root, steps] NodeRef")?
    else {
        return Err(SidecarError::InvalidStructure(
            "expected [item, root, steps] NodeRef",
        ));
    };
    let item = decode_item_ref(item_v)?;
    let root = match expect_array(root_v, "expected tagged ExprRoot")? {
        [CborValue::Unsigned(EXPR_ROOT_BODY)] => ExprRoot::Body,
        [CborValue::Unsigned(EXPR_ROOT_INSTANCE_METHOD), name_v] => {
            ExprRoot::InstanceMethod(decode_text(name_v)?)
        }
        [CborValue::Unsigned(EXPR_ROOT_FOREIGN_CATCH)] => ExprRoot::ForeignCatch,
        _ => return Err(SidecarError::InvalidStructure("unknown ExprRoot tag")),
    };
    let steps = expect_array(steps_v, "expected NodeRef steps array")?
        .iter()
        .map(|s| decode_u32(s, "expected u32 NodeRef step"))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(NodeRef { item, root, steps })
}

pub(super) fn decode_value_id(value: &CborValue) -> Result<ValueId, SidecarError> {
    let [origin_v, module_v, name_v] =
        expect_array(value, "expected [origin, module, name] ValueId")?
    else {
        return Err(SidecarError::InvalidStructure(
            "expected [origin, module, name] ValueId",
        ));
    };
    Ok(ValueId {
        origin: decode_text(origin_v)?,
        module: decode_text(module_v)?,
        name: decode_text(name_v)?,
    })
}

pub(super) fn decode_section_schema(
    value: &CborValue,
    section: &'static str,
) -> Result<u8, SidecarError> {
    let found = decode_u8(value, "expected u8 section schema")?;
    if found != SIDECAR_SCHEMA {
        return Err(SidecarError::MixedSchema {
            section,
            expected: SIDECAR_SCHEMA,
            found,
        });
    }
    Ok(found)
}

pub(super) fn decode_sorted_vec<T>(
    value: &CborValue,
    field: &'static str,
    decode_item: impl Fn(&CborValue) -> Result<T, SidecarError>,
    cmp: impl Fn(&T, &T) -> Ordering,
) -> Result<Vec<T>, SidecarError> {
    let items = expect_array(value, "expected sorted array")?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let decoded = decode_item(item)?;
        if let Some(prev) = out.last()
            && cmp(prev, &decoded) != Ordering::Less
        {
            return Err(SidecarError::NonCanonicalOrder(field));
        }
        out.push(decoded);
    }
    Ok(out)
}

pub(super) fn decode_ref<T>(value: &CborValue) -> Result<T, SidecarError>
where
    T: TryFrom<SemanticRef, Error = AddressError>,
{
    let reference = value.decode_semantic_ref().map_err(|err| match err {
        CborError::InvalidReference(addr_err) => SidecarError::Address(addr_err),
        other => SidecarError::Cbor(other),
    })?;
    Ok(T::try_from(reference)?)
}

pub(super) fn expect_array<'a>(
    value: &'a CborValue,
    message: &'static str,
) -> Result<&'a [CborValue], SidecarError> {
    value
        .as_array()
        .ok_or(SidecarError::InvalidStructure(message))
}

pub(super) fn decode_text(value: &CborValue) -> Result<String, SidecarError> {
    value
        .as_str()
        .map(str::to_owned)
        .ok_or(SidecarError::InvalidStructure("expected UTF-8 text string"))
}

pub(super) fn decode_bytes(value: &CborValue) -> Result<Vec<u8>, SidecarError> {
    value
        .as_bytes()
        .map(<[u8]>::to_vec)
        .ok_or(SidecarError::InvalidStructure("expected CBOR byte string"))
}

pub(super) fn decode_u8(value: &CborValue, message: &'static str) -> Result<u8, SidecarError> {
    let raw = value
        .as_u64()
        .ok_or(SidecarError::InvalidStructure(message))?;
    u8::try_from(raw).map_err(|_| SidecarError::InvalidStructure(message))
}

pub(super) fn decode_u32(value: &CborValue, message: &'static str) -> Result<u32, SidecarError> {
    let raw = value
        .as_u64()
        .ok_or(SidecarError::InvalidStructure(message))?;
    u32::try_from(raw).map_err(|_| SidecarError::InvalidStructure(message))
}
