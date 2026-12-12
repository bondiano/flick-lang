//! Deterministic D04 canonical CBOR codec for `"flick:code-group:v1"` objects.
//!
//! Wire layout (schema `1`, preserving `tests/semantic-identity/v1.json` byte-for-byte):
//! - Group frame: `["flick:code-group:v1", 1, [member, ...]]` (non-empty, sorted by `CodeMemberId`).
//! - Member: `[member_id, local_digest_32b, [target, ...]]`.
//! - `member_id`:
//!   - `[origin, module, name]` — source `Value` (`application = None`, matches `v1.json`)
//!   - `[origin, module, name, [site_pkg, site_name]]` — applied `Value` (`application = Some`)
//!   - `[1, origin, module, name]` — source `Instance` (`application = None`)
//!   - `[1, origin, module, name, [site_pkg, site_name]]` — applied `Instance` (`application = Some`)
//! - `target`:
//!   - `[0, slot]` — internal SCC member index (`slot < members.len()`)
//!   - `[1, group_digest_32b, member_index]` — pinned external `CodeRef`

use super::{CodeGroup, CodeGroupMember, CodeMemberId, CodeRef, CodeTarget, LocalCodeDigest};
use crate::ir::identity::address::{BodyHash, CodeHash, InstanceHash};
use crate::ir::identity::cbor::{
    CborError, CborValue, DecodeLimits, FrameError, decode_frame, encode_frame,
};
use crate::ir::identity::logical::ModuleId;

const INSTANCE_MEMBER_TAG: u64 = 1;
const TARGET_INTERNAL_TAG: u64 = 0;
const TARGET_EXTERNAL_TAG: u64 = 1;

const WIRE_PROTOCOL: u8 = 1;
const WIRE_BLAKE3: u8 = 1;
const WIRE_SCHEMA: u8 = 1;

pub(super) fn encode_member_id(id: &CodeMemberId) -> CborValue {
    match id {
        CodeMemberId::Value {
            origin,
            module,
            name,
            application: None,
        } => CborValue::Array(vec![
            origin.as_str().into(),
            module.as_str().into(),
            name.as_str().into(),
        ]),
        CodeMemberId::Value {
            origin,
            module,
            name,
            application: Some(site),
        } => CborValue::Array(vec![
            origin.as_str().into(),
            module.as_str().into(),
            name.as_str().into(),
            CborValue::Array(vec![
                site.package.as_str().into(),
                site.name.as_str().into(),
            ]),
        ]),
        CodeMemberId::Instance {
            origin,
            module,
            name,
            application: None,
        } => CborValue::Array(vec![
            CborValue::Unsigned(INSTANCE_MEMBER_TAG),
            origin.as_str().into(),
            module.as_str().into(),
            name.as_str().into(),
        ]),
        CodeMemberId::Instance {
            origin,
            module,
            name,
            application: Some(site),
        } => CborValue::Array(vec![
            CborValue::Unsigned(INSTANCE_MEMBER_TAG),
            origin.as_str().into(),
            module.as_str().into(),
            name.as_str().into(),
            CborValue::Array(vec![
                site.package.as_str().into(),
                site.name.as_str().into(),
            ]),
        ]),
    }
}

pub(super) fn encode_target(target: CodeTarget) -> CborValue {
    match target {
        CodeTarget::Internal { member } => CborValue::Array(vec![
            CborValue::Unsigned(TARGET_INTERNAL_TAG),
            member.into(),
        ]),
        CodeTarget::External(CodeRef { group, member }) => CborValue::Array(vec![
            CborValue::Unsigned(TARGET_EXTERNAL_TAG),
            CborValue::Bytes(group.as_bytes().to_vec()),
            member.into(),
        ]),
    }
}

pub(super) fn encode_group(members: &[CodeGroupMember]) -> Option<Vec<u8>> {
    if members.is_empty() {
        return None;
    }
    let encoded_members: Vec<CborValue> = members
        .iter()
        .map(|member| {
            let targets = member.targets.iter().copied().map(encode_target).collect();
            CborValue::Array(vec![
                encode_member_id(&member.id),
                CborValue::Bytes(member.digest.as_bytes().to_vec()),
                CborValue::Array(targets),
            ])
        })
        .collect();
    encode_frame(
        CodeHash::DOMAIN,
        CodeHash::SCHEMA,
        &CborValue::Array(encoded_members),
    )
    .ok()
}

pub(super) fn decode_group(bytes: &[u8], limits: DecodeLimits) -> Result<CodeGroup, FrameError> {
    let frame = decode_frame(bytes, CodeHash::DOMAIN, CodeHash::SCHEMA, limits)?;
    let CborValue::Array(member_values) = frame.payload else {
        return Err(FrameError::InvalidStructure);
    };
    if member_values.is_empty() {
        return Err(
            CborError::InvalidSemanticValue("code group must have at least one member").into(),
        );
    }
    let member_count = u32::try_from(member_values.len())
        .map_err(|_| CborError::InvalidSemanticValue("code group member count exceeds u32"))?;

    let mut members = Vec::with_capacity(member_values.len());
    for value in &member_values {
        members.push(decode_member(value, member_count)?);
    }
    for pair in members.windows(2) {
        if pair[0].id >= pair[1].id {
            return Err(CborError::InvalidSemanticValue(
                "code group members must be strictly ordered by CodeMemberId",
            )
            .into());
        }
    }

    let hash = CodeHash::from_frame(bytes);
    Ok(CodeGroup {
        hash,
        bytes: bytes.to_vec(),
        members,
    })
}

fn decode_member(value: &CborValue, member_count: u32) -> Result<CodeGroupMember, CborError> {
    let CborValue::Array(items) = value else {
        return Err(CborError::InvalidSemanticValue(
            "expected code group member [id, digest, targets]",
        ));
    };
    let [id_val, digest_val, targets_val] = items.as_slice() else {
        return Err(CborError::InvalidSemanticValue(
            "expected code group member [id, digest, targets]",
        ));
    };
    let id = decode_member_id(id_val)?;
    let raw_digest = decode_digest32(digest_val, "member local digest must be 32 bytes")?;
    let digest = match &id {
        CodeMemberId::Value { .. } => LocalCodeDigest::Body(body_hash_from_digest(raw_digest)?),
        CodeMemberId::Instance { .. } => {
            LocalCodeDigest::Instance(instance_hash_from_digest(raw_digest)?)
        }
    };
    let CborValue::Array(target_vals) = targets_val else {
        return Err(CborError::InvalidSemanticValue(
            "expected array of code member targets",
        ));
    };
    let mut targets = Vec::with_capacity(target_vals.len());
    for target_val in target_vals {
        targets.push(decode_target(target_val, member_count)?);
    }
    Ok(CodeGroupMember {
        id,
        digest,
        targets,
    })
}

fn decode_member_id(value: &CborValue) -> Result<CodeMemberId, CborError> {
    let CborValue::Array(items) = value else {
        return Err(CborError::InvalidSemanticValue(
            "expected CodeMemberId array",
        ));
    };
    match items.as_slice() {
        [
            CborValue::Text(origin),
            CborValue::Text(module),
            CborValue::Text(name),
        ] => {
            validate_non_empty(origin, module, name)?;
            Ok(CodeMemberId::Value {
                origin: origin.clone(),
                module: module.clone(),
                name: name.clone(),
                application: None,
            })
        }
        [
            CborValue::Text(origin),
            CborValue::Text(module),
            CborValue::Text(name),
            site_val,
        ] => {
            validate_non_empty(origin, module, name)?;
            let site = ModuleId::from_cbor(site_val)?;
            Ok(CodeMemberId::Value {
                origin: origin.clone(),
                module: module.clone(),
                name: name.clone(),
                application: Some(site),
            })
        }
        [
            CborValue::Unsigned(INSTANCE_MEMBER_TAG),
            CborValue::Text(origin),
            CborValue::Text(module),
            CborValue::Text(name),
        ] => {
            validate_non_empty(origin, module, name)?;
            Ok(CodeMemberId::Instance {
                origin: origin.clone(),
                module: module.clone(),
                name: name.clone(),
                application: None,
            })
        }
        [
            CborValue::Unsigned(INSTANCE_MEMBER_TAG),
            CborValue::Text(origin),
            CborValue::Text(module),
            CborValue::Text(name),
            site_val,
        ] => {
            validate_non_empty(origin, module, name)?;
            let site = ModuleId::from_cbor(site_val)?;
            Ok(CodeMemberId::Instance {
                origin: origin.clone(),
                module: module.clone(),
                name: name.clone(),
                application: Some(site),
            })
        }
        _ => Err(CborError::InvalidSemanticValue(
            "invalid CodeMemberId wire shape",
        )),
    }
}

fn decode_target(value: &CborValue, member_count: u32) -> Result<CodeTarget, CborError> {
    let CborValue::Array(items) = value else {
        return Err(CborError::InvalidSemanticValue("expected CodeTarget array"));
    };
    match items.as_slice() {
        [
            CborValue::Unsigned(TARGET_INTERNAL_TAG),
            CborValue::Unsigned(slot),
        ] => {
            let member = u32::try_from(*slot)
                .map_err(|_| CborError::InvalidSemanticValue("internal slot overflows u32"))?;
            if member >= member_count {
                return Err(CborError::InvalidSemanticValue(
                    "internal SCC member slot out of bounds",
                ));
            }
            Ok(CodeTarget::Internal { member })
        }
        [
            CborValue::Unsigned(TARGET_EXTERNAL_TAG),
            digest_val,
            CborValue::Unsigned(slot),
        ] => {
            let digest = decode_digest32(digest_val, "external CodeHash digest must be 32 bytes")?;
            let group = code_hash_from_digest(digest)?;
            let member = u32::try_from(*slot)
                .map_err(|_| CborError::InvalidSemanticValue("external member overflows u32"))?;
            Ok(CodeTarget::External(CodeRef { group, member }))
        }
        _ => Err(CborError::InvalidSemanticValue(
            "invalid CodeTarget wire tag or arity",
        )),
    }
}

fn validate_non_empty(origin: &str, module: &str, name: &str) -> Result<(), CborError> {
    if origin.is_empty() || module.is_empty() || name.is_empty() {
        return Err(CborError::InvalidSemanticValue(
            "CodeMemberId origin, module, and name must be non-empty",
        ));
    }
    Ok(())
}

fn decode_digest32(value: &CborValue, message: &'static str) -> Result<[u8; 32], CborError> {
    let CborValue::Bytes(bytes) = value else {
        return Err(CborError::InvalidSemanticValue(message));
    };
    bytes
        .as_slice()
        .try_into()
        .map_err(|_| CborError::InvalidSemanticValue(message))
}

fn wire_envelope(domain: u8, digest: [u8; 32]) -> [u8; 36] {
    let mut wire = [0_u8; 36];
    wire[..4].copy_from_slice(&[WIRE_PROTOCOL, WIRE_BLAKE3, domain, WIRE_SCHEMA]);
    wire[4..].copy_from_slice(&digest);
    wire
}

fn body_hash_from_digest(digest: [u8; 32]) -> Result<BodyHash, CborError> {
    BodyHash::from_wire(&wire_envelope(BodyHash::DOMAIN_TAG, digest))
        .map_err(CborError::InvalidReference)
}

fn instance_hash_from_digest(digest: [u8; 32]) -> Result<InstanceHash, CborError> {
    InstanceHash::from_wire(&wire_envelope(InstanceHash::DOMAIN_TAG, digest))
        .map_err(CborError::InvalidReference)
}

fn code_hash_from_digest(digest: [u8; 32]) -> Result<CodeHash, CborError> {
    CodeHash::from_wire(&wire_envelope(CodeHash::DOMAIN_TAG, digest))
        .map_err(CborError::InvalidReference)
}
