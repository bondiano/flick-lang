//! Canonical D04 CBOR of result manifests and action records.
//!
//! ```text
//! result = ["flick:action-result:v1", 1, [[name, output]...]]   // sorted by name
//! record = ["flick:action-record:v1", 1, [action, result_manifest]]
//! ```

use std::collections::BTreeMap;

use super::{
    ACTION_RECORD_DOMAIN, ACTION_RECORD_SCHEMA, ACTION_RESULT_DOMAIN, ACTION_RESULT_SCHEMA,
};
use crate::ir::identity::address::{ActionKey, ManifestHash};
use crate::ir::identity::cbor::{CborValue, DecodeLimits, decode_frame, encode_frame};
use crate::ir::identity::manifest::ManifestError;
use crate::ir::identity::manifest::codec::{decode_list, ensure_sorted, items, reference, typed};
use crate::ir::identity::store::ContentId;

pub(super) fn encode_result(
    outputs: &BTreeMap<String, ContentId>,
) -> Result<Vec<u8>, ManifestError> {
    if outputs.contains_key("") {
        return Err(ManifestError::InvalidStructure("an output has a name"));
    }
    let entries = (outputs.iter())
        .map(|(name, &id)| CborValue::Array(vec![CborValue::from(name.as_str()), reference(id)]))
        .collect();
    Ok(encode_frame(
        ACTION_RESULT_DOMAIN,
        ACTION_RESULT_SCHEMA,
        &CborValue::Array(entries),
    )?)
}

pub(super) fn decode_result(
    bytes: &[u8],
    limits: DecodeLimits,
) -> Result<BTreeMap<String, ContentId>, ManifestError> {
    let frame = decode_frame(bytes, ACTION_RESULT_DOMAIN, ACTION_RESULT_SCHEMA, limits)?;
    let entries = decode_list(&frame.payload, |entry| {
        let invalid = ManifestError::InvalidStructure("expected [name, output]");
        let [CborValue::Text(name), id] = items(entry, "expected [name, output]")? else {
            return Err(invalid);
        };
        let wire = id.as_bytes().ok_or(invalid)?;
        if name.is_empty() {
            return Err(ManifestError::InvalidStructure("an output has a name"));
        }
        Ok((name.clone(), ContentId::from_wire(wire)?))
    })?;
    ensure_sorted(&entries, |a, b| a.0 < b.0, "outputs")?;
    Ok(entries.into_iter().collect())
}

pub(in crate::ir::identity) fn encode_record(action: ActionKey, result: ManifestHash) -> Vec<u8> {
    let payload = CborValue::Array(vec![reference(action), reference(result)]);
    encode_frame(ACTION_RECORD_DOMAIN, ACTION_RECORD_SCHEMA, &payload)
        .expect("a record of two addresses encodes")
}

/// The result manifest the record `bytes` names for `action`; the record of
/// another action is an error, so a record kept under the wrong name never
/// answers.
pub(super) fn decode_record(
    bytes: &[u8],
    action: ActionKey,
) -> Result<ManifestHash, ManifestError> {
    let frame = decode_frame(
        bytes,
        ACTION_RECORD_DOMAIN,
        ACTION_RECORD_SCHEMA,
        DecodeLimits::DEFAULT,
    )?;
    let [recorded, result] = items(&frame.payload, "expected [action, result]")? else {
        return Err(ManifestError::InvalidStructure("expected [action, result]"));
    };
    if typed::<ActionKey>(recorded)? != action {
        return Err(ManifestError::InvalidStructure(
            "the record of another action",
        ));
    }
    typed(result)
}
