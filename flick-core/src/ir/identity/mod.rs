//! Versioned identities for executable bodies of checked native projects.
//!
//! The caller supplies locked origins for every referenced module. These keys
//! describe executable code; checker interfaces and runtime state carry their
//! own dependencies. Unsupported forms cannot be admitted to the store.
use std::collections::{BTreeMap, BTreeSet};

use ciborium::Value;
use flick_ir::{Item, ItemKind};

mod body;
mod closed;
pub use closed::{CodeHash, CodeRef, ValueId, closed_code, visit_code_groups};
#[cfg(test)]
mod tests;

/// BLAKE3-256 of a framed canonical body.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct BodyHash([u8; 32]);

impl BodyHash {
    /// Digest in standard BLAKE3 byte order.
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// The local body's framed bytes and digest.
#[derive(Debug)]
pub struct CanonicalBody {
    bytes: Vec<u8>,
    hash: BodyHash,
    references: BTreeSet<ValueId>,
}

impl CanonicalBody {
    /// Deterministic CBOR containing the domain, schema and payload.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The typed address of these bytes.
    pub fn hash(&self) -> BodyHash {
        self.hash
    }
}

fn frame(domain: &str, payload: Value) -> Option<Vec<u8>> {
    let mut bytes = vec![];
    ciborium::into_writer(
        &Value::Array(vec![domain.into(), 1.into(), payload]),
        &mut bytes,
    )
    .ok()?;
    Some(bytes)
}

/// Canonicalizes a checked value with resolved module origins.
///
/// Returns `None` if a node or its provenance cannot be represented by this
/// schema. The result excludes declaration names, spans and external bodies.
pub fn canonical_body(item: &Item, origins: &BTreeMap<String, String>) -> Option<CanonicalBody> {
    let ItemKind::Value {
        type_params,
        dicts,
        dict_constraints,
        ty,
        body,
        ..
    } = &item.kind
    else {
        return None;
    };
    if !dicts.is_empty() || !dict_constraints.is_empty() {
        return None;
    }
    let mut encoder = body::Encoder::new(origins, type_params);
    let scheme = encoder.optional_type(ty.as_ref())?;
    let expression = encoder.expr(body)?;
    let bytes = frame(
        "flick:body:v1",
        Value::Array(vec![
            u64::try_from(type_params.len()).ok()?.into(),
            scheme,
            expression,
        ]),
    )?;
    let hash = BodyHash(*blake3::hash(&bytes).as_bytes());
    Some(CanonicalBody {
        bytes,
        hash,
        references: encoder.references,
    })
}

#[cfg(test)]
mod vectors;
