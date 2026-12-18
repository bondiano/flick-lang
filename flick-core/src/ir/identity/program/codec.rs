//! Canonical D04 CBOR of program manifests.
//!
//! ```text
//! payload = [semantics, packages, modules, entrypoints]
//! semantics = [1, ir_version, interface_version]
//! package = [name, package_snapshot]           // sorted by name
//! module = [name, module_manifest]             // in initialization order
//! entry = [module, name, def_id, code | null]  // sorted by module, then name
//! code = [code_group, member]
//! ```

use std::collections::BTreeSet;

use super::{Entrypoint, PROGRAM_MANIFEST_DOMAIN, PROGRAM_MANIFEST_SCHEMA, ProgramManifest};
use crate::ir::identity::cbor::{CborValue, DecodeLimits, decode_frame, encode_frame};
use crate::ir::identity::closed::CodeRef;
use crate::ir::identity::logical::DefId;
use crate::ir::identity::manifest::ManifestError;
use crate::ir::identity::manifest::codec::{decode_list, ensure_sorted, items, reference, typed};
use crate::ir::identity::package::codec::{
    decode_map, decode_semantics, encode_map, encode_semantics,
};

pub(super) fn encode(manifest: &ProgramManifest) -> Result<Vec<u8>, ManifestError> {
    check(manifest)?;
    let payload = CborValue::Array(vec![
        encode_semantics(&manifest.semantics),
        encode_map(&manifest.packages),
        CborValue::Array(
            (manifest.modules.iter())
                .map(|(name, hash)| CborValue::Array(vec![name.as_str().into(), reference(*hash)]))
                .collect(),
        ),
        CborValue::Array(manifest.entrypoints.iter().map(encode_entry).collect()),
    ]);
    Ok(encode_frame(
        PROGRAM_MANIFEST_DOMAIN,
        PROGRAM_MANIFEST_SCHEMA,
        &payload,
    )?)
}

pub(super) fn decode(bytes: &[u8], limits: DecodeLimits) -> Result<ProgramManifest, ManifestError> {
    let frame = decode_frame(
        bytes,
        PROGRAM_MANIFEST_DOMAIN,
        PROGRAM_MANIFEST_SCHEMA,
        limits,
    )?;
    let invalid = "expected a four-element program manifest";
    let [semantics, packages, modules, entrypoints] = items(&frame.payload, invalid)? else {
        return Err(ManifestError::InvalidStructure(invalid));
    };
    let manifest = ProgramManifest {
        semantics: decode_semantics(semantics)?,
        packages: decode_map(packages, "packages")?,
        modules: decode_list(modules, |entry| {
            match items(entry, "expected [name, manifest]")? {
                [CborValue::Text(name), hash] => Ok((name.clone(), typed(hash)?)),
                _ => Err(ManifestError::InvalidStructure("expected [name, manifest]")),
            }
        })?,
        entrypoints: decode_list(entrypoints, decode_entry)?,
    };
    check(&manifest)?;
    Ok(manifest)
}

/// Names are non-empty, each module appears once and entries are sorted,
/// so every manifest the decoder accepts re-encodes to its own bytes.
fn check(manifest: &ProgramManifest) -> Result<(), ManifestError> {
    let mut seen = BTreeSet::new();
    if !(manifest.modules.iter()).all(|(name, _)| !name.is_empty() && seen.insert(name)) {
        return Err(ManifestError::InvalidStructure(
            "each module appears once, by a name",
        ));
    }
    if (manifest.entrypoints.iter()).any(|e| e.module.is_empty() || e.name.is_empty()) {
        return Err(ManifestError::InvalidStructure(
            "an entry names a module and a value",
        ));
    }
    ensure_sorted(
        &manifest.entrypoints,
        |a, b| a.key() < b.key(),
        "entrypoints",
    )
}

fn encode_entry(entry: &Entrypoint) -> CborValue {
    let code = entry.code.map_or(CborValue::Null, |code| {
        CborValue::Array(vec![
            reference(code.group),
            CborValue::Unsigned(u64::from(code.member)),
        ])
    });
    CborValue::Array(vec![
        entry.module.as_str().into(),
        entry.name.as_str().into(),
        entry.def_id.to_cbor(),
        code,
    ])
}

fn decode_entry(value: &CborValue) -> Result<Entrypoint, ManifestError> {
    let invalid = "expected [module, name, def_id, code | null]";
    let [CborValue::Text(module), CborValue::Text(name), def_id, code] = items(value, invalid)?
    else {
        return Err(ManifestError::InvalidStructure(invalid));
    };
    let code = match code {
        CborValue::Null => None,
        code => match items(code, "expected [code_group, member]")? {
            [group, CborValue::Unsigned(member)] => Some(CodeRef {
                group: typed(group)?,
                member: u32::try_from(*member)
                    .map_err(|_| ManifestError::InvalidStructure("a member index fits 32 bits"))?,
            }),
            _ => {
                return Err(ManifestError::InvalidStructure(
                    "expected [code_group, member]",
                ));
            }
        },
    };
    Ok(Entrypoint {
        module: module.clone(),
        name: name.clone(),
        def_id: DefId::from_cbor(def_id)?,
        code,
    })
}
