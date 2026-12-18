//! Canonical D04 CBOR of package manifests.
//!
//! ```text
//! payload = [identity | null, semantics, modules, dependencies, plugins, foreign]
//! identity = [name, version, lineage]        // lineage: "local" | "git+…" | "url+…"
//! semantics = [1, ir_version, interface_version]
//! module = [name, module_manifest]           // sorted by name
//! dependency = [name, package_snapshot]      // sorted by name
//! plugin = [id, version, sha256, api_minimum, api_maximum_exclusive]  // sorted by id
//! foreign = [0, module, specifier, artifact] // present
//!         | [1, module, specifier]           // absent
//!         | [2, name]                        // system
//! ```
//!
//! The root encodes the same frame with a null identity.

use std::collections::BTreeMap;

use super::{
    ForeignResource, Lineage, PACKAGE_MANIFEST_DOMAIN, PACKAGE_MANIFEST_SCHEMA, PackageIdentity,
    PackageManifest, PluginPin, SemanticProfile,
};
use crate::ir::identity::address::ManifestHash;
use crate::ir::identity::cbor::{CborValue, DecodeLimits, decode_frame, encode_frame};
use crate::ir::identity::logical::is_valid_logical_package;
use crate::ir::identity::manifest::ManifestError;
use crate::ir::identity::manifest::codec::{decode_list, ensure_sorted, items, reference, typed};

const FOREIGN_PRESENT: u64 = 0;
const FOREIGN_ABSENT: u64 = 1;
const FOREIGN_SYSTEM: u64 = 2;

pub(super) fn encode(
    manifest: &PackageManifest,
    with_identity: bool,
) -> Result<Vec<u8>, ManifestError> {
    ensure_sorted(&manifest.plugins, |a, b| a.id < b.id, "plugins")?;
    ensure_sorted(&manifest.foreign, |a, b| a.key() < b.key(), "foreign")?;
    let identity = if with_identity {
        encode_identity(&manifest.identity)?
    } else {
        CborValue::Null
    };
    let payload = CborValue::Array(vec![
        identity,
        encode_semantics(&manifest.semantics),
        encode_map(&manifest.modules),
        encode_map(&manifest.dependencies),
        CborValue::Array(manifest.plugins.iter().map(encode_plugin).collect()),
        CborValue::Array(manifest.foreign.iter().map(encode_foreign).collect()),
    ]);
    Ok(encode_frame(
        PACKAGE_MANIFEST_DOMAIN,
        PACKAGE_MANIFEST_SCHEMA,
        &payload,
    )?)
}

pub(super) fn decode(bytes: &[u8], limits: DecodeLimits) -> Result<PackageManifest, ManifestError> {
    let frame = decode_frame(
        bytes,
        PACKAGE_MANIFEST_DOMAIN,
        PACKAGE_MANIFEST_SCHEMA,
        limits,
    )?;
    let [identity, semantics, modules, dependencies, plugins, foreign] =
        items(&frame.payload, "expected a six-element package manifest")?
    else {
        return Err(ManifestError::InvalidStructure(
            "expected a six-element package manifest",
        ));
    };
    let manifest = PackageManifest {
        identity: decode_identity(identity)?,
        semantics: decode_semantics(semantics)?,
        modules: decode_map(modules, "modules")?,
        dependencies: decode_map(dependencies, "dependencies")?,
        plugins: decode_list(plugins, decode_plugin)?,
        foreign: decode_list(foreign, decode_foreign)?,
    };
    ensure_sorted(&manifest.plugins, |a, b| a.id < b.id, "plugins")?;
    ensure_sorted(&manifest.foreign, |a, b| a.key() < b.key(), "foreign")?;
    Ok(manifest)
}

fn encode_identity(identity: &PackageIdentity) -> Result<CborValue, ManifestError> {
    if !is_valid_logical_package(&identity.name) || !is_valid_version(&identity.version) {
        return Err(ManifestError::InvalidStructure(
            "a package identity needs a logical name and a version",
        ));
    }
    if Lineage::parse(identity.lineage.as_str()).as_ref() != Some(&identity.lineage) {
        return Err(ManifestError::InvalidStructure(
            "a lineage is `local` or a remote source key",
        ));
    }
    Ok(CborValue::Array(vec![
        CborValue::from(identity.name.as_str()),
        CborValue::from(identity.version.as_str()),
        CborValue::from(identity.lineage.as_str()),
    ]))
}

fn decode_identity(value: &CborValue) -> Result<PackageIdentity, ManifestError> {
    let invalid = ManifestError::InvalidStructure("expected [name, version, lineage]");
    let [name, version, lineage] = items(value, "expected [name, version, lineage]")? else {
        return Err(invalid);
    };
    let (Some(name), Some(version), Some(lineage)) = (
        name.as_str().filter(|name| is_valid_logical_package(name)),
        version.as_str().filter(|version| is_valid_version(version)),
        lineage.as_str().and_then(Lineage::parse),
    ) else {
        return Err(invalid);
    };
    Ok(PackageIdentity {
        name: name.to_owned(),
        version: version.to_owned(),
        lineage,
    })
}

fn is_valid_version(version: &str) -> bool {
    !version.is_empty() && !version.chars().any(|c| c.is_whitespace() || c.is_control())
}

pub(in crate::ir::identity) fn encode_semantics(semantics: &SemanticProfile) -> CborValue {
    CborValue::Array(vec![
        CborValue::Unsigned(SemanticProfile::VERSION),
        CborValue::from(semantics.ir.as_str()),
        CborValue::Unsigned(u64::from(semantics.interface)),
    ])
}

pub(in crate::ir::identity) fn decode_semantics(
    value: &CborValue,
) -> Result<SemanticProfile, ManifestError> {
    match items(value, "expected a semantic profile")? {
        [CborValue::Unsigned(SemanticProfile::VERSION), ir, interface] => {
            let (Some(ir), Some(interface)) = (
                ir.as_str(),
                interface.as_u64().and_then(|n| u32::try_from(n).ok()),
            ) else {
                return Err(ManifestError::InvalidStructure(
                    "expected [1, ir_version, interface_version]",
                ));
            };
            Ok(SemanticProfile {
                ir: ir.to_owned(),
                interface,
            })
        }
        _ => Err(ManifestError::InvalidStructure(
            "unknown semantic profile version or arity",
        )),
    }
}

pub(in crate::ir::identity) fn encode_map(entries: &BTreeMap<String, ManifestHash>) -> CborValue {
    CborValue::Array(
        entries
            .iter()
            .map(|(name, hash)| {
                CborValue::Array(vec![CborValue::from(name.as_str()), reference(*hash)])
            })
            .collect(),
    )
}

pub(in crate::ir::identity) fn decode_map(
    value: &CborValue,
    field: &'static str,
) -> Result<BTreeMap<String, ManifestHash>, ManifestError> {
    let entries = decode_list(value, |entry| {
        match items(entry, "expected [name, manifest]")? {
            [CborValue::Text(name), hash] if !name.is_empty() => Ok((name.clone(), typed(hash)?)),
            _ => Err(ManifestError::InvalidStructure("expected [name, manifest]")),
        }
    })?;
    ensure_sorted(&entries, |a, b| a.0 < b.0, field)?;
    Ok(entries.into_iter().collect())
}

fn encode_plugin(plugin: &PluginPin) -> CborValue {
    CborValue::Array(vec![
        CborValue::from(plugin.id.as_str()),
        CborValue::from(plugin.version.as_str()),
        CborValue::Bytes(plugin.sha256.to_vec()),
        CborValue::from(plugin.api.0.as_str()),
        CborValue::from(plugin.api.1.as_str()),
    ])
}

fn decode_plugin(value: &CborValue) -> Result<PluginPin, ManifestError> {
    let invalid = "expected [id, version, sha256, api_minimum, api_maximum_exclusive]";
    let [id, version, sha256, minimum, maximum] = items(value, invalid)? else {
        return Err(ManifestError::InvalidStructure(invalid));
    };
    let text = |value: &CborValue| {
        value
            .as_str()
            .map(str::to_owned)
            .ok_or(ManifestError::InvalidStructure(invalid))
    };
    Ok(PluginPin {
        id: text(id)?,
        version: text(version)?,
        sha256: sha256
            .as_bytes()
            .and_then(|bytes| bytes.try_into().ok())
            .ok_or(ManifestError::InvalidStructure(invalid))?,
        api: (text(minimum)?, text(maximum)?),
    })
}

fn encode_foreign(resource: &ForeignResource) -> CborValue {
    let text = |s: &str| CborValue::from(s);
    CborValue::Array(match resource {
        ForeignResource::Present {
            module,
            specifier,
            library,
        } => vec![
            CborValue::Unsigned(FOREIGN_PRESENT),
            text(module),
            text(specifier),
            reference(*library),
        ],
        ForeignResource::Absent { module, specifier } => vec![
            CborValue::Unsigned(FOREIGN_ABSENT),
            text(module),
            text(specifier),
        ],
        ForeignResource::System { name } => vec![CborValue::Unsigned(FOREIGN_SYSTEM), text(name)],
    })
}

fn decode_foreign(value: &CborValue) -> Result<ForeignResource, ManifestError> {
    match items(value, "expected a tagged foreign resource")? {
        [
            CborValue::Unsigned(FOREIGN_PRESENT),
            CborValue::Text(module),
            CborValue::Text(specifier),
            library,
        ] => Ok(ForeignResource::Present {
            module: module.clone(),
            specifier: specifier.clone(),
            library: typed(library)?,
        }),
        [
            CborValue::Unsigned(FOREIGN_ABSENT),
            CborValue::Text(module),
            CborValue::Text(specifier),
        ] => Ok(ForeignResource::Absent {
            module: module.clone(),
            specifier: specifier.clone(),
        }),
        [CborValue::Unsigned(FOREIGN_SYSTEM), CborValue::Text(name)] => {
            Ok(ForeignResource::System { name: name.clone() })
        }
        _ => Err(ManifestError::InvalidStructure(
            "unknown foreign resource tag or arity",
        )),
    }
}
