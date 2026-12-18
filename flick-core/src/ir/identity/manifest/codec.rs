//! Canonical D04 CBOR of module manifests and their signature projection.
//!
//! ```text
//! payload = [module_identity, interface, exports, declarations, instances,
//!            initialization, resources, metadata | null]
//! export = [namespace_tag(0..=2), name, def_id, interface]
//!        | [3, host_name, def_id] | [4, path, module_identity]
//! declaration = [def_id, interface, body | null]
//! instance = [instance_id, interface, implementation]
//! step = [0, def_id] | [1, instance_id] | [2, [binding, ...]]
//! resource = [0, artifact]
//! ```
//!
//! References are 36-byte typed addresses. Exports are sorted by tag then
//! name bytes, declarations by `DefId` and instances by `InstanceId`;
//! initialization and resources keep their order.

use super::{
    DeclarationEntry, EXPORT_HOST, EXPORT_MODULE, InitStep, InstanceEntry, MODULE_MANIFEST_DOMAIN,
    MODULE_MANIFEST_SCHEMA, MODULE_SIGNATURE_DOMAIN, ManifestError, ManifestExport, ModuleManifest,
    Resource,
};
use crate::iface::Namespace;
use crate::ir::identity::address::{
    AddressError, ArtifactHash, BodyHash, InstanceHash, SemanticRef,
};
use crate::ir::identity::cbor::{CborValue, DecodeLimits, decode_frame, encode_frame};
use crate::ir::identity::evidence::InstanceId;
use crate::ir::identity::logical::{DefId, ModuleIdentity, namespace_tag};

const STEP_VALUE: u64 = 0;
const STEP_INSTANCE: u64 = 1;
const STEP_SCOPE: u64 = 2;
const RESOURCE_PREAMBLE: u64 = 0;

pub(super) fn encode_manifest(
    manifest: &ModuleManifest,
    metadata: Option<ArtifactHash>,
) -> Result<Vec<u8>, ManifestError> {
    ensure_sorted(
        &manifest.declarations,
        |a, b| a.def_id < b.def_id,
        "declarations",
    )?;
    ensure_sorted(&manifest.instances, |a, b| a.id < b.id, "instances")?;
    let declarations = manifest.declarations.iter().map(|entry| {
        Ok(CborValue::Array(vec![
            entry.def_id.to_cbor(),
            reference(entry.interface),
            entry.body.map_or(CborValue::Null, reference),
        ]))
    });
    let instances = manifest.instances.iter().map(|entry| {
        Ok(CborValue::Array(vec![
            entry.id.to_cbor()?,
            reference(entry.interface),
            reference(entry.implementation),
        ]))
    });
    let payload = CborValue::Array(vec![
        manifest.module.to_cbor()?,
        reference(manifest.interface),
        encode_exports(&manifest.exports)?,
        array(declarations)?,
        array(instances)?,
        array(manifest.initialization.iter().map(encode_step))?,
        CborValue::Array(manifest.resources.iter().map(encode_resource).collect()),
        metadata.map_or(CborValue::Null, reference),
    ]);
    Ok(encode_frame(
        MODULE_MANIFEST_DOMAIN,
        MODULE_MANIFEST_SCHEMA,
        &payload,
    )?)
}

pub(super) fn encode_signature(manifest: &ModuleManifest) -> Result<Vec<u8>, ManifestError> {
    let payload = CborValue::Array(vec![
        manifest.module.to_cbor()?,
        reference(manifest.interface),
        encode_exports(&manifest.exports)?,
    ]);
    Ok(encode_frame(
        MODULE_SIGNATURE_DOMAIN,
        MODULE_MANIFEST_SCHEMA,
        &payload,
    )?)
}

pub(super) fn decode_manifest(
    bytes: &[u8],
    limits: DecodeLimits,
) -> Result<ModuleManifest, ManifestError> {
    let frame = decode_frame(
        bytes,
        MODULE_MANIFEST_DOMAIN,
        MODULE_MANIFEST_SCHEMA,
        limits,
    )?;
    let [
        module,
        interface,
        exports,
        declarations,
        instances,
        initialization,
        resources,
        metadata,
    ] = items(&frame.payload, "expected an eight-element manifest")?
    else {
        return Err(ManifestError::InvalidStructure(
            "expected an eight-element manifest",
        ));
    };
    let manifest = ModuleManifest {
        module: ModuleIdentity::from_cbor(module)?,
        interface: typed(interface)?,
        exports: decode_list(exports, decode_export)?,
        declarations: decode_list(declarations, decode_declaration)?,
        instances: decode_list(instances, decode_instance)?,
        initialization: decode_list(initialization, decode_step)?,
        resources: decode_list(resources, decode_resource)?,
        metadata: match metadata {
            CborValue::Null => None,
            value => Some(typed(value)?),
        },
    };
    ensure_sorted(&manifest.exports, |a, b| a.key() < b.key(), "exports")?;
    ensure_sorted(
        &manifest.declarations,
        |a, b| a.def_id < b.def_id,
        "declarations",
    )?;
    ensure_sorted(&manifest.instances, |a, b| a.id < b.id, "instances")?;
    Ok(manifest)
}

fn encode_exports(exports: &[ManifestExport]) -> Result<CborValue, ManifestError> {
    ensure_sorted(exports, |a, b| a.key() < b.key(), "exports")?;
    array(exports.iter().map(|export| {
        Ok(CborValue::Array(match export {
            ManifestExport::Entity {
                namespace,
                name,
                def_id,
                interface,
            } => vec![
                CborValue::Unsigned(namespace_tag(*namespace)),
                CborValue::from(name.as_str()),
                def_id.to_cbor(),
                reference(*interface),
            ],
            ManifestExport::Host { name, def_id } => vec![
                CborValue::Unsigned(EXPORT_HOST),
                CborValue::from(name.as_str()),
                def_id.to_cbor(),
            ],
            ManifestExport::Module { path, module } => vec![
                CborValue::Unsigned(EXPORT_MODULE),
                CborValue::from(path.as_str()),
                module.to_cbor()?,
            ],
        }))
    }))
}

fn decode_export(value: &CborValue) -> Result<ManifestExport, ManifestError> {
    let entry = items(value, "expected a tagged export")?;
    let (Some(tag), Some(name)) = (
        entry.first().and_then(CborValue::as_u64),
        entry.get(1).and_then(CborValue::as_str),
    ) else {
        return Err(ManifestError::InvalidStructure("expected a tagged export"));
    };
    let name = name.to_owned();
    match (tag, &entry[2..]) {
        (EXPORT_HOST, [def_id]) => Ok(ManifestExport::Host {
            name,
            def_id: DefId::from_cbor(def_id)?,
        }),
        (EXPORT_MODULE, [module]) => Ok(ManifestExport::Module {
            path: name,
            module: ModuleIdentity::from_cbor(module)?,
        }),
        (0..=2, [def_id, interface]) => Ok(ManifestExport::Entity {
            namespace: match tag {
                0 => Namespace::Value,
                1 => Namespace::Type,
                _ => Namespace::Constructor,
            },
            name,
            def_id: DefId::from_cbor(def_id)?,
            interface: typed(interface)?,
        }),
        _ => Err(ManifestError::InvalidStructure(
            "unknown export tag or arity",
        )),
    }
}

fn decode_declaration(value: &CborValue) -> Result<DeclarationEntry, ManifestError> {
    let [def_id, interface, body] = items(value, "expected [def_id, interface, body]")? else {
        return Err(ManifestError::InvalidStructure(
            "expected [def_id, interface, body]",
        ));
    };
    Ok(DeclarationEntry {
        def_id: DefId::from_cbor(def_id)?,
        interface: typed(interface)?,
        body: match body {
            CborValue::Null => None,
            value => Some(typed::<BodyHash>(value)?),
        },
    })
}

fn decode_instance(value: &CborValue) -> Result<InstanceEntry, ManifestError> {
    let [id, interface, implementation] = items(value, "expected [id, interface, implementation]")?
    else {
        return Err(ManifestError::InvalidStructure(
            "expected [id, interface, implementation]",
        ));
    };
    Ok(InstanceEntry {
        id: InstanceId::from_cbor(id)?,
        interface: typed(interface)?,
        implementation: typed::<InstanceHash>(implementation)?,
    })
}

fn encode_step(step: &InitStep) -> Result<CborValue, ManifestError> {
    Ok(CborValue::Array(match step {
        InitStep::Value(def_id) => vec![CborValue::Unsigned(STEP_VALUE), def_id.to_cbor()],
        InitStep::Instance(id) => vec![CborValue::Unsigned(STEP_INSTANCE), id.to_cbor()?],
        InitStep::Scope(bindings) => vec![
            CborValue::Unsigned(STEP_SCOPE),
            CborValue::Array(
                bindings
                    .iter()
                    .map(|b| CborValue::from(b.as_str()))
                    .collect(),
            ),
        ],
    }))
}

fn decode_step(value: &CborValue) -> Result<InitStep, ManifestError> {
    match items(value, "expected a tagged step")? {
        [CborValue::Unsigned(STEP_VALUE), def_id] => Ok(InitStep::Value(DefId::from_cbor(def_id)?)),
        [CborValue::Unsigned(STEP_INSTANCE), id] => {
            Ok(InitStep::Instance(InstanceId::from_cbor(id)?))
        }
        [CborValue::Unsigned(STEP_SCOPE), bindings] => {
            Ok(InitStep::Scope(decode_list(bindings, |binding| {
                binding
                    .as_str()
                    .map(str::to_owned)
                    .ok_or(ManifestError::InvalidStructure("expected a binding name"))
            })?))
        }
        _ => Err(ManifestError::InvalidStructure("unknown step tag or arity")),
    }
}

fn encode_resource(resource: &Resource) -> CborValue {
    match resource {
        Resource::Preamble(code) => CborValue::Array(vec![
            CborValue::Unsigned(RESOURCE_PREAMBLE),
            reference(*code),
        ]),
    }
}

fn decode_resource(value: &CborValue) -> Result<Resource, ManifestError> {
    match items(value, "expected a tagged resource")? {
        [CborValue::Unsigned(RESOURCE_PREAMBLE), code] => Ok(Resource::Preamble(typed(code)?)),
        _ => Err(ManifestError::InvalidStructure(
            "unknown resource tag or arity",
        )),
    }
}

pub(in crate::ir::identity) fn reference(id: impl Into<SemanticRef>) -> CborValue {
    CborValue::semantic_ref(id)
}

pub(in crate::ir::identity) fn typed<T: TryFrom<SemanticRef, Error = AddressError>>(
    value: &CborValue,
) -> Result<T, ManifestError> {
    Ok(T::try_from(value.decode_semantic_ref()?)?)
}

pub(in crate::ir::identity) fn items<'a>(
    value: &'a CborValue,
    message: &'static str,
) -> Result<&'a [CborValue], ManifestError> {
    value
        .as_array()
        .ok_or(ManifestError::InvalidStructure(message))
}

pub(in crate::ir::identity) fn array(
    values: impl Iterator<Item = Result<CborValue, ManifestError>>,
) -> Result<CborValue, ManifestError> {
    Ok(CborValue::Array(values.collect::<Result<_, _>>()?))
}

pub(in crate::ir::identity) fn decode_list<T>(
    value: &CborValue,
    decode: impl Fn(&CborValue) -> Result<T, ManifestError>,
) -> Result<Vec<T>, ManifestError> {
    items(value, "expected an array")?
        .iter()
        .map(decode)
        .collect()
}

pub(in crate::ir::identity) fn ensure_sorted<T>(
    entries: &[T],
    less: impl Fn(&T, &T) -> bool,
    field: &'static str,
) -> Result<(), ManifestError> {
    if entries.windows(2).all(|pair| less(&pair[0], &pair[1])) {
        Ok(())
    } else {
        Err(ManifestError::NonCanonicalOrder(field))
    }
}
