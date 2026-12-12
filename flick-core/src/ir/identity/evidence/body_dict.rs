//! Shared canonicalization utilities and executable-body `Dict` encoder (`body.rs`).

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::iter;

use flick_ir::{Dict, cmp_utf16, sort_by_utf16};

use crate::iface::{Decl, Entity, Namespace};
use crate::types::{Binder, Type};

use super::encode::{
    NODE_TAG_FIELD, NODE_TAG_GIVEN, NODE_TAG_INSTANCE, NODE_TAG_OPENED, NODE_TAG_PRIMITIVE,
    NODE_TAG_SITE, NODE_TAG_STRUCTURAL, NODE_TAG_SUPER, NODE_TAG_VALUE,
};
use super::validate_module_id_from_provenance;
use crate::ir::identity::cbor::CborValue;
use crate::ir::identity::closed::ValueId;
use crate::ir::identity::logical::{DefId, ModuleId, ModuleIdentity};
use crate::ir::identity::types::NonCanonical;

pub(super) fn tagged<const N: usize>(tag: u64, fields: [CborValue; N]) -> CborValue {
    CborValue::Array(iter::once(CborValue::Unsigned(tag)).chain(fields).collect())
}

pub(super) fn de_bruijn_pos(stack: &[String], name: &str) -> Result<u64, NonCanonical> {
    let idx = stack
        .iter()
        .rev()
        .position(|bound| bound == name)
        .ok_or_else(|| NonCanonical::UnboundBinder(name.to_owned()))?;
    u64::try_from(idx).map_err(|_| NonCanonical::InvalidIdentity("binder depth overflow".into()))
}

pub(super) fn normalize_labels(labels: &[String]) -> Vec<String> {
    let mut sorted: Vec<String> = labels.to_vec();
    sort_by_utf16(&mut sorted, String::as_str);
    sorted.dedup();
    sorted
}

pub(super) fn sort_unique_utf16<T>(
    mut items: Vec<(String, T)>,
    kind: &str,
) -> Result<Vec<(String, T)>, NonCanonical> {
    sort_by_utf16(&mut items, |(k, _)| k.as_str());
    for pair in items.windows(2) {
        if pair[0].0.is_empty() {
            return Err(NonCanonical::InvalidIdentity(format!("empty {kind} name")));
        }
        if cmp_utf16(&pair[0].0, &pair[1].0) == Ordering::Equal {
            return Err(NonCanonical::InvalidIdentity(format!(
                "duplicate {kind} `{}`",
                pair[0].0
            )));
        }
    }
    if let Some((last, _)) = items.last()
        && last.is_empty()
    {
        return Err(NonCanonical::InvalidIdentity(format!("empty {kind} name")));
    }
    Ok(items)
}

pub(in crate::ir::identity) fn def_id_from_provenance(
    module: &str,
    name: &str,
    namespace: Namespace,
    decl: Decl,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<DefId, NonCanonical> {
    let (origin, canonical_module, application) =
        validate_module_id_from_provenance(module, provenance)?;
    DefId::try_new(
        origin,
        Entity {
            module: canonical_module,
            namespace,
            name: name.to_owned(),
        },
        decl,
        application,
    )
    .ok_or_else(|| NonCanonical::InvalidIdentity(format!("invalid definition `{module}.{name}`")))
}

pub(in crate::ir::identity) fn origins_from_provenance(
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<BTreeMap<String, String>, NonCanonical> {
    let mut origins = BTreeMap::new();
    for (module, identity) in provenance {
        if !identity.is_resolved() {
            return Err(NonCanonical::InvalidIdentity(format!(
                "unresolved provenance entry for module `{module}`"
            )));
        }
        let package = match identity {
            ModuleIdentity::Source(id) => id.package.clone(),
            ModuleIdentity::Application { site, .. } => site.package.clone(),
        };
        origins.insert(module.clone(), package);
    }
    Ok(origins)
}

/// Converts a module-to-package-origin map into validated [`ModuleIdentity::Source`] provenance.
///
/// # Errors
///
/// Returns [`NonCanonical::InvalidIdentity`] if any origin looks like a filesystem path or any
/// module name is not a valid qualified module path.
pub fn provenance_from_origins(
    origins: &BTreeMap<String, String>,
) -> Result<BTreeMap<String, ModuleIdentity>, NonCanonical> {
    let mut provenance = BTreeMap::new();
    for (module, package) in origins {
        let id = ModuleId::try_new(package.clone(), module.clone()).ok_or_else(|| {
            NonCanonical::InvalidIdentity(format!(
                "invalid logical module identity `({package}, {module})`"
            ))
        })?;
        provenance.insert(module.clone(), ModuleIdentity::Source(id));
    }
    Ok(provenance)
}

/// Orders instance type substitutions by the instance's declared `vars` binder positions,
/// discarding binder names so alpha-renaming an instance header preserves identical bytes.
///
/// # Errors
///
/// Returns [`NonCanonical::UnboundBinder`] if any declared binder is absent from `subst`.
pub fn substitutions_for_binders(
    vars: &[Binder],
    subst: &[(String, Type)],
) -> Result<Vec<Type>, NonCanonical> {
    vars.iter()
        .map(|binder| {
            subst
                .iter()
                .rev()
                .find(|(name, _)| name == &binder.name)
                .map(|(_, ty)| ty.clone())
                .ok_or_else(|| NonCanonical::UnboundBinder(binder.name.clone()))
        })
        .collect()
}

/// Encodes a [`Dict`] inside an executable body (`body.rs`), canonicalizing De Bruijn binders,
/// normalizing `Primitive.labels` in UTF-16 order, rejecting `Dict::Error`, and recording
/// `Dict::Value` and `Dict::Instance` runtime references.
pub(in crate::ir::identity) fn encode_dict_for_body(
    dict: &Dict,
    origins: &BTreeMap<String, String>,
    givens: &[String],
    locals: &[String],
    references: &mut BTreeSet<ValueId>,
    instance_references: &mut BTreeSet<ValueId>,
) -> Result<CborValue, NonCanonical> {
    Ok(match dict {
        Dict::Instance { module, name, args } => {
            let id = ValueId::new(origins, module, name)
                .ok_or_else(|| NonCanonical::MissingProvenance(module.to_owned()))?;
            let wire = id.wire();
            instance_references.insert(id);
            let encoded_args = args
                .iter()
                .map(|arg| {
                    encode_dict_for_body(
                        arg,
                        origins,
                        givens,
                        locals,
                        references,
                        instance_references,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            tagged(NODE_TAG_INSTANCE, [wire, CborValue::Array(encoded_args)])
        }
        Dict::Given(name) => tagged(
            NODE_TAG_GIVEN,
            [CborValue::Unsigned(de_bruijn_pos(givens, name)?)],
        ),
        Dict::Value { module, name } => {
            let id = ValueId::new(origins, module, name)
                .ok_or_else(|| NonCanonical::MissingProvenance(module.to_owned()))?;
            let wire = id.wire();
            references.insert(id);
            tagged(NODE_TAG_VALUE, [wire])
        }
        Dict::Opened { binder, field } => tagged(
            NODE_TAG_OPENED,
            [
                CborValue::Unsigned(de_bruijn_pos(locals, binder)?),
                field.as_str().into(),
            ],
        ),
        Dict::Field(local) => tagged(
            NODE_TAG_FIELD,
            [CborValue::Unsigned(de_bruijn_pos(locals, local)?)],
        ),
        Dict::Super { dict, class } => tagged(
            NODE_TAG_SUPER,
            [
                encode_dict_for_body(
                    dict,
                    origins,
                    givens,
                    locals,
                    references,
                    instance_references,
                )?,
                class.as_str().into(),
            ],
        ),
        Dict::Structural { class, fields } => {
            let encoded_fields = fields
                .iter()
                .map(|field| {
                    encode_dict_for_body(
                        field,
                        origins,
                        givens,
                        locals,
                        references,
                        instance_references,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            tagged(
                NODE_TAG_STRUCTURAL,
                [class.as_str().into(), CborValue::Array(encoded_fields)],
            )
        }
        Dict::Primitive { constraint, labels } => {
            let labels = normalize_labels(labels)
                .into_iter()
                .map(CborValue::Text)
                .collect();
            tagged(
                NODE_TAG_PRIMITIVE,
                [constraint.as_str().into(), CborValue::Array(labels)],
            )
        }
        Dict::Site { place, definition } => tagged(
            NODE_TAG_SITE,
            [place.as_str().into(), definition.as_str().into()],
        ),
        Dict::Error => return Err(NonCanonical::ErrorDict),
    })
}
