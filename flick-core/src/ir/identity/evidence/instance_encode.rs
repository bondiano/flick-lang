//! Canonical D04 CBOR encoding for Level 3 concrete instance implementation fingerprints
//! (`flick:instance:v1`).

use std::collections::BTreeMap;

use flick_ir::{Dict, ExprKind};

use crate::iface::{Decl, Namespace};

use super::EvidenceScope;
use super::body_dict::{
    def_id_from_provenance, origins_from_provenance, sort_unique_utf16, tagged,
};
use super::encode::canonical_dict_evidence;
use super::instance_model::{
    CanonicalInstance, DefaultMethodEvidence, EvidenceRef, ExplicitDictionaryInput,
    InstanceFingerprintInput, InstanceIdentity, InstanceIdentityInput, InstanceItemInput,
};
use super::model::{DynamicDictRef, InstanceId};
use crate::ir::identity::address::{InstanceHash, SemanticRef};
use crate::ir::identity::body::canonical_scoped_body;
use crate::ir::identity::cbor::{CborValue, encode_frame};
use crate::ir::identity::logical::{DefId, ModuleIdentity};
use crate::ir::identity::types::{NonCanonical, encode_type_in_scope};

pub(super) const DYNAMIC_TAG_GIVEN: u64 = 0;
pub(super) const DYNAMIC_TAG_FIELD: u64 = 1;
pub(super) const DYNAMIC_TAG_OPENED: u64 = 2;

pub(super) const REF_TAG_DYNAMIC: u64 = 0;
pub(super) const REF_TAG_DECLARATION: u64 = 1;
pub(super) const REF_TAG_IMPLEMENTATION: u64 = 2;
pub(super) const REF_TAG_BODY: u64 = 3;

pub(super) const IDENTITY_TAG_DECLARED: u64 = 0;
pub(super) const IDENTITY_TAG_EXPLICIT_DICT: u64 = 1;

fn dynamic_ref_to_cbor(reference: &DynamicDictRef) -> Result<CborValue, NonCanonical> {
    Ok(match reference {
        DynamicDictRef::Given(idx) => tagged(DYNAMIC_TAG_GIVEN, [CborValue::Unsigned(*idx)]),
        DynamicDictRef::Field(idx) => tagged(DYNAMIC_TAG_FIELD, [CborValue::Unsigned(*idx)]),
        DynamicDictRef::Opened { binder, field } => {
            if field.is_empty() {
                return Err(NonCanonical::InvalidIdentity(
                    "empty opened dictionary field name".into(),
                ));
            }
            tagged(
                DYNAMIC_TAG_OPENED,
                [CborValue::Unsigned(*binder), field.as_str().into()],
            )
        }
    })
}

fn evidence_ref_to_cbor(reference: &EvidenceRef) -> Result<CborValue, NonCanonical> {
    Ok(match reference {
        EvidenceRef::Dynamic(dyn_ref) => tagged(REF_TAG_DYNAMIC, [dynamic_ref_to_cbor(dyn_ref)?]),
        EvidenceRef::Declaration(hash) => tagged(
            REF_TAG_DECLARATION,
            [CborValue::semantic_ref(SemanticRef::from(*hash))],
        ),
        EvidenceRef::Implementation(hash) => tagged(
            REF_TAG_IMPLEMENTATION,
            [CborValue::semantic_ref(SemanticRef::from(*hash))],
        ),
        EvidenceRef::Body(hash) => tagged(
            REF_TAG_BODY,
            [CborValue::semantic_ref(SemanticRef::from(*hash))],
        ),
    })
}

fn identity_to_cbor(identity: &InstanceIdentity) -> CborValue {
    match identity {
        InstanceIdentity::Declared {
            instance,
            class,
            type_args,
        } => tagged(
            IDENTITY_TAG_DECLARED,
            [
                instance
                    .to_cbor()
                    .expect("InstanceIdentity::Declared holds a validated InstanceId"),
                class.to_cbor(),
                CborValue::Array(type_args.clone()),
            ],
        ),
        InstanceIdentity::ExplicitDictionary {
            def_id,
            class,
            type_args,
        } => tagged(
            IDENTITY_TAG_EXPLICIT_DICT,
            [
                def_id.as_ref().map_or(CborValue::Null, DefId::to_cbor),
                class.as_ref().map_or(CborValue::Null, DefId::to_cbor),
                CborValue::Array(type_args.clone()),
            ],
        ),
    }
}

fn canonicalize_identity(
    identity: &InstanceIdentityInput,
    type_vars: &[String],
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<InstanceIdentity, NonCanonical> {
    match identity {
        InstanceIdentityInput::Declared {
            module,
            name,
            class,
            type_args,
        } => {
            let instance = InstanceId::from_provenance(module, name, provenance)?;
            let encoded_args = type_args
                .iter()
                .map(|ty| encode_type_in_scope(ty, type_vars, Some(provenance)))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(InstanceIdentity::Declared {
                instance,
                class: class.clone(),
                type_args: encoded_args,
            })
        }
        InstanceIdentityInput::ExplicitDictionary {
            def_id,
            class,
            type_args,
        } => {
            let encoded_args = type_args
                .iter()
                .map(|ty| encode_type_in_scope(ty, type_vars, Some(provenance)))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(InstanceIdentity::ExplicitDictionary {
                def_id: def_id.clone(),
                class: class.clone(),
                type_args: encoded_args,
            })
        }
    }
}

fn encode_evidence_refs(refs: &[EvidenceRef]) -> Result<Vec<CborValue>, NonCanonical> {
    refs.iter().map(evidence_ref_to_cbor).collect()
}

/// Canonicalizes a Level 3 concrete implementation fingerprint (`"flick:instance:v1"` -> [`InstanceHash`]).
///
/// Normalizes `supers`, `methods`, and `defaults` to strict ECMAScript UTF-16 key order (`cmp_utf16`)
/// and embeds typed 36-byte [`SemanticRef`] envelopes for all [`BodyHash`](super::super::BodyHash),
/// [`EvidenceHash`](super::super::EvidenceHash), and [`InstanceHash`] dependencies.
///
/// # Errors
///
/// Returns [`NonCanonical`] if any provenance entry is missing, any type argument is non-canonical,
/// or any superclass/method/default name is empty or duplicated.
pub fn canonical_instance_fingerprint(
    input: &InstanceFingerprintInput,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalInstance, NonCanonical> {
    let identity = canonicalize_identity(&input.identity, &input.type_vars, provenance)?;
    let supers = sort_unique_utf16(input.supers.clone(), "superclass slot")?;
    let methods = sort_unique_utf16(input.methods.clone(), "instance method")?;
    let defaults_pairs: Vec<(String, DefaultMethodEvidence)> = input
        .defaults
        .iter()
        .cloned()
        .map(|entry| (entry.method.clone(), entry))
        .collect();
    let defaults: Vec<DefaultMethodEvidence> = sort_unique_utf16(defaults_pairs, "default method")?
        .into_iter()
        .map(|(_, entry)| entry)
        .collect();

    let encoded_applied = encode_evidence_refs(&input.applied_args)?;
    let encoded_supers = supers
        .iter()
        .map(|(slot, ev)| {
            Ok(CborValue::Array(vec![
                slot.as_str().into(),
                evidence_ref_to_cbor(ev)?,
            ]))
        })
        .collect::<Result<Vec<_>, NonCanonical>>()?;
    let encoded_methods: Vec<CborValue> = methods
        .iter()
        .map(|(name, body_hash)| {
            CborValue::Array(vec![
                name.as_str().into(),
                CborValue::semantic_ref(SemanticRef::from(*body_hash)),
            ])
        })
        .collect();
    let encoded_defaults = defaults
        .iter()
        .map(|entry| {
            Ok(CborValue::Array(vec![
                entry.method.as_str().into(),
                CborValue::Unsigned(entry.own_dicts),
                CborValue::Array(encode_evidence_refs(&entry.evidence)?),
            ]))
        })
        .collect::<Result<Vec<_>, NonCanonical>>()?;
    let encoded_derived = encode_evidence_refs(&input.derived_fields)?;
    let encoded_enumerates = input
        .enumerates
        .as_ref()
        .map_or(CborValue::Null, DefId::to_cbor);

    let payload = CborValue::Array(vec![
        identity_to_cbor(&identity),
        CborValue::Unsigned(input.context_arity),
        CborValue::Array(encoded_applied),
        CborValue::Array(encoded_supers),
        CborValue::Array(encoded_methods),
        CborValue::Array(encoded_defaults),
        CborValue::Array(encoded_derived),
        encoded_enumerates,
    ]);
    let bytes = encode_frame(InstanceHash::DOMAIN, InstanceHash::SCHEMA, &payload)
        .expect("InstanceHash uses a valid non-empty domain and schema >= 1");
    let hash = InstanceHash::from_payload(&bytes);
    Ok(CanonicalInstance {
        bytes,
        hash,
        identity,
        context_arity: input.context_arity,
        applied_args: input.applied_args.clone(),
        supers,
        methods,
        defaults,
        derived_fields: input.derived_fields.clone(),
        enumerates: input.enumerates.clone(),
    })
}

fn dict_to_evidence_ref(
    dict: &Dict,
    scope: &EvidenceScope,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<EvidenceRef, NonCanonical> {
    let canonical = canonical_dict_evidence(dict, scope, provenance)?;
    if let Some(dyn_ref) = canonical.dynamic_ref() {
        Ok(EvidenceRef::Dynamic(dyn_ref))
    } else {
        Ok(EvidenceRef::Declaration(canonical.hash()))
    }
}

/// Fingerprints a lowered [`ItemKind::Instance`](flick_ir::ItemKind::Instance) into a Level 3
/// [`CanonicalInstance`] (`InstanceHash`), excluding source spans and context binder spellings.
///
/// # Errors
///
/// Returns [`NonCanonical`] if provenance is incomplete, any superclass/default/derived dictionary
/// contains `Dict::Error` or an unbound binder, or any method body cannot be canonicalized.
pub fn canonical_instance_item(
    input: &InstanceItemInput<'_>,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalInstance, NonCanonical> {
    let info = input.info;
    let origins = origins_from_provenance(provenance)?;
    let class = def_id_from_provenance(
        &info.class.0,
        &info.class.1,
        Namespace::Type,
        Decl::Class,
        provenance,
    )?;
    let ctx_scope = EvidenceScope::new()
        .with_givens(info.context.iter().cloned())
        .with_type_vars(input.type_params.iter().cloned());

    let mut supers = Vec::with_capacity(info.supers.len());
    for (slot, dict) in &info.supers {
        let ev = if let Some(override_ref) = input.resolved_supers.get(slot) {
            override_ref.clone()
        } else {
            dict_to_evidence_ref(dict, &ctx_scope, provenance)?
        };
        supers.push((slot.clone(), ev));
    }

    let mut methods = Vec::with_capacity(input.methods.len());
    for (name, body) in input.methods {
        let hashed = canonical_scoped_body(
            input.type_params,
            &info.context,
            body.ty.as_ref(),
            body,
            &origins,
        )
        .ok_or_else(|| NonCanonical::NonCanonicalBody(format!("{}.{name}", info.name)))?;
        methods.push((name.clone(), hashed.hash()));
    }

    let mut defaults = Vec::with_capacity(info.defaults.len());
    for (method, own_dicts, extra_dicts) in &info.defaults {
        let own_dicts = u64::try_from(*own_dicts)
            .map_err(|_| NonCanonical::InvalidIdentity("default dict count overflow".into()))?;
        let evidence = extra_dicts
            .iter()
            .map(|d| dict_to_evidence_ref(d, &ctx_scope, provenance))
            .collect::<Result<Vec<_>, _>>()?;
        defaults.push(DefaultMethodEvidence {
            method: method.clone(),
            own_dicts,
            evidence,
        });
    }

    let derived_fields = match &info.derived {
        Some((dicts, _)) => dicts
            .iter()
            .map(|d| dict_to_evidence_ref(d, &ctx_scope, provenance))
            .collect::<Result<Vec<_>, _>>()?,
        None => Vec::new(),
    };

    let enumerates = match &info.enumerates {
        Some(enum_name) => Some(def_id_from_provenance(
            &info.module,
            enum_name,
            Namespace::Type,
            Decl::Adt,
            provenance,
        )?),
        None => None,
    };

    let context_arity = u64::try_from(info.context.len())
        .map_err(|_| NonCanonical::InvalidIdentity("context arity overflow".into()))?;

    let fp_input = InstanceFingerprintInput {
        identity: InstanceIdentityInput::Declared {
            module: info.module.clone(),
            name: info.name.clone(),
            class,
            type_args: input.head_type_args.to_vec(),
        },
        type_vars: input.type_params.to_vec(),
        context_arity,
        applied_args: input.applied_args.clone(),
        supers,
        methods,
        defaults,
        derived_fields,
        enumerates,
    };
    canonical_instance_fingerprint(&fp_input, provenance)
}

/// Fingerprints an explicit dictionary value (`ExprKind::Dictionary`, optionally wrapped in
/// `ExprKind::Abstract`) into a Level 3 [`CanonicalInstance`] (`InstanceHash`).
///
/// Superclass slots (prefixed with `$` in lowered IR) use `input.resolved_supers` when supplied
/// (preserving nested concrete [`InstanceHash`] dependencies) and fall back to their canonical
/// slot expression [`BodyHash`](super::super::BodyHash). Method slots hash each method body into
/// its canonical [`BodyHash`](super::super::BodyHash).
///
/// # Errors
///
/// Returns [`NonCanonical`] if `body` is not a dictionary expression, provenance is incomplete,
/// or any method or superclass slot body cannot be canonicalized.
pub fn canonical_explicit_dictionary(
    input: &ExplicitDictionaryInput<'_>,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalInstance, NonCanonical> {
    let origins = origins_from_provenance(provenance)?;
    let mut givens: Vec<String> = input.dicts.to_vec();
    let mut current = input.body;
    while let ExprKind::Abstract(extra, inner) = &current.kind {
        givens.extend(extra.iter().cloned());
        current = inner;
    }
    let ExprKind::Dictionary(fields) = &current.kind else {
        return Err(NonCanonical::NonCanonicalBody(
            "explicit dictionary body must be ExprKind::Dictionary".into(),
        ));
    };

    let mut supers = Vec::new();
    let mut methods = Vec::new();
    for (label, expr) in fields {
        if let Some(slot) = label.strip_prefix('$') {
            let evidence = if let Some(override_ref) = input.resolved_supers.get(slot) {
                override_ref.clone()
            } else {
                let body = canonical_scoped_body(
                    input.type_params,
                    &givens,
                    expr.ty.as_ref(),
                    expr,
                    &origins,
                )
                .ok_or_else(|| NonCanonical::NonCanonicalBody(format!("superclass `{slot}`")))?;
                EvidenceRef::Body(body.hash())
            };
            supers.push((slot.to_owned(), evidence));
        } else {
            let body =
                canonical_scoped_body(input.type_params, &givens, expr.ty.as_ref(), expr, &origins)
                    .ok_or_else(|| NonCanonical::NonCanonicalBody(format!("method `{label}`")))?;
            methods.push((label.clone(), body.hash()));
        }
    }

    let context_arity = u64::try_from(givens.len())
        .map_err(|_| NonCanonical::InvalidIdentity("dictionary context arity overflow".into()))?;
    let fp_input = InstanceFingerprintInput {
        identity: InstanceIdentityInput::ExplicitDictionary {
            def_id: input.def_id.clone(),
            class: input.class.clone(),
            type_args: input.type_args.to_vec(),
        },
        type_vars: input.type_params.to_vec(),
        context_arity,
        applied_args: Vec::new(),
        supers,
        methods,
        defaults: Vec::new(),
        derived_fields: Vec::new(),
        enumerates: None,
    };
    canonical_instance_fingerprint(&fp_input, provenance)
}
