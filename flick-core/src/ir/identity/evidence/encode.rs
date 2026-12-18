//! Canonical D04 CBOR encoding for Level 1 & Level 2 dictionary evidence (`flick:evidence:v1`).

use std::collections::BTreeMap;

use flick_ir::Dict;

use crate::iface::{Decl, Namespace};
use crate::types::Type;

use super::EvidenceScope;
use super::body_dict::{
    de_bruijn_pos, def_id_from_provenance, normalize_labels, sort_unique_utf16, tagged,
};
use super::model::{
    CanonicalEvidence, CanonicalEvidenceNode, CanonicalWitness, EvidenceInput, InstanceId,
    TypeRelationWitness,
};
use crate::ir::identity::address::EvidenceHash;
use crate::ir::identity::cbor::{CborValue, encode_frame};
use crate::ir::identity::logical::{DefId, ModuleIdentity};
use crate::ir::identity::types::{NonCanonical, encode_type_in_scope};

pub(super) const NODE_TAG_INSTANCE: u64 = 0;
pub(super) const NODE_TAG_GIVEN: u64 = 1;
pub(super) const NODE_TAG_VALUE: u64 = 2;
pub(super) const NODE_TAG_OPENED: u64 = 3;
pub(super) const NODE_TAG_FIELD: u64 = 4;
pub(super) const NODE_TAG_SUPER: u64 = 5;
pub(super) const NODE_TAG_STRUCTURAL: u64 = 6;
pub(super) const NODE_TAG_PRIMITIVE: u64 = 7;
pub(super) const NODE_TAG_SITE: u64 = 8;
pub(super) const NODE_TAG_STRUCTURAL_RECORD: u64 = 9;
pub(super) const NODE_TAG_LAMBDA: u64 = 10;
pub(super) const NODE_TAG_APPLY: u64 = 11;

pub(super) const WITNESS_TAG_TYPE_EQ: u64 = 0;
pub(super) const WITNESS_TAG_FUNDEP: u64 = 1;
pub(super) const WITNESS_TAG_RELATION: u64 = 2;

fn encode_witness(
    witness: &TypeRelationWitness,
    scope: &EvidenceScope,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalWitness, NonCanonical> {
    match witness {
        TypeRelationWitness::TypeEq { lhs, rhs } => Ok(CanonicalWitness::TypeEq {
            lhs: encode_type_in_scope(lhs, &scope.type_vars, Some(provenance))?,
            rhs: encode_type_in_scope(rhs, &scope.type_vars, Some(provenance))?,
        }),
        TypeRelationWitness::Fundep {
            class,
            determining,
            determined,
        } => {
            let det = determining
                .iter()
                .map(|ty| encode_type_in_scope(ty, &scope.type_vars, Some(provenance)))
                .collect::<Result<Vec<_>, _>>()?;
            let res = determined
                .iter()
                .map(|ty| encode_type_in_scope(ty, &scope.type_vars, Some(provenance)))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(CanonicalWitness::Fundep {
                class: class.clone(),
                determining: det,
                determined: res,
            })
        }
        TypeRelationWitness::Relation { constraint, labels } => Ok(CanonicalWitness::Relation {
            constraint: encode_type_in_scope(constraint, &scope.type_vars, Some(provenance))?,
            labels: normalize_labels(labels),
        }),
    }
}

fn witness_to_cbor(witness: &CanonicalWitness) -> CborValue {
    match witness {
        CanonicalWitness::TypeEq { lhs, rhs } => {
            tagged(WITNESS_TAG_TYPE_EQ, [lhs.clone(), rhs.clone()])
        }
        CanonicalWitness::Fundep {
            class,
            determining,
            determined,
        } => tagged(
            WITNESS_TAG_FUNDEP,
            [
                class.to_cbor(),
                CborValue::Array(determining.clone()),
                CborValue::Array(determined.clone()),
            ],
        ),
        CanonicalWitness::Relation { constraint, labels } => tagged(
            WITNESS_TAG_RELATION,
            [
                constraint.clone(),
                CborValue::Array(labels.iter().cloned().map(CborValue::Text).collect()),
            ],
        ),
    }
}

fn encode_types_in_scope(
    types: &[Type],
    scope: &EvidenceScope,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<Vec<CborValue>, NonCanonical> {
    types
        .iter()
        .map(|ty| encode_type_in_scope(ty, &scope.type_vars, Some(provenance)))
        .collect()
}

fn encode_witnesses(
    witnesses: &[TypeRelationWitness],
    scope: &EvidenceScope,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<Vec<CanonicalWitness>, NonCanonical> {
    witnesses
        .iter()
        .map(|w| encode_witness(w, scope, provenance))
        .collect()
}

fn canonicalize_structural_record(
    class: &str,
    fields: &[(String, EvidenceInput)],
    scope: &EvidenceScope,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalEvidenceNode, NonCanonical> {
    if class.is_empty() {
        return Err(NonCanonical::InvalidIdentity(
            "empty structural record class name".into(),
        ));
    }
    let mut pairs = Vec::with_capacity(fields.len());
    for (label, field) in fields {
        pairs.push((label.clone(), canonicalize_node(field, scope, provenance)?));
    }
    Ok(CanonicalEvidenceNode::StructuralRecord {
        class: class.to_owned(),
        fields: sort_unique_utf16(pairs, "structural record field")?,
    })
}

fn canonicalize_value_node(
    module: &str,
    name: &str,
    def_id: Option<&DefId>,
    type_args: &[Type],
    witnesses: &[TypeRelationWitness],
    scope: &EvidenceScope,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalEvidenceNode, NonCanonical> {
    let resolved = match def_id {
        Some(id) => id.clone(),
        None => def_id_from_provenance(module, name, Namespace::Value, Decl::Let, provenance)?,
    };
    Ok(CanonicalEvidenceNode::Value {
        def_id: resolved,
        type_args: encode_types_in_scope(type_args, scope, provenance)?,
        witnesses: encode_witnesses(witnesses, scope, provenance)?,
    })
}

fn canonicalize_node(
    input: &EvidenceInput,
    scope: &EvidenceScope,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalEvidenceNode, NonCanonical> {
    match input {
        EvidenceInput::Instance {
            module,
            name,
            class,
            type_args,
            substitutions,
            witnesses,
            args,
        } => Ok(CanonicalEvidenceNode::Instance {
            target: InstanceId::from_provenance(module, name, provenance)?,
            class: class.clone(),
            type_args: encode_types_in_scope(type_args, scope, provenance)?,
            substitutions: encode_types_in_scope(substitutions, scope, provenance)?,
            witnesses: encode_witnesses(witnesses, scope, provenance)?,
            args: args
                .iter()
                .map(|arg| canonicalize_node(arg, scope, provenance))
                .collect::<Result<Vec<_>, _>>()?,
        }),
        EvidenceInput::Given(name) => Ok(CanonicalEvidenceNode::Given(de_bruijn_pos(
            &scope.givens,
            name,
        )?)),
        EvidenceInput::Value {
            module,
            name,
            def_id,
            type_args,
            witnesses,
        } => canonicalize_value_node(
            module,
            name,
            def_id.as_ref(),
            type_args,
            witnesses,
            scope,
            provenance,
        ),
        EvidenceInput::Opened { binder, field } => {
            if field.is_empty() {
                return Err(NonCanonical::InvalidIdentity(
                    "empty opened dictionary field name".into(),
                ));
            }
            Ok(CanonicalEvidenceNode::Opened {
                binder: de_bruijn_pos(&scope.locals, binder)?,
                field: field.clone(),
            })
        }
        EvidenceInput::Field(local) => Ok(CanonicalEvidenceNode::Field(de_bruijn_pos(
            &scope.locals,
            local,
        )?)),
        EvidenceInput::Super { dict, class } => {
            if class.is_empty() {
                return Err(NonCanonical::InvalidIdentity(
                    "empty superclass slot name".into(),
                ));
            }
            Ok(CanonicalEvidenceNode::Super {
                dict: Box::new(canonicalize_node(dict, scope, provenance)?),
                class: class.clone(),
            })
        }
        EvidenceInput::Lambda { params, body } => {
            canonicalize_lambda(params, body, scope, provenance)
        }
        EvidenceInput::Apply { func, args } => canonicalize_apply(func, args, scope, provenance),
        EvidenceInput::Structural { class, fields } => {
            if class.is_empty() {
                return Err(NonCanonical::InvalidIdentity(
                    "empty structural class name".into(),
                ));
            }
            let encoded_fields = fields
                .iter()
                .map(|field| canonicalize_node(field, scope, provenance))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(CanonicalEvidenceNode::Structural {
                class: class.clone(),
                fields: encoded_fields,
            })
        }
        EvidenceInput::StructuralRecord { class, fields } => {
            canonicalize_structural_record(class, fields, scope, provenance)
        }
        EvidenceInput::Primitive { constraint, labels } => Ok(CanonicalEvidenceNode::Primitive {
            constraint: constraint.clone(),
            labels: normalize_labels(labels),
        }),
        EvidenceInput::Site { place, definition } => Ok(CanonicalEvidenceNode::Site {
            place: place.clone(),
            definition: definition.clone(),
        }),
        EvidenceInput::Error => Err(NonCanonical::ErrorDict),
    }
}

fn canonicalize_lambda(
    params: &[String],
    body: &EvidenceInput,
    scope: &EvidenceScope,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalEvidenceNode, NonCanonical> {
    validate_lambda_params(params)?;
    let mut inner_scope = scope.clone();
    inner_scope.givens.extend(params.iter().cloned());
    Ok(CanonicalEvidenceNode::Lambda {
        arity: u64::try_from(params.len()).map_err(|_| {
            NonCanonical::InvalidIdentity("quantified dictionary arity overflow".into())
        })?,
        body: Box::new(canonicalize_node(body, &inner_scope, provenance)?),
    })
}

pub(super) fn validate_lambda_params(params: &[String]) -> Result<(), NonCanonical> {
    for (idx, param) in params.iter().enumerate() {
        if param.is_empty() {
            return Err(NonCanonical::InvalidIdentity(
                "empty quantified dictionary parameter name".into(),
            ));
        }
        if params[..idx].iter().any(|prev| prev == param) {
            return Err(NonCanonical::InvalidIdentity(format!(
                "duplicate quantified dictionary parameter `{param}`"
            )));
        }
    }
    Ok(())
}

fn canonicalize_apply(
    func: &EvidenceInput,
    args: &[EvidenceInput],
    scope: &EvidenceScope,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalEvidenceNode, NonCanonical> {
    Ok(CanonicalEvidenceNode::Apply {
        func: Box::new(canonicalize_node(func, scope, provenance)?),
        args: args
            .iter()
            .map(|arg| canonicalize_node(arg, scope, provenance))
            .collect::<Result<Vec<_>, _>>()?,
    })
}

fn node_to_cbor(node: &CanonicalEvidenceNode) -> CborValue {
    match node {
        CanonicalEvidenceNode::Instance {
            target,
            class,
            type_args,
            substitutions,
            witnesses,
            args,
        } => tagged(
            NODE_TAG_INSTANCE,
            [
                target
                    .to_cbor()
                    .expect("CanonicalEvidenceNode::Instance holds a validated InstanceId"),
                class.as_ref().map_or(CborValue::Null, DefId::to_cbor),
                CborValue::Array(type_args.clone()),
                CborValue::Array(substitutions.clone()),
                CborValue::Array(witnesses.iter().map(witness_to_cbor).collect()),
                CborValue::Array(args.iter().map(node_to_cbor).collect()),
            ],
        ),
        CanonicalEvidenceNode::Given(idx) => tagged(NODE_TAG_GIVEN, [CborValue::Unsigned(*idx)]),
        CanonicalEvidenceNode::Value {
            def_id,
            type_args,
            witnesses,
        } => tagged(
            NODE_TAG_VALUE,
            [
                def_id.to_cbor(),
                CborValue::Array(type_args.clone()),
                CborValue::Array(witnesses.iter().map(witness_to_cbor).collect()),
            ],
        ),
        CanonicalEvidenceNode::Opened { binder, field } => tagged(
            NODE_TAG_OPENED,
            [CborValue::Unsigned(*binder), field.as_str().into()],
        ),
        CanonicalEvidenceNode::Field(idx) => tagged(NODE_TAG_FIELD, [CborValue::Unsigned(*idx)]),
        CanonicalEvidenceNode::Super { dict, class } => {
            tagged(NODE_TAG_SUPER, [node_to_cbor(dict), class.as_str().into()])
        }
        CanonicalEvidenceNode::Lambda { arity, body } => tagged(
            NODE_TAG_LAMBDA,
            [CborValue::Unsigned(*arity), node_to_cbor(body)],
        ),
        CanonicalEvidenceNode::Apply { func, args } => tagged(
            NODE_TAG_APPLY,
            [
                node_to_cbor(func),
                CborValue::Array(args.iter().map(node_to_cbor).collect()),
            ],
        ),
        CanonicalEvidenceNode::Structural { class, fields } => tagged(
            NODE_TAG_STRUCTURAL,
            [
                class.as_str().into(),
                CborValue::Array(fields.iter().map(node_to_cbor).collect()),
            ],
        ),
        CanonicalEvidenceNode::Primitive { constraint, labels } => tagged(
            NODE_TAG_PRIMITIVE,
            [
                constraint.as_str().into(),
                CborValue::Array(labels.iter().cloned().map(CborValue::Text).collect()),
            ],
        ),
        CanonicalEvidenceNode::Site { place, definition } => tagged(
            NODE_TAG_SITE,
            [place.as_str().into(), definition.as_str().into()],
        ),
        CanonicalEvidenceNode::StructuralRecord { class, fields } => tagged(
            NODE_TAG_STRUCTURAL_RECORD,
            [
                class.as_str().into(),
                CborValue::Array(
                    fields
                        .iter()
                        .map(|(label, field)| {
                            CborValue::Array(vec![label.as_str().into(), node_to_cbor(field)])
                        })
                        .collect(),
                ),
            ],
        ),
    }
}

/// Canonicalizes a lowered [`Dict`] tree into Level 2 declaration/lookup evidence (`flick:evidence:v1`).
///
/// # Errors
///
/// Returns [`NonCanonical::ErrorDict`] on `Dict::Error`, [`NonCanonical::UnboundBinder`] if a
/// `Given`, `Field`, or `Opened` binder is not in `scope`, or [`NonCanonical::MissingProvenance`]
/// if a referenced module is absent from `provenance`.
pub fn canonical_dict_evidence(
    dict: &Dict,
    scope: &EvidenceScope,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalEvidence, NonCanonical> {
    canonical_evidence(&EvidenceInput::from_dict(dict), scope, provenance)
}

/// Canonicalizes structured declaration/lookup evidence (selected instance, type arguments,
/// positional substitutions, explicit type-relation witnesses, and nested evidence trees) into
/// `"flick:evidence:v1"` CBOR and a typed [`EvidenceHash`].
///
/// # Errors
///
/// Returns [`NonCanonical`] if any `Dict::Error`, unresolved metavariable, skolem, error type,
/// unbound binder, missing provenance entry, or duplicate record label is encountered.
pub fn canonical_evidence(
    input: &EvidenceInput,
    scope: &EvidenceScope,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalEvidence, NonCanonical> {
    let node = canonicalize_node(input, scope, provenance)?;
    let payload = node_to_cbor(&node);
    let bytes = encode_frame(EvidenceHash::DOMAIN, EvidenceHash::SCHEMA, &payload)
        .expect("EvidenceHash uses a valid non-empty domain and schema >= 1");
    let hash = EvidenceHash::from_payload(&bytes);
    Ok(CanonicalEvidence { bytes, hash, node })
}
