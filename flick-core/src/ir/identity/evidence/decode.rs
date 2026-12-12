//! Strict D04 CBOR decoder for `"flick:evidence:v1"` and shared decoding helpers.

use std::cmp::Ordering;

use flick_ir::cmp_utf16;

use super::encode::{
    NODE_TAG_APPLY, NODE_TAG_FIELD, NODE_TAG_GIVEN, NODE_TAG_INSTANCE, NODE_TAG_LAMBDA,
    NODE_TAG_OPENED, NODE_TAG_PRIMITIVE, NODE_TAG_SITE, NODE_TAG_STRUCTURAL,
    NODE_TAG_STRUCTURAL_RECORD, NODE_TAG_SUPER, NODE_TAG_VALUE, WITNESS_TAG_FUNDEP,
    WITNESS_TAG_RELATION, WITNESS_TAG_TYPE_EQ,
};
use super::model::{CanonicalEvidence, CanonicalEvidenceNode, CanonicalWitness, InstanceId};
use crate::ir::identity::address::EvidenceHash;
use crate::ir::identity::cbor::{CborError, CborValue, DecodeLimits, FrameError, decode_frame};
use crate::ir::identity::logical::{DefId, ModuleIdentity};

pub(super) fn expect_array<'a>(
    value: &'a CborValue,
    msg: &'static str,
) -> Result<&'a [CborValue], CborError> {
    value.as_array().ok_or(CborError::InvalidSemanticValue(msg))
}

pub(super) fn expect_text<'a>(
    value: &'a CborValue,
    msg: &'static str,
) -> Result<&'a str, CborError> {
    match value {
        CborValue::Text(text) => Ok(text.as_str()),
        _ => Err(CborError::InvalidSemanticValue(msg)),
    }
}

pub(super) fn expect_non_empty_text(
    value: &CborValue,
    msg: &'static str,
) -> Result<String, CborError> {
    let text = expect_text(value, msg)?;
    if text.is_empty() {
        return Err(CborError::InvalidSemanticValue(msg));
    }
    Ok(text.to_owned())
}

pub(super) fn expect_u64(value: &CborValue, msg: &'static str) -> Result<u64, CborError> {
    match value {
        CborValue::Unsigned(n) => Ok(*n),
        _ => Err(CborError::InvalidSemanticValue(msg)),
    }
}

pub(super) fn verify_strict_utf16_order<'a>(
    keys: impl IntoIterator<Item = &'a str>,
    msg: &'static str,
) -> Result<(), CborError> {
    let mut prev: Option<&str> = None;
    for key in keys {
        if let Some(last) = prev
            && cmp_utf16(last, key) != Ordering::Less
        {
            return Err(CborError::InvalidSemanticValue(msg));
        }
        prev = Some(key);
    }
    Ok(())
}

fn decode_sorted_labels(value: &CborValue) -> Result<Vec<String>, CborError> {
    let items = expect_array(value, "expected sorted label array")?;
    let mut labels = Vec::with_capacity(items.len());
    for item in items {
        labels.push(expect_text(item, "expected text label")?.to_owned());
    }
    verify_strict_utf16_order(
        labels.iter().map(String::as_str),
        "labels must be unique and sorted in strict UTF-16 order",
    )?;
    Ok(labels)
}

pub(super) fn decode_instance_id(value: &CborValue) -> Result<InstanceId, CborError> {
    let items = expect_array(value, "expected InstanceId array [module_identity, name]")?;
    let [module_val, name_val] = items else {
        return Err(CborError::InvalidSemanticValue(
            "expected InstanceId array [module_identity, name]",
        ));
    };
    let module = ModuleIdentity::from_cbor(module_val)?;
    let name = expect_non_empty_text(name_val, "InstanceId requires non-empty name")?;
    InstanceId::try_new(module, name).ok_or(CborError::InvalidSemanticValue(
        "InstanceId requires a resolved ModuleIdentity and non-empty name",
    ))
}

fn decode_witness(value: &CborValue) -> Result<CanonicalWitness, CborError> {
    let items = expect_array(value, "expected tagged CanonicalWitness array")?;
    match items {
        [CborValue::Unsigned(WITNESS_TAG_TYPE_EQ), lhs, rhs] => Ok(CanonicalWitness::TypeEq {
            lhs: lhs.clone(),
            rhs: rhs.clone(),
        }),
        [
            CborValue::Unsigned(WITNESS_TAG_FUNDEP),
            class_val,
            det_val,
            res_val,
        ] => {
            let class = DefId::from_cbor(class_val)?;
            let determining = expect_array(det_val, "expected fundep determining array")?.to_vec();
            let determined = expect_array(res_val, "expected fundep determined array")?.to_vec();
            Ok(CanonicalWitness::Fundep {
                class,
                determining,
                determined,
            })
        }
        [
            CborValue::Unsigned(WITNESS_TAG_RELATION),
            constraint_val,
            labels_val,
        ] => Ok(CanonicalWitness::Relation {
            constraint: constraint_val.clone(),
            labels: decode_sorted_labels(labels_val)?,
        }),
        _ => Err(CborError::InvalidSemanticValue(
            "invalid CanonicalWitness tag or arity",
        )),
    }
}

fn decode_instance_node(
    target_val: &CborValue,
    class_val: &CborValue,
    type_args_val: &CborValue,
    subst_val: &CborValue,
    witnesses_val: &CborValue,
    args_val: &CborValue,
) -> Result<CanonicalEvidenceNode, CborError> {
    let target = decode_instance_id(target_val)?;
    let class = if class_val.is_null() {
        None
    } else {
        Some(DefId::from_cbor(class_val)?)
    };
    let type_args = expect_array(type_args_val, "expected instance type_args array")?.to_vec();
    let substitutions = expect_array(subst_val, "expected instance substitutions array")?.to_vec();
    let witnesses = expect_array(witnesses_val, "expected instance witnesses array")?
        .iter()
        .map(decode_witness)
        .collect::<Result<Vec<_>, _>>()?;
    let args = expect_array(args_val, "expected instance nested evidence array")?
        .iter()
        .map(decode_node)
        .collect::<Result<Vec<_>, _>>()?;
    Ok(CanonicalEvidenceNode::Instance {
        target,
        class,
        type_args,
        substitutions,
        witnesses,
        args,
    })
}

fn decode_structural_record_node(
    class_val: &CborValue,
    fields_val: &CborValue,
) -> Result<CanonicalEvidenceNode, CborError> {
    let class = expect_non_empty_text(class_val, "StructuralRecord requires non-empty class")?;
    let raw_fields = expect_array(fields_val, "expected structural record fields array")?;
    let mut fields = Vec::with_capacity(raw_fields.len());
    for entry in raw_fields {
        let pair = expect_array(entry, "expected [label, field_evidence] pair")?;
        let [label_val, entry_val] = pair else {
            return Err(CborError::InvalidSemanticValue(
                "expected [label, field_evidence] pair",
            ));
        };
        let label = expect_non_empty_text(
            label_val,
            "structural record field requires non-empty label",
        )?;
        fields.push((label, decode_node(entry_val)?));
    }
    verify_strict_utf16_order(
        fields.iter().map(|(label, _)| label.as_str()),
        "structural record fields must be unique and sorted in strict UTF-16 order",
    )?;
    Ok(CanonicalEvidenceNode::StructuralRecord { class, fields })
}

fn decode_node(value: &CborValue) -> Result<CanonicalEvidenceNode, CborError> {
    let items = expect_array(value, "expected tagged CanonicalEvidenceNode array")?;
    match items {
        [
            CborValue::Unsigned(NODE_TAG_INSTANCE),
            target_val,
            class_val,
            type_args_val,
            subst_val,
            witnesses_val,
            args_val,
        ] => decode_instance_node(
            target_val,
            class_val,
            type_args_val,
            subst_val,
            witnesses_val,
            args_val,
        ),
        [CborValue::Unsigned(NODE_TAG_GIVEN), idx_val] => Ok(CanonicalEvidenceNode::Given(
            expect_u64(idx_val, "expected unsigned Given binder index")?,
        )),
        [
            CborValue::Unsigned(NODE_TAG_VALUE),
            def_val,
            type_args_val,
            witnesses_val,
        ] => {
            let def_id = DefId::from_cbor(def_val)?;
            let type_args = expect_array(type_args_val, "expected value type_args array")?.to_vec();
            let witnesses = expect_array(witnesses_val, "expected value witnesses array")?
                .iter()
                .map(decode_witness)
                .collect::<Result<Vec<_>, _>>()?;
            Ok(CanonicalEvidenceNode::Value {
                def_id,
                type_args,
                witnesses,
            })
        }
        [CborValue::Unsigned(NODE_TAG_OPENED), binder_val, field_val] => {
            Ok(CanonicalEvidenceNode::Opened {
                binder: expect_u64(binder_val, "expected unsigned Opened binder index")?,
                field: expect_non_empty_text(field_val, "Opened requires non-empty field name")?,
            })
        }
        [CborValue::Unsigned(NODE_TAG_FIELD), idx_val] => Ok(CanonicalEvidenceNode::Field(
            expect_u64(idx_val, "expected unsigned Field binder index")?,
        )),
        [CborValue::Unsigned(NODE_TAG_SUPER), dict_val, class_val] => {
            Ok(CanonicalEvidenceNode::Super {
                dict: Box::new(decode_node(dict_val)?),
                class: expect_non_empty_text(class_val, "Super requires non-empty class slot")?,
            })
        }
        [
            CborValue::Unsigned(NODE_TAG_STRUCTURAL),
            class_val,
            fields_val,
        ] => {
            let class = expect_non_empty_text(class_val, "Structural requires non-empty class")?;
            let fields = expect_array(fields_val, "expected structural fields array")?
                .iter()
                .map(decode_node)
                .collect::<Result<Vec<_>, _>>()?;
            Ok(CanonicalEvidenceNode::Structural { class, fields })
        }
        [
            CborValue::Unsigned(NODE_TAG_PRIMITIVE),
            constraint_val,
            labels_val,
        ] => Ok(CanonicalEvidenceNode::Primitive {
            constraint: expect_text(constraint_val, "expected primitive constraint text")?
                .to_owned(),
            labels: decode_sorted_labels(labels_val)?,
        }),
        [CborValue::Unsigned(NODE_TAG_SITE), place_val, def_val] => {
            Ok(CanonicalEvidenceNode::Site {
                place: expect_text(place_val, "expected site place text")?.to_owned(),
                definition: expect_text(def_val, "expected site definition text")?.to_owned(),
            })
        }
        [
            CborValue::Unsigned(NODE_TAG_STRUCTURAL_RECORD),
            class_val,
            fields_val,
        ] => decode_structural_record_node(class_val, fields_val),
        [CborValue::Unsigned(NODE_TAG_LAMBDA), arity_val, body_val] => {
            decode_lambda_node(arity_val, body_val)
        }
        [CborValue::Unsigned(NODE_TAG_APPLY), func_val, args_val] => {
            decode_apply_node(func_val, args_val)
        }
        _ => Err(CborError::InvalidSemanticValue(
            "invalid CanonicalEvidenceNode tag or arity",
        )),
    }
}

fn decode_lambda_node(
    arity_val: &CborValue,
    body_val: &CborValue,
) -> Result<CanonicalEvidenceNode, CborError> {
    Ok(CanonicalEvidenceNode::Lambda {
        arity: expect_u64(arity_val, "expected unsigned Lambda arity")?,
        body: Box::new(decode_node(body_val)?),
    })
}

fn decode_apply_node(
    func_val: &CborValue,
    args_val: &CborValue,
) -> Result<CanonicalEvidenceNode, CborError> {
    let func = Box::new(decode_node(func_val)?);
    let args = expect_array(args_val, "expected Apply args array")?
        .iter()
        .map(decode_node)
        .collect::<Result<Vec<_>, _>>()?;
    Ok(CanonicalEvidenceNode::Apply { func, args })
}

pub(super) fn decode_evidence(
    bytes: &[u8],
    limits: DecodeLimits,
) -> Result<CanonicalEvidence, FrameError> {
    let frame = decode_frame(bytes, EvidenceHash::DOMAIN, EvidenceHash::SCHEMA, limits)?;
    let node = decode_node(&frame.payload)?;
    let hash = EvidenceHash::from_payload(bytes);
    Ok(CanonicalEvidence {
        bytes: bytes.to_vec(),
        hash,
        node,
    })
}
