//! Strict D04 CBOR decoder for `"flick:instance:v1"` concrete implementation fingerprints.

use super::decode::{
    decode_instance_id, expect_array, expect_non_empty_text, expect_u64, verify_strict_utf16_order,
};
use super::instance_encode::{
    DYNAMIC_TAG_FIELD, DYNAMIC_TAG_GIVEN, DYNAMIC_TAG_OPENED, IDENTITY_TAG_DECLARED,
    IDENTITY_TAG_EXPLICIT_DICT, REF_TAG_BODY, REF_TAG_DECLARATION, REF_TAG_DYNAMIC,
    REF_TAG_IMPLEMENTATION,
};
use super::instance_model::{
    CanonicalInstance, DefaultMethodEvidence, EvidenceRef, InstanceIdentity,
};
use super::model::DynamicDictRef;
use crate::ir::identity::address::{BodyHash, EvidenceHash, InstanceHash};
use crate::ir::identity::cbor::{CborError, CborValue, DecodeLimits, FrameError, decode_frame};
use crate::ir::identity::logical::DefId;

fn decode_dynamic_ref(value: &CborValue) -> Result<DynamicDictRef, CborError> {
    let items = expect_array(value, "expected tagged DynamicDictRef array")?;
    match items {
        [CborValue::Unsigned(DYNAMIC_TAG_GIVEN), idx_val] => Ok(DynamicDictRef::Given(expect_u64(
            idx_val,
            "expected unsigned Given index",
        )?)),
        [CborValue::Unsigned(DYNAMIC_TAG_FIELD), idx_val] => Ok(DynamicDictRef::Field(expect_u64(
            idx_val,
            "expected unsigned Field index",
        )?)),
        [
            CborValue::Unsigned(DYNAMIC_TAG_OPENED),
            binder_val,
            field_val,
        ] => Ok(DynamicDictRef::Opened {
            binder: expect_u64(binder_val, "expected unsigned Opened binder index")?,
            field: expect_non_empty_text(field_val, "Opened requires non-empty field name")?,
        }),
        _ => Err(CborError::InvalidSemanticValue(
            "invalid DynamicDictRef tag or arity",
        )),
    }
}

fn decode_evidence_ref(value: &CborValue) -> Result<EvidenceRef, CborError> {
    let items = expect_array(value, "expected tagged EvidenceRef array")?;
    match items {
        [CborValue::Unsigned(REF_TAG_DYNAMIC), dyn_val] => {
            Ok(EvidenceRef::Dynamic(decode_dynamic_ref(dyn_val)?))
        }
        [CborValue::Unsigned(REF_TAG_DECLARATION), ref_val] => {
            let semantic = ref_val.decode_semantic_ref()?;
            let hash = EvidenceHash::try_from(semantic).map_err(CborError::InvalidReference)?;
            Ok(EvidenceRef::Declaration(hash))
        }
        [CborValue::Unsigned(REF_TAG_IMPLEMENTATION), ref_val] => {
            let semantic = ref_val.decode_semantic_ref()?;
            let hash = InstanceHash::try_from(semantic).map_err(CborError::InvalidReference)?;
            Ok(EvidenceRef::Implementation(hash))
        }
        [CborValue::Unsigned(REF_TAG_BODY), ref_val] => {
            let semantic = ref_val.decode_semantic_ref()?;
            let hash = BodyHash::try_from(semantic).map_err(CborError::InvalidReference)?;
            Ok(EvidenceRef::Body(hash))
        }
        _ => Err(CborError::InvalidSemanticValue(
            "invalid EvidenceRef tag or arity",
        )),
    }
}

fn decode_identity(value: &CborValue) -> Result<InstanceIdentity, CborError> {
    let items = expect_array(value, "expected tagged InstanceIdentity array")?;
    match items {
        [
            CborValue::Unsigned(IDENTITY_TAG_DECLARED),
            inst_val,
            class_val,
            type_args_val,
        ] => Ok(InstanceIdentity::Declared {
            instance: decode_instance_id(inst_val)?,
            class: DefId::from_cbor(class_val)?,
            type_args: expect_array(type_args_val, "expected declared type_args array")?.to_vec(),
        }),
        [
            CborValue::Unsigned(IDENTITY_TAG_EXPLICIT_DICT),
            def_val,
            class_val,
            type_args_val,
        ] => {
            let def_id = if def_val.is_null() {
                None
            } else {
                Some(DefId::from_cbor(def_val)?)
            };
            let class = if class_val.is_null() {
                None
            } else {
                Some(DefId::from_cbor(class_val)?)
            };
            let type_args =
                expect_array(type_args_val, "expected explicit dict type_args array")?.to_vec();
            Ok(InstanceIdentity::ExplicitDictionary {
                def_id,
                class,
                type_args,
            })
        }
        _ => Err(CborError::InvalidSemanticValue(
            "invalid InstanceIdentity tag or arity",
        )),
    }
}

fn decode_supers(value: &CborValue) -> Result<Vec<(String, EvidenceRef)>, CborError> {
    let raw_supers = expect_array(value, "expected supers array")?;
    let mut supers = Vec::with_capacity(raw_supers.len());
    for entry in raw_supers {
        let pair = expect_array(entry, "expected [slot, evidence_ref] pair")?;
        let [slot_val, ref_val] = pair else {
            return Err(CborError::InvalidSemanticValue(
                "expected [slot, evidence_ref] pair",
            ));
        };
        let slot = expect_non_empty_text(slot_val, "superclass slot must be non-empty")?;
        supers.push((slot, decode_evidence_ref(ref_val)?));
    }
    verify_strict_utf16_order(
        supers.iter().map(|(slot, _)| slot.as_str()),
        "superclass slots must be unique and sorted in strict UTF-16 order",
    )?;
    Ok(supers)
}

fn decode_methods(value: &CborValue) -> Result<Vec<(String, BodyHash)>, CborError> {
    let raw_methods = expect_array(value, "expected methods array")?;
    let mut methods = Vec::with_capacity(raw_methods.len());
    for entry in raw_methods {
        let pair = expect_array(entry, "expected [method_name, body_hash_ref] pair")?;
        let [name_val, hash_val] = pair else {
            return Err(CborError::InvalidSemanticValue(
                "expected [method_name, body_hash_ref] pair",
            ));
        };
        let name = expect_non_empty_text(name_val, "method name must be non-empty")?;
        let semantic = hash_val.decode_semantic_ref()?;
        let body_hash = BodyHash::try_from(semantic).map_err(CborError::InvalidReference)?;
        methods.push((name, body_hash));
    }
    verify_strict_utf16_order(
        methods.iter().map(|(name, _)| name.as_str()),
        "instance methods must be unique and sorted in strict UTF-16 order",
    )?;
    Ok(methods)
}

fn decode_defaults(value: &CborValue) -> Result<Vec<DefaultMethodEvidence>, CborError> {
    let raw_defaults = expect_array(value, "expected defaults array")?;
    let mut defaults = Vec::with_capacity(raw_defaults.len());
    for entry in raw_defaults {
        let triple = expect_array(entry, "expected [method, own_dicts, evidence_refs] triple")?;
        let [name_val, own_val, refs_val] = triple else {
            return Err(CborError::InvalidSemanticValue(
                "expected [method, own_dicts, evidence_refs] triple",
            ));
        };
        let method = expect_non_empty_text(name_val, "default method name must be non-empty")?;
        let own_dicts = expect_u64(own_val, "expected unsigned own_dicts count")?;
        let evidence = expect_array(refs_val, "expected default evidence array")?
            .iter()
            .map(decode_evidence_ref)
            .collect::<Result<Vec<_>, _>>()?;
        defaults.push(DefaultMethodEvidence {
            method,
            own_dicts,
            evidence,
        });
    }
    verify_strict_utf16_order(
        defaults.iter().map(|entry| entry.method.as_str()),
        "default methods must be unique and sorted in strict UTF-16 order",
    )?;
    Ok(defaults)
}

pub(super) fn decode_instance(
    bytes: &[u8],
    limits: DecodeLimits,
) -> Result<CanonicalInstance, FrameError> {
    let frame = decode_frame(bytes, InstanceHash::DOMAIN, InstanceHash::SCHEMA, limits)?;
    let items = expect_array(
        &frame.payload,
        "expected 8-element CanonicalInstance payload",
    )?;
    let [
        identity_val,
        context_arity_val,
        applied_val,
        supers_val,
        methods_val,
        defaults_val,
        derived_val,
        enumerates_val,
    ] = items
    else {
        return Err(CborError::InvalidSemanticValue(
            "expected 8-element CanonicalInstance payload",
        )
        .into());
    };

    let identity = decode_identity(identity_val)?;
    let context_arity = expect_u64(context_arity_val, "expected unsigned context_arity")?;
    let applied_args = expect_array(applied_val, "expected applied_args array")?
        .iter()
        .map(decode_evidence_ref)
        .collect::<Result<Vec<_>, _>>()?;
    let supers = decode_supers(supers_val)?;
    let methods = decode_methods(methods_val)?;
    let defaults = decode_defaults(defaults_val)?;
    let derived_fields = expect_array(derived_val, "expected derived_fields array")?
        .iter()
        .map(decode_evidence_ref)
        .collect::<Result<Vec<_>, _>>()?;
    let enumerates = if enumerates_val.is_null() {
        None
    } else {
        Some(DefId::from_cbor(enumerates_val)?)
    };

    let hash = InstanceHash::from_payload(bytes);
    Ok(CanonicalInstance {
        bytes: bytes.to_vec(),
        hash,
        identity,
        context_arity,
        applied_args,
        supers,
        methods,
        defaults,
        derived_fields,
        enumerates,
    })
}
