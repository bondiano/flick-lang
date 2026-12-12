//! Strict cross-validation of Projection 2 (dictionary evidence & instances) against [`flick_ir::Program`].

use std::collections::BTreeMap;

use flick_ir::{Dict, Expr, ExprKind, InstanceInfo, ItemKind, Module, Program};

use super::SemanticSidecar;
use super::build_contracts::item_matches_def;
use super::build_evidence::is_explicit_dictionary_expr;
use super::error::SidecarError;
use super::model::{
    EvidenceProjection, EvidenceSite, EvidenceSiteKind, InstanceEvidenceEntry,
    InstanceEvidenceKind, ItemRef,
};
use super::scope::{def_id_matches_module, resolve_item, resolve_node_with_scope};
use super::validate::check_order;
use super::validate_contracts::InstanceContractShape;
use crate::iface::{Decl, Namespace};
use crate::ir::identity::address::InstanceHash;
use crate::ir::identity::body::canonical_scoped_body;
use crate::ir::identity::cbor::DecodeLimits;
use crate::ir::identity::evidence::{
    CanonicalEvidence, CanonicalEvidenceNode, CanonicalInstance, DefaultMethodEvidence,
    EvidenceMode, EvidenceRef, EvidenceScope, ExplicitDictionaryInput, InstanceId,
    InstanceIdentity, canonical_dict_evidence, canonical_explicit_dictionary,
    def_id_from_provenance,
};
use crate::ir::identity::logical::{DefId, ModuleIdentity};

struct VerifiedInstances<'a> {
    type_params: BTreeMap<ItemRef, &'a [String]>,
    declared: BTreeMap<InstanceId, InstanceHash>,
    explicit_dicts: BTreeMap<DefId, InstanceHash>,
}

pub(super) fn validate_evidence(
    program: &Program,
    sidecar: &SemanticSidecar,
    origins: &BTreeMap<String, String>,
    instance_shapes: &BTreeMap<InstanceId, InstanceContractShape>,
    evidence: &EvidenceProjection,
) -> Result<(), SidecarError> {
    check_order(&evidence.instances, "evidence.instances", |a, b| {
        a.item_ref.cmp(&b.item_ref)
    })?;
    let mut verified = VerifiedInstances {
        type_params: BTreeMap::new(),
        declared: BTreeMap::new(),
        explicit_dicts: BTreeMap::new(),
    };
    for entry in &evidence.instances {
        validate_instance_entry(
            program,
            sidecar,
            origins,
            instance_shapes,
            entry,
            &mut verified,
        )?;
    }

    check_order(&evidence.sites, "evidence.sites", |a, b| {
        a.node
            .cmp(&b.node)
            .then_with(|| a.kind.cmp(&b.kind))
            .then_with(|| a.dict_index.cmp(&b.dict_index))
    })?;
    for site in &evidence.sites {
        validate_evidence_site(program, sidecar, &verified, site)?;
    }
    Ok(())
}

fn validate_evidence_site(
    program: &Program,
    sidecar: &SemanticSidecar,
    verified: &VerifiedInstances<'_>,
    site: &EvidenceSite,
) -> Result<(), SidecarError> {
    let tps = verified
        .type_params
        .get(&site.node.item)
        .copied()
        .unwrap_or(&[]);
    let (expr, scope) = resolve_node_with_scope(program, &site.node, tps)?;
    if let Some(owner) = &site.owner {
        let (ir_module, item) = resolve_item(program, site.node.item)?;
        let mod_id = sidecar
            .provenance
            .get(&ir_module.name)
            .ok_or_else(|| SidecarError::DanglingDefId(Box::new(owner.clone())))?;
        if !def_id_matches_module(owner, mod_id) || !item_matches_def(item, owner) {
            return Err(SidecarError::DanglingDefId(Box::new(owner.clone())));
        }
    }
    let dict = match (site.kind, &expr.kind) {
        (EvidenceSiteKind::Method, ExprKind::Method { dict, .. }) if site.dict_index == 0 => dict,
        (EvidenceSiteKind::DictArg, ExprKind::Dicts(_, dicts)) => dicts
            .get(site.dict_index as usize)
            .ok_or_else(|| SidecarError::ContradictoryFact {
                kind: "evidence_site",
                detail: format!("dict_index {} out of bounds", site.dict_index),
            })?,
        _ => {
            return Err(SidecarError::ContradictoryFact {
                kind: "evidence_site",
                detail: "IR node kind disagrees with EvidenceSiteKind".into(),
            });
        }
    };
    let decoded = CanonicalEvidence::decode(&site.evidence_bytes, DecodeLimits::DEFAULT)?;
    if decoded.hash() != site.evidence_hash || decoded.mode() != site.mode {
        return Err(SidecarError::ContradictoryFact {
            kind: "evidence_hash",
            detail: "stored EvidenceHash or mode disagrees with canonical evidence bytes".into(),
        });
    }
    let expected = canonical_dict_evidence(dict, &scope, &sidecar.provenance)?;
    if expected.hash() != site.evidence_hash || expected.bytes() != site.evidence_bytes {
        return Err(SidecarError::ContradictoryFact {
            kind: "evidence_hash",
            detail: "recomputed EvidenceHash from Program disagrees with sidecar".into(),
        });
    }
    if let Some(inst_hash) = site.instance_hash {
        verify_site_instance_hash(site.mode, decoded.node(), inst_hash, verified)?;
    }
    Ok(())
}

fn verify_site_instance_hash(
    mode: EvidenceMode,
    node: &CanonicalEvidenceNode,
    inst_hash: InstanceHash,
    verified: &VerifiedInstances<'_>,
) -> Result<(), SidecarError> {
    if mode != EvidenceMode::Static {
        return Err(SidecarError::ContradictoryFact {
            kind: "instance_hash",
            detail: "non-static evidence site cannot carry a concrete InstanceHash".into(),
        });
    }
    match node {
        CanonicalEvidenceNode::Instance { target, .. } => {
            if let Some(&known) = verified.declared.get(target)
                && known != inst_hash
            {
                return Err(SidecarError::ContradictoryFact {
                    kind: "instance_hash",
                    detail: format!(
                        "site InstanceHash disagrees with instance `{}`",
                        target.name
                    ),
                });
            }
        }
        CanonicalEvidenceNode::Value { def_id, .. } => {
            if let Some(&known) = verified.explicit_dicts.get(def_id)
                && known != inst_hash
            {
                return Err(SidecarError::ContradictoryFact {
                    kind: "instance_hash",
                    detail: format!(
                        "site InstanceHash disagrees with explicit dictionary `{}`",
                        def_id.entity().name
                    ),
                });
            }
        }
        _ => {}
    }
    Ok(())
}

fn validate_instance_entry<'a>(
    program: &Program,
    sidecar: &SemanticSidecar,
    origins: &BTreeMap<String, String>,
    instance_shapes: &BTreeMap<InstanceId, InstanceContractShape>,
    entry: &'a InstanceEvidenceEntry,
    verified: &mut VerifiedInstances<'a>,
) -> Result<(), SidecarError> {
    let (ir_module, item) = resolve_item(program, entry.item_ref)?;
    let decoded = CanonicalInstance::decode(&entry.instance_bytes, DecodeLimits::DEFAULT)?;
    if decoded.hash() != entry.instance_hash {
        return Err(SidecarError::ContradictoryFact {
            kind: "instance_hash",
            detail: "stored InstanceHash disagrees with canonical instance bytes".into(),
        });
    }
    match (&entry.kind, &item.kind) {
        (
            InstanceEvidenceKind::Declared {
                instance_id,
                type_params,
            },
            ItemKind::Instance { info, methods },
        ) => {
            validate_declared_instance(
                sidecar,
                origins,
                instance_shapes,
                info,
                methods,
                instance_id,
                type_params,
                &decoded,
            )?;
            verified
                .type_params
                .insert(entry.item_ref, type_params.as_slice());
            verified
                .declared
                .insert(instance_id.clone(), entry.instance_hash);
        }
        (
            InstanceEvidenceKind::ExplicitDictionary { def_id },
            ItemKind::Value {
                name,
                type_params,
                dicts,
                body,
                ..
            },
        ) => {
            validate_explicit_dict(
                ir_module,
                sidecar,
                def_id,
                name,
                type_params,
                dicts,
                body,
                entry,
            )?;
            verified
                .explicit_dicts
                .insert(def_id.clone(), entry.instance_hash);
        }
        _ => {
            return Err(SidecarError::ContradictoryFact {
                kind: "instance_evidence",
                detail: "Program item kind disagrees with InstanceEvidenceKind".into(),
            });
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn validate_declared_instance(
    sidecar: &SemanticSidecar,
    origins: &BTreeMap<String, String>,
    instance_shapes: &BTreeMap<InstanceId, InstanceContractShape>,
    info: &InstanceInfo,
    methods: &[(String, Expr)],
    instance_id: &InstanceId,
    type_params: &[String],
    decoded: &CanonicalInstance,
) -> Result<(), SidecarError> {
    let expected_id = InstanceId::from_provenance(&info.module, &info.name, &sidecar.provenance)?;
    if &expected_id != instance_id {
        return Err(SidecarError::DanglingInstanceId(Box::new(
            instance_id.clone(),
        )));
    }
    let expected_class = def_id_from_provenance(
        &info.class.0,
        &info.class.1,
        Namespace::Type,
        Decl::Class,
        &sidecar.provenance,
    )?;
    let InstanceIdentity::Declared {
        instance,
        class,
        type_args,
    } = decoded.identity()
    else {
        return Err(SidecarError::ContradictoryFact {
            kind: "instance_identity",
            detail: "expected Declared identity for ItemKind::Instance".into(),
        });
    };
    if instance != instance_id || class != &expected_class {
        return Err(SidecarError::ContradictoryFact {
            kind: "instance_identity",
            detail: format!("instance `{}` identity disagrees with Program", info.name),
        });
    }
    if let Some((expected_vars, expected_head_args)) = instance_shapes.get(instance_id)
        && (type_params.len() != *expected_vars || type_args != expected_head_args)
    {
        return Err(SidecarError::ContradictoryFact {
            kind: "instance_head",
            detail: format!(
                "instance `{}` head type args disagree with contracts projection",
                info.name
            ),
        });
    }
    verify_declared_instance_methods(info, methods, type_params, decoded, origins)?;
    verify_declared_instance_slots(info, type_params, decoded, &sidecar.provenance)
}

#[allow(clippy::too_many_arguments)]
fn validate_explicit_dict(
    ir_module: &Module,
    sidecar: &SemanticSidecar,
    def_id: &DefId,
    name: &str,
    type_params: &[String],
    dicts: &[String],
    body: &Expr,
    entry: &InstanceEvidenceEntry,
) -> Result<(), SidecarError> {
    let mod_id = sidecar
        .provenance
        .get(&ir_module.name)
        .ok_or_else(|| SidecarError::DanglingDefId(Box::new(def_id.clone())))?;
    if !def_id_matches_module(def_id, mod_id)
        || def_id.entity().namespace != Namespace::Value
        || def_id.entity().name != name
    {
        return Err(SidecarError::DanglingDefId(Box::new(def_id.clone())));
    }
    if !is_explicit_dictionary_expr(body) {
        return Err(SidecarError::ContradictoryFact {
            kind: "explicit_dictionary",
            detail: format!("item `{name}` is not an explicit dictionary expression"),
        });
    }
    let empty_supers = BTreeMap::new();
    let expected = canonical_explicit_dictionary(
        &ExplicitDictionaryInput {
            def_id: Some(def_id.clone()),
            class: None,
            type_args: &[],
            type_params,
            dicts,
            body,
            resolved_supers: &empty_supers,
        },
        &sidecar.provenance,
    )?;
    if expected.hash() != entry.instance_hash || expected.bytes() != entry.instance_bytes {
        return Err(SidecarError::ContradictoryFact {
            kind: "instance_hash",
            detail: format!("recomputed explicit dictionary `{name}` disagrees with sidecar"),
        });
    }
    Ok(())
}

fn verify_declared_instance_methods(
    info: &InstanceInfo,
    methods: &[(String, Expr)],
    type_params: &[String],
    decoded: &CanonicalInstance,
    origins: &BTreeMap<String, String>,
) -> Result<(), SidecarError> {
    if decoded.context_arity() != info.context.len() as u64 {
        return Err(SidecarError::ContradictoryFact {
            kind: "instance_context_arity",
            detail: format!("instance `{}` context arity mismatch", info.name),
        });
    }
    if decoded.methods().len() != methods.len() {
        return Err(SidecarError::ContradictoryFact {
            kind: "instance_methods",
            detail: format!("instance `{}` method count mismatch", info.name),
        });
    }
    for (method_name, method_body) in methods {
        let expected = canonical_scoped_body(
            type_params,
            &info.context,
            method_body.ty.as_ref(),
            method_body,
            origins,
        )
        .ok_or_else(|| SidecarError::ContradictoryFact {
            kind: "instance_method_body",
            detail: format!("cannot canonicalize method `{}.{method_name}`", info.name),
        })?;
        if decoded.method(method_name) != Some(expected.hash()) {
            return Err(SidecarError::ContradictoryFact {
                kind: "instance_method_body",
                detail: format!("method `{}.{method_name}` BodyHash mismatch", info.name),
            });
        }
    }
    Ok(())
}

fn verify_declared_instance_slots(
    info: &InstanceInfo,
    type_params: &[String],
    decoded: &CanonicalInstance,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<(), SidecarError> {
    let ctx_scope = EvidenceScope::new()
        .with_givens(info.context.iter().cloned())
        .with_type_vars(type_params.iter().cloned());

    if decoded.supers().len() != info.supers.len() {
        return Err(SidecarError::ContradictoryFact {
            kind: "instance_supers",
            detail: format!("instance `{}` superclass count mismatch", info.name),
        });
    }
    for (slot, dict) in &info.supers {
        let expected_ref = dict_to_ref(dict, &ctx_scope, provenance)?;
        if decoded.super_evidence(slot) != Some(&expected_ref) {
            return Err(SidecarError::ContradictoryFact {
                kind: "instance_supers",
                detail: format!("instance `{}` superclass `{slot}` mismatch", info.name),
            });
        }
    }

    if decoded.defaults().len() != info.defaults.len() {
        return Err(SidecarError::ContradictoryFact {
            kind: "instance_defaults",
            detail: format!("instance `{}` default method count mismatch", info.name),
        });
    }
    for (method, own_dicts, extra_dicts) in &info.defaults {
        let expected = DefaultMethodEvidence {
            method: method.clone(),
            own_dicts: *own_dicts as u64,
            evidence: extra_dicts
                .iter()
                .map(|d| dict_to_ref(d, &ctx_scope, provenance))
                .collect::<Result<Vec<_>, _>>()?,
        };
        if !decoded.defaults().contains(&expected) {
            return Err(SidecarError::ContradictoryFact {
                kind: "instance_defaults",
                detail: format!("instance `{}` default `{method}` mismatch", info.name),
            });
        }
    }

    let expected_derived = match &info.derived {
        Some((dicts, _)) => dicts
            .iter()
            .map(|d| dict_to_ref(d, &ctx_scope, provenance))
            .collect::<Result<Vec<_>, _>>()?,
        None => Vec::new(),
    };
    if decoded.derived_fields() != expected_derived.as_slice() {
        return Err(SidecarError::ContradictoryFact {
            kind: "instance_derived_fields",
            detail: format!("instance `{}` derived fields mismatch", info.name),
        });
    }

    let expected_enum = match &info.enumerates {
        Some(enum_name) => Some(def_id_from_provenance(
            &info.module,
            enum_name,
            Namespace::Type,
            Decl::Adt,
            provenance,
        )?),
        None => None,
    };
    if decoded.enumerates() != expected_enum.as_ref() {
        return Err(SidecarError::ContradictoryFact {
            kind: "instance_enumerates",
            detail: format!("instance `{}` enumerates target mismatch", info.name),
        });
    }
    Ok(())
}

fn dict_to_ref(
    dict: &Dict,
    scope: &EvidenceScope,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<EvidenceRef, SidecarError> {
    let canonical = canonical_dict_evidence(dict, scope, provenance)?;
    Ok(match canonical.dynamic_ref() {
        Some(dyn_ref) => EvidenceRef::Dynamic(dyn_ref),
        None => EvidenceRef::Declaration(canonical.hash()),
    })
}
