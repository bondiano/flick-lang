//! Projection 2 (dictionary evidence & instances) and Projection 3a (bodies) extraction.

use std::collections::BTreeMap;

use flick_ir::{Expr, ExprKind, ItemKind, Module};

use super::error::SidecarError;
use super::model::{
    BodyEntry, EvidenceSite, ExprRoot, InstanceEvidenceEntry, InstanceEvidenceKind, ItemRef,
    NodeRef,
};
use super::scope::walk_expr_evidence;
use crate::iface::{Decl, Entity, Interface, Namespace};
use crate::ir::identity::address::InstanceHash;
use crate::ir::identity::body::canonical_scoped_body;
use crate::ir::identity::closed::ValueId;
use crate::ir::identity::evidence::{
    CanonicalEvidenceNode, EvidenceScope, ExplicitDictionaryInput, InstanceId, InstanceItemInput,
    canonical_dict_evidence, canonical_explicit_dictionary, canonical_instance_item,
};
use crate::ir::identity::logical::{DefId, ModuleIdentity};
use crate::types::Type;

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_module_bodies_and_instances(
    module_index: u32,
    ir_module: &Module,
    module_identity: &ModuleIdentity,
    declarations: &Interface,
    item_defs: &BTreeMap<u32, DefId>,
    instance_type_params: &BTreeMap<u32, Vec<String>>,
    provenance: &BTreeMap<String, ModuleIdentity>,
    origins: &BTreeMap<String, String>,
    body_entries: &mut Vec<BodyEntry>,
    instance_evidence: &mut Vec<InstanceEvidenceEntry>,
    known_instances: &mut BTreeMap<InstanceId, InstanceHash>,
    known_explicit_dicts: &mut BTreeMap<DefId, InstanceHash>,
) -> Result<(), SidecarError> {
    let empty_supers = BTreeMap::new();
    for (idx, item) in ir_module.items.iter().enumerate() {
        let item_index = u32::try_from(idx)
            .map_err(|_| SidecarError::InvalidStructure("item index overflow"))?;
        let item_ref = ItemRef {
            module_index,
            item_index,
        };
        match &item.kind {
            ItemKind::Value {
                name,
                type_params,
                dicts,
                ty,
                body,
                ..
            } => {
                let def_id = match item_defs.get(&item_index) {
                    Some(existing) => existing.clone(),
                    None => {
                        synthesize_item_def_id(module_identity, Namespace::Value, name, Decl::Let)?
                    }
                };
                if let Some(canonical) =
                    canonical_scoped_body(type_params, dicts, ty.as_ref(), body, origins)
                {
                    let value_id =
                        ValueId::new(origins, &ir_module.name, name).ok_or_else(|| {
                            SidecarError::DanglingModuleRef {
                                module_index,
                                module_name: ir_module.name.clone(),
                            }
                        })?;
                    body_entries.push(BodyEntry {
                        item_ref,
                        def_id: def_id.clone(),
                        value_id,
                        body_hash: canonical.hash(),
                        references: canonical.references.into_iter().collect(),
                    });
                }
                if is_explicit_dictionary_expr(body) {
                    let input = ExplicitDictionaryInput {
                        def_id: Some(def_id.clone()),
                        class: None,
                        type_args: &[],
                        type_params,
                        dicts,
                        body,
                        resolved_supers: &empty_supers,
                    };
                    if let Ok(fp) = canonical_explicit_dictionary(&input, provenance) {
                        known_explicit_dicts.insert(def_id.clone(), fp.hash());
                        instance_evidence.push(InstanceEvidenceEntry {
                            item_ref,
                            kind: InstanceEvidenceKind::ExplicitDictionary { def_id },
                            instance_hash: fp.hash(),
                            instance_bytes: fp.bytes().to_vec(),
                        });
                    }
                }
            }
            ItemKind::Instance { info, methods } => {
                let type_params = instance_type_params
                    .get(&item_index)
                    .map_or(&[][..], Vec::as_slice);
                let head_type_args = declarations
                    .instances
                    .iter()
                    .find(|inst| inst.module == info.module && inst.name == info.name)
                    .map_or_default(|inst| peel_app_args(&inst.head));
                let input = InstanceItemInput {
                    info,
                    methods,
                    type_params,
                    head_type_args: &head_type_args,
                    applied_args: Vec::new(),
                    resolved_supers: &empty_supers,
                };
                let fp = canonical_instance_item(&input, provenance)?;
                let instance_id =
                    InstanceId::from_provenance(&info.module, &info.name, provenance)?;
                known_instances.insert(instance_id.clone(), fp.hash());
                instance_evidence.push(InstanceEvidenceEntry {
                    item_ref,
                    kind: InstanceEvidenceKind::Declared {
                        instance_id,
                        type_params: type_params.to_vec(),
                    },
                    instance_hash: fp.hash(),
                    instance_bytes: fp.bytes().to_vec(),
                });
            }
            _ => {}
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_module_evidence_sites(
    module_index: u32,
    ir_module: &Module,
    item_defs: &BTreeMap<u32, DefId>,
    instance_type_params: &BTreeMap<u32, Vec<String>>,
    provenance: &BTreeMap<String, ModuleIdentity>,
    known_instances: &BTreeMap<InstanceId, InstanceHash>,
    known_explicit_dicts: &BTreeMap<DefId, InstanceHash>,
    out: &mut Vec<EvidenceSite>,
) -> Result<(), SidecarError> {
    let mut steps = Vec::new();
    for (idx, item) in ir_module.items.iter().enumerate() {
        let item_index = u32::try_from(idx)
            .map_err(|_| SidecarError::InvalidStructure("item index overflow"))?;
        let item_ref = ItemRef {
            module_index,
            item_index,
        };
        let owner = item_defs.get(&item_index).cloned();
        let mut record_for_root = |root: ExprRoot, expr: &Expr, mut scope: EvidenceScope| {
            steps.clear();
            walk_expr_evidence(
                expr,
                &mut scope,
                &mut steps,
                &mut |at, kind, dict_index, dict, sc| {
                    let canonical = canonical_dict_evidence(dict, sc, provenance)?;
                    let instance_hash = resolve_site_instance_hash(
                        canonical.node(),
                        known_instances,
                        known_explicit_dicts,
                    );
                    out.push(EvidenceSite {
                        node: NodeRef {
                            item: item_ref,
                            root: root.clone(),
                            steps: at.to_vec(),
                        },
                        owner: owner.clone(),
                        kind,
                        dict_index,
                        mode: canonical.mode(),
                        evidence_hash: canonical.hash(),
                        instance_hash,
                        evidence_bytes: canonical.bytes().to_vec(),
                    });
                    Ok(())
                },
            )
        };

        match &item.kind {
            ItemKind::Value {
                type_params,
                dicts,
                body,
                ..
            } => {
                let scope = EvidenceScope::new()
                    .with_type_vars(type_params.iter().cloned())
                    .with_givens(dicts.iter().cloned());
                record_for_root(ExprRoot::Body, body, scope)?;
            }
            ItemKind::Destructure { body, .. } => {
                record_for_root(ExprRoot::Body, body, EvidenceScope::new())?;
            }
            ItemKind::Instance { info, methods } => {
                let type_params = instance_type_params
                    .get(&item_index)
                    .map_or(&[][..], Vec::as_slice);
                for (method_name, method_body) in methods {
                    let scope = EvidenceScope::new()
                        .with_type_vars(type_params.iter().cloned())
                        .with_givens(info.context.iter().cloned());
                    record_for_root(
                        ExprRoot::InstanceMethod(method_name.clone()),
                        method_body,
                        scope,
                    )?;
                }
            }
            ItemKind::Foreign(foreign) => {
                if let Some(catch) = &foreign.catch {
                    record_for_root(ExprRoot::ForeignCatch, catch, EvidenceScope::new())?;
                }
            }
            ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
        }
    }
    Ok(())
}

fn resolve_site_instance_hash(
    node: &CanonicalEvidenceNode,
    known_instances: &BTreeMap<InstanceId, InstanceHash>,
    known_explicit_dicts: &BTreeMap<DefId, InstanceHash>,
) -> Option<InstanceHash> {
    if !node.is_fully_static() {
        return None;
    }
    match node {
        CanonicalEvidenceNode::Instance { target, .. } => known_instances.get(target).copied(),
        CanonicalEvidenceNode::Value { def_id, .. } => known_explicit_dicts.get(def_id).copied(),
        _ => None,
    }
}

pub(super) fn is_explicit_dictionary_expr(mut expr: &Expr) -> bool {
    while let ExprKind::Abstract(_, inner) = &expr.kind {
        expr = inner;
    }
    matches!(expr.kind, ExprKind::Dictionary(_))
}

fn peel_app_args(mut ty: &Type) -> Vec<Type> {
    let mut args = Vec::new();
    while let Type::App { head, arg } = ty {
        args.push((**arg).clone());
        ty = head;
    }
    args.reverse();
    args
}

pub(super) fn synthesize_item_def_id(
    module_identity: &ModuleIdentity,
    namespace: Namespace,
    name: &str,
    decl: Decl,
) -> Result<DefId, SidecarError> {
    let (origin, module, application) = match module_identity {
        ModuleIdentity::Source(id) => (id.package.clone(), id.name.clone(), None),
        ModuleIdentity::Application { template, site } => (
            template.package.clone(),
            template.name.clone(),
            Some(site.clone()),
        ),
    };
    DefId::try_new(
        origin,
        Entity {
            module,
            namespace,
            name: name.to_owned(),
        },
        decl,
        application,
    )
    .ok_or(SidecarError::InvalidStructure(
        "failed to construct logical DefId for lowered IR item",
    ))
}
