//! Strict cross-validation entry point and Projection 3 (bodies & metadata) checks.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{Expr, ItemKind, Module, Program};

use super::build_evidence::synthesize_item_def_id;
use super::error::SidecarError;
use super::model::{BodiesProjection, MetadataProjection};
use super::scope::{def_id_matches_module, expr_path_exists, resolve_item};
use super::validate_contracts::validate_contracts;
use super::validate_evidence::validate_evidence;
use super::{SIDECAR_PROTOCOL, SIDECAR_SCHEMA, SemanticSidecar};
use crate::iface::{Decl, Namespace};
use crate::ir::identity::body::{canonical_scoped_body, collect_pat_binders};
use crate::ir::identity::closed::ValueId;
use crate::ir::identity::evidence::origins_from_provenance;
use crate::ir::identity::logical::{DefId, ModuleIdentity};

/// Strictly cross-validates `sidecar` against `program`.
///
/// Rejects:
/// - unsupported or mixed protocol / schema / IR versions;
/// - dangling module, item, type-declaration, expression-node, metadata-path, `DefId`, or
///   `InstanceId` references not present in `program`;
/// - non-canonical ordering or duplicate entries;
/// - contradictory derived facts (`BodyHash`, `BodyEntry.references`, `InterfaceHash`,
///   `TypeHash`, `type_def_hash`, `EvidenceHash`, `EvidenceMode`, `InstanceHash`, `ArtifactHash`).
///
/// # Errors
///
/// Returns the first [`SidecarError`] encountered during validation.
pub fn validate_sidecar(program: &Program, sidecar: &SemanticSidecar) -> Result<(), SidecarError> {
    validate_versions(program, sidecar)?;
    validate_provenance(sidecar)?;
    let origins = origins_from_provenance(&sidecar.provenance)?;

    let validated_contracts = validate_contracts(program, sidecar, &sidecar.contracts)?;
    validate_evidence(
        program,
        sidecar,
        &origins,
        &validated_contracts.instance_shapes,
        &sidecar.evidence,
    )?;
    validate_bodies(program, sidecar, &origins, &sidecar.bodies)?;
    validate_metadata(
        program,
        sidecar,
        &validated_contracts.defs_by_module,
        &sidecar.metadata,
    )?;
    Ok(())
}

fn validate_versions(program: &Program, sidecar: &SemanticSidecar) -> Result<(), SidecarError> {
    if sidecar.protocol != SIDECAR_PROTOCOL {
        return Err(SidecarError::UnsupportedProtocol {
            expected: SIDECAR_PROTOCOL,
            found: sidecar.protocol,
        });
    }
    for (section, found) in [
        ("sidecar", sidecar.schema),
        ("contracts", sidecar.contracts.schema),
        ("evidence", sidecar.evidence.schema),
        ("bodies", sidecar.bodies.schema),
        ("metadata", sidecar.metadata.schema),
    ] {
        if found != SIDECAR_SCHEMA {
            return Err(SidecarError::MixedSchema {
                section,
                expected: SIDECAR_SCHEMA,
                found,
            });
        }
    }
    if sidecar.ir_version != program.ir_version {
        return Err(SidecarError::IrVersionMismatch {
            program: program.ir_version.clone(),
            sidecar: sidecar.ir_version.clone(),
        });
    }
    Ok(())
}

fn validate_provenance(sidecar: &SemanticSidecar) -> Result<(), SidecarError> {
    for (name, identity) in &sidecar.provenance {
        if !identity.is_resolved() {
            return Err(SidecarError::ContradictoryFact {
                kind: "provenance",
                detail: format!("unresolved module identity for `{name}`"),
            });
        }
        let expected_name = match identity {
            ModuleIdentity::Source(id) => id.name.as_str(),
            ModuleIdentity::Application { site, .. } => site.name.as_str(),
        };
        if expected_name != name {
            return Err(SidecarError::ContradictoryFact {
                kind: "provenance",
                detail: format!(
                    "provenance key `{name}` disagrees with identity `{expected_name}`"
                ),
            });
        }
    }
    Ok(())
}

fn validate_bodies(
    program: &Program,
    sidecar: &SemanticSidecar,
    origins: &BTreeMap<String, String>,
    bodies: &BodiesProjection,
) -> Result<(), SidecarError> {
    check_order(&bodies.items, "bodies.items", |a, b| {
        a.item_ref.cmp(&b.item_ref)
    })?;
    for entry in &bodies.items {
        check_order(&entry.references, "bodies.references", Ord::cmp)?;
        let (ir_module, item) = resolve_item(program, entry.item_ref)?;
        let ItemKind::Value {
            name,
            type_params,
            dicts,
            ty,
            body,
            ..
        } = &item.kind
        else {
            return Err(SidecarError::ContradictoryFact {
                kind: "body_item_kind",
                detail: "BodyEntry references a non-Value IR item".into(),
            });
        };
        let mod_id = sidecar
            .provenance
            .get(&ir_module.name)
            .ok_or_else(|| SidecarError::DanglingDefId(Box::new(entry.def_id.clone())))?;
        if !def_id_matches_module(&entry.def_id, mod_id)
            || entry.def_id.entity().namespace != Namespace::Value
            || entry.def_id.entity().name != *name
        {
            return Err(SidecarError::DanglingDefId(Box::new(entry.def_id.clone())));
        }
        let expected_value_id = ValueId::new(origins, &ir_module.name, name).ok_or_else(|| {
            SidecarError::DanglingModuleRef {
                module_index: entry.item_ref.module_index,
                module_name: ir_module.name.clone(),
            }
        })?;
        if entry.value_id != expected_value_id {
            return Err(SidecarError::ContradictoryFact {
                kind: "value_id",
                detail: format!(
                    "BodyEntry ValueId disagrees with `{}.{name}`",
                    ir_module.name
                ),
            });
        }
        let expected = canonical_scoped_body(type_params, dicts, ty.as_ref(), body, origins)
            .ok_or_else(|| SidecarError::ContradictoryFact {
                kind: "body_hash",
                detail: format!("cannot recompute canonical body for `{name}`"),
            })?;
        if expected.hash() != entry.body_hash {
            return Err(SidecarError::ContradictoryFact {
                kind: "body_hash",
                detail: format!("recomputed BodyHash for `{name}` disagrees with sidecar"),
            });
        }
        let expected_refs: Vec<ValueId> = expected.references.into_iter().collect();
        if expected_refs != entry.references {
            return Err(SidecarError::ContradictoryFact {
                kind: "body_references",
                detail: format!("recomputed references for `{name}` disagree with sidecar"),
            });
        }
    }
    Ok(())
}

fn validate_metadata(
    program: &Program,
    sidecar: &SemanticSidecar,
    contract_defs_by_module: &BTreeMap<u32, BTreeSet<DefId>>,
    metadata: &MetadataProjection,
) -> Result<(), SidecarError> {
    check_order(&metadata.modules, "metadata.modules", |a, b| {
        a.module_index.cmp(&b.module_index)
    })?;
    for entry in &metadata.modules {
        let ir_module = program
            .modules
            .get(entry.module_index as usize)
            .ok_or_else(|| SidecarError::DanglingModuleRef {
                module_index: entry.module_index,
                module_name: entry.module_name.clone(),
            })?;
        if ir_module.name != entry.module_name {
            return Err(SidecarError::DanglingModuleRef {
                module_index: entry.module_index,
                module_name: entry.module_name.clone(),
            });
        }
        let mod_id = sidecar.provenance.get(&entry.module_name).ok_or_else(|| {
            SidecarError::DanglingModuleRef {
                module_index: entry.module_index,
                module_name: entry.module_name.clone(),
            }
        })?;
        let expected_hash = entry.metadata.artifact_hash()?;
        if expected_hash != entry.artifact_hash {
            return Err(SidecarError::ContradictoryFact {
                kind: "metadata_artifact_hash",
                detail: format!(
                    "SourceMetadata ArtifactHash mismatch for module `{}`",
                    entry.module_name
                ),
            });
        }

        let mut valid_defs = contract_defs_by_module
            .get(&entry.module_index)
            .cloned()
            .unwrap_or_default();
        collect_item_def_ids(ir_module, mod_id, &mut valid_defs)?;

        for def_id in entry
            .metadata
            .decl_spans
            .keys()
            .chain(entry.metadata.docs.keys())
        {
            if !def_id_matches_module(def_id, mod_id) || !valid_defs.contains(def_id) {
                return Err(SidecarError::DanglingDefId(Box::new(def_id.clone())));
            }
        }
        for node_path in entry.metadata.node_spans.keys() {
            if !def_id_matches_module(&node_path.owner, mod_id) {
                return Err(SidecarError::DanglingDefId(Box::new(
                    node_path.owner.clone(),
                )));
            }
            let Some(root_expr) = find_metadata_root_expr(ir_module, &node_path.owner) else {
                return Err(SidecarError::DanglingNodePath(Box::new(node_path.clone())));
            };
            if !expr_path_exists(root_expr, &node_path.steps) {
                return Err(SidecarError::DanglingNodePath(Box::new(node_path.clone())));
            }
        }
    }
    Ok(())
}

fn collect_item_def_ids(
    ir_module: &Module,
    mod_id: &ModuleIdentity,
    out: &mut BTreeSet<DefId>,
) -> Result<(), SidecarError> {
    for item in &ir_module.items {
        match &item.kind {
            ItemKind::Value { name, .. } => {
                out.insert(synthesize_item_def_id(
                    mod_id,
                    Namespace::Value,
                    name,
                    Decl::Let,
                )?);
            }
            ItemKind::Foreign(f) => {
                out.insert(synthesize_item_def_id(
                    mod_id,
                    Namespace::Value,
                    &f.name,
                    Decl::Foreign,
                )?);
            }
            ItemKind::Service { name, .. } => {
                out.insert(synthesize_item_def_id(
                    mod_id,
                    Namespace::Type,
                    name,
                    Decl::Service,
                )?);
            }
            ItemKind::Constructor(c) => {
                out.insert(synthesize_item_def_id(
                    mod_id,
                    Namespace::Constructor,
                    &c.name,
                    Decl::Constructor,
                )?);
            }
            ItemKind::Destructure { pattern, .. } => {
                if let Some(binders) = collect_pat_binders(pattern) {
                    for name in binders {
                        out.insert(synthesize_item_def_id(
                            mod_id,
                            Namespace::Value,
                            &name,
                            Decl::Let,
                        )?);
                    }
                }
            }
            ItemKind::Instance { .. } => {}
        }
    }
    Ok(())
}

fn find_metadata_root_expr<'a>(ir_module: &'a Module, owner: &DefId) -> Option<&'a Expr> {
    let name = owner.entity().name.as_str();
    ir_module.items.iter().find_map(|item| match &item.kind {
        ItemKind::Value { name: n, body, .. }
            if owner.entity().namespace == Namespace::Value && n == name =>
        {
            Some(body)
        }
        ItemKind::Foreign(f)
            if owner.entity().namespace == Namespace::Value
                && owner.declaration() == Decl::Foreign
                && f.name == name =>
        {
            f.catch.as_ref()
        }
        _ => None,
    })
}

pub(super) fn check_order<T>(
    items: &[T],
    field: &'static str,
    cmp: impl Fn(&T, &T) -> Ordering,
) -> Result<(), SidecarError> {
    for pair in items.windows(2) {
        if cmp(&pair[0], &pair[1]) != Ordering::Less {
            return Err(SidecarError::NonCanonicalOrder(field));
        }
    }
    Ok(())
}
