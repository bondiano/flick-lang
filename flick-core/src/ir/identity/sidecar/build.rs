//! Layer-3 [`SemanticSidecar`](super::SemanticSidecar) builder orchestration.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::Program;

use super::build_contracts::{ModuleItemTables, build_module_contracts};
use super::build_evidence::{collect_module_bodies_and_instances, collect_module_evidence_sites};
use super::error::SidecarError;
use super::model::{
    BodiesProjection, BodyEntry, ContractsProjection, EvidenceProjection, EvidenceSite,
    InstanceEvidenceEntry, MetadataProjection, ModuleContracts, ModuleMetadataEntry,
    SidecarModuleInput,
};
use super::refs::collect_program_referenced_modules;
use super::{SIDECAR_PROTOCOL, SIDECAR_SCHEMA, SemanticSidecar};
use crate::ir::identity::address::InstanceHash;
use crate::ir::identity::evidence::{InstanceId, origins_from_provenance};
use crate::ir::identity::logical::{DefId, ModuleIdentity};

struct ModuleIndexEntry {
    module_index: u32,
    tables: ModuleItemTables,
}

/// Builds a validated v1 [`SemanticSidecar`] linked to an untouched [`Program`].
///
/// Each entry in `modules` supplies the checked `interface`, `declarations`, and optional
/// separately keyed `SourceMetadata` for `program.modules[module_index]`. `provenance` must
/// cover every module in `program` and every module referenced by its items, types, or contracts.
///
/// # Errors
///
/// Returns [`SidecarError`] if a `module_index` is out of bounds, provenance is missing or
/// unresolved, or any checked contract, evidence tree, or metadata object is non-canonical.
pub fn build_sidecar(
    program: &Program,
    modules: &[SidecarModuleInput<'_>],
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<SemanticSidecar, SidecarError> {
    let origins = origins_from_provenance(provenance)?;
    let mut referenced_modules = BTreeSet::new();
    collect_program_referenced_modules(program, &mut referenced_modules);

    let ordered = sort_module_inputs(modules)?;
    let mut module_contracts = Vec::with_capacity(ordered.len());
    let mut instance_evidence = Vec::new();
    let mut body_entries = Vec::new();
    let mut metadata_entries = Vec::new();
    let mut known_instances: BTreeMap<InstanceId, InstanceHash> = BTreeMap::new();
    let mut known_explicit_dicts: BTreeMap<DefId, InstanceHash> = BTreeMap::new();
    let mut per_module: Vec<ModuleIndexEntry> = Vec::with_capacity(ordered.len());

    for input in &ordered {
        let ir_module = program
            .modules
            .get(input.module_index as usize)
            .filter(|m| m.name == input.interface.module)
            .ok_or_else(|| SidecarError::DanglingModuleRef {
                module_index: input.module_index,
                module_name: input.interface.module.clone(),
            })?;
        let module_identity = provenance
            .get(&ir_module.name)
            .ok_or_else(|| SidecarError::DanglingModuleRef {
                module_index: input.module_index,
                module_name: ir_module.name.clone(),
            })?
            .clone();
        referenced_modules.insert(ir_module.name.clone());

        let (mc, tables) = build_module_contracts(
            input.module_index,
            ir_module,
            &module_identity,
            input.interface,
            input.declarations,
            provenance,
            &mut referenced_modules,
        )?;
        module_contracts.push(mc);

        collect_module_bodies_and_instances(
            input.module_index,
            ir_module,
            &module_identity,
            input.declarations,
            &tables.item_defs,
            &tables.instance_type_params,
            provenance,
            &origins,
            &mut body_entries,
            &mut instance_evidence,
            &mut known_instances,
            &mut known_explicit_dicts,
        )?;

        if let Some(meta) = &input.metadata {
            metadata_entries.push(ModuleMetadataEntry {
                module_index: input.module_index,
                module_name: ir_module.name.clone(),
                artifact_hash: meta.artifact_hash()?,
                metadata: meta.clone(),
            });
        }

        per_module.push(ModuleIndexEntry {
            module_index: input.module_index,
            tables,
        });
    }

    let mut evidence_sites = Vec::new();
    for entry in &per_module {
        let ir_module = &program.modules[entry.module_index as usize];
        collect_module_evidence_sites(
            entry.module_index,
            ir_module,
            &entry.tables.item_defs,
            &entry.tables.instance_type_params,
            provenance,
            &known_instances,
            &known_explicit_dicts,
            &mut evidence_sites,
        )?;
    }

    Ok(assemble_sidecar(
        program.ir_version.clone(),
        provenance,
        &mut referenced_modules,
        module_contracts,
        instance_evidence,
        evidence_sites,
        body_entries,
        metadata_entries,
    ))
}

#[allow(clippy::too_many_arguments)]
fn assemble_sidecar(
    ir_version: String,
    provenance: &BTreeMap<String, ModuleIdentity>,
    referenced_modules: &mut BTreeSet<String>,
    module_contracts: Vec<ModuleContracts>,
    mut instance_evidence: Vec<InstanceEvidenceEntry>,
    mut evidence_sites: Vec<EvidenceSite>,
    mut body_entries: Vec<BodyEntry>,
    mut metadata_entries: Vec<ModuleMetadataEntry>,
) -> SemanticSidecar {
    instance_evidence.sort_by_key(|entry| entry.item_ref);
    evidence_sites.sort_by(|a, b| {
        a.node
            .cmp(&b.node)
            .then_with(|| a.kind.cmp(&b.kind))
            .then_with(|| a.dict_index.cmp(&b.dict_index))
    });
    body_entries.sort_by_key(|entry| entry.item_ref);
    metadata_entries.sort_by_key(|entry| entry.module_index);

    let minimal_provenance = prune_provenance(provenance, &body_entries, referenced_modules);
    SemanticSidecar {
        protocol: SIDECAR_PROTOCOL,
        schema: SIDECAR_SCHEMA,
        ir_version,
        provenance: minimal_provenance,
        contracts: ContractsProjection {
            schema: SIDECAR_SCHEMA,
            modules: module_contracts,
        },
        evidence: EvidenceProjection {
            schema: SIDECAR_SCHEMA,
            instances: instance_evidence,
            sites: evidence_sites,
        },
        bodies: BodiesProjection {
            schema: SIDECAR_SCHEMA,
            items: body_entries,
        },
        metadata: MetadataProjection {
            schema: SIDECAR_SCHEMA,
            modules: metadata_entries,
        },
    }
}

fn sort_module_inputs<'a>(
    modules: &'a [SidecarModuleInput<'a>],
) -> Result<Vec<&'a SidecarModuleInput<'a>>, SidecarError> {
    let mut ordered: Vec<&SidecarModuleInput<'_>> = modules.iter().collect();
    ordered.sort_by_key(|m| m.module_index);
    for pair in ordered.windows(2) {
        if pair[0].module_index == pair[1].module_index {
            return Err(SidecarError::NonCanonicalOrder("sidecar.modules"));
        }
    }
    Ok(ordered)
}

fn prune_provenance(
    provenance: &BTreeMap<String, ModuleIdentity>,
    body_entries: &[BodyEntry],
    referenced_modules: &mut BTreeSet<String>,
) -> BTreeMap<String, ModuleIdentity> {
    for entry in body_entries {
        referenced_modules.insert(entry.value_id.module.clone());
        for dep in &entry.references {
            referenced_modules.insert(dep.module.clone());
        }
    }
    provenance
        .iter()
        .filter(|(name, _)| referenced_modules.contains(*name))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect()
}
