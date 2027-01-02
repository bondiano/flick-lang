//! Runtime code-reference graph extraction from lowered IR modules and validated sidecars.
//!
//! Captures every runtime code dependency independently of type-inference groups and module
//! import levels: top-level `ItemKind::Value` (including self-recursion, constrained functions,
//! explicit dictionaries, and local `Stmt::Fun rec`), `ExprKind::Global`, `Dict::Value`,
//! `Dict::Instance`, and `ItemKind::Instance` (methods, superclasses, class defaults, derived
//! field dictionaries).

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{Dict, Expr, InstanceInfo, Item, ItemKind, Module, Program, default_method};

use super::free_vars::{collect_free_type_vars_for_instance, collect_free_type_vars_for_value};
#[cfg(feature = "native-project")]
use super::{ClosedCode, CodeRef};
use super::{CodeMemberId, LocalCodeDigest};
#[cfg(feature = "native-project")]
use crate::ir::identity::CanonicalBody;
use crate::ir::identity::address::{BodyHash, InstanceHash};
use crate::ir::identity::body::{canonical_instance_method_body, canonical_scoped_body};
use crate::ir::identity::evidence::{
    InstanceItemInput, canonical_instance_item, origins_from_provenance,
};
use crate::ir::identity::logical::{ModuleId, ModuleIdentity};
use crate::ir::identity::sidecar::{
    InstanceEvidenceKind, ItemRef, SemanticSidecar, SidecarError, validate_sidecar,
};

pub(super) struct LocalDef {
    pub(super) digest: LocalCodeDigest,
    pub(super) reads: BTreeSet<CodeMemberId>,
}

#[derive(Default)]
pub(super) struct ExtractedGraph {
    pub(super) defs: BTreeMap<CodeMemberId, Option<LocalDef>>,
    pub(super) duplicates: BTreeSet<CodeMemberId>,
    pub(super) local_bodies: BTreeMap<CodeMemberId, BodyHash>,
    pub(super) local_instances: BTreeMap<CodeMemberId, InstanceHash>,
}

impl ExtractedGraph {
    fn record(&mut self, id: CodeMemberId, def: Option<LocalDef>) {
        if self.duplicates.contains(&id) {
            return;
        }
        if self.defs.contains_key(&id) {
            self.defs.remove(&id);
            self.local_bodies.remove(&id);
            self.local_instances.remove(&id);
            self.duplicates.insert(id);
            return;
        }
        if let Some(ref valid) = def {
            match valid.digest {
                LocalCodeDigest::Body(hash) => {
                    self.local_bodies.insert(id.clone(), hash);
                }
                LocalCodeDigest::Instance(hash) => {
                    self.local_instances.insert(id.clone(), hash);
                }
            }
        }
        self.defs.insert(id, def);
    }
}

pub(super) fn value_member_from_provenance(
    provenance: &BTreeMap<String, ModuleIdentity>,
    module: &str,
    name: &str,
) -> Option<CodeMemberId> {
    if name.is_empty() {
        return None;
    }
    match provenance.get(module)? {
        ModuleIdentity::Source(id) if id.is_resolved() && id.name == module => {
            Some(CodeMemberId::Value {
                origin: id.package.clone(),
                module: id.name.clone(),
                name: name.to_owned(),
                application: None,
            })
        }
        ModuleIdentity::Application { template, site }
            if template.is_resolved() && site.is_resolved() && site.name == module =>
        {
            Some(CodeMemberId::Value {
                origin: template.package.clone(),
                module: template.name.clone(),
                name: name.to_owned(),
                application: Some(site.clone()),
            })
        }
        _ => None,
    }
}

pub(super) fn instance_member_from_provenance(
    provenance: &BTreeMap<String, ModuleIdentity>,
    module: &str,
    name: &str,
) -> Option<CodeMemberId> {
    if name.is_empty() {
        return None;
    }
    match provenance.get(module)? {
        ModuleIdentity::Source(id) if id.is_resolved() && id.name == module => {
            Some(CodeMemberId::Instance {
                origin: id.package.clone(),
                module: id.name.clone(),
                name: name.to_owned(),
                application: None,
            })
        }
        ModuleIdentity::Application { template, site }
            if template.is_resolved() && site.is_resolved() && site.name == module =>
        {
            Some(CodeMemberId::Instance {
                origin: template.package.clone(),
                module: template.name.clone(),
                name: name.to_owned(),
                application: Some(site.clone()),
            })
        }
        _ => None,
    }
}

fn value_member_from_origins(
    origins: &BTreeMap<String, String>,
    module: &str,
    name: &str,
) -> Option<CodeMemberId> {
    if name.is_empty() {
        return None;
    }
    let origin = origins.get(module)?;
    if origin.is_empty() || module.is_empty() {
        return None;
    }
    Some(CodeMemberId::Value {
        origin: origin.clone(),
        module: module.to_owned(),
        name: name.to_owned(),
        application: None,
    })
}

fn instance_member_from_origins(
    origins: &BTreeMap<String, String>,
    module: &str,
    name: &str,
) -> Option<CodeMemberId> {
    if name.is_empty() {
        return None;
    }
    let origin = origins.get(module)?;
    if origin.is_empty() || module.is_empty() {
        return None;
    }
    Some(CodeMemberId::Instance {
        origin: origin.clone(),
        module: module.to_owned(),
        name: name.to_owned(),
        application: None,
    })
}

/// The closed code of the values, then of the instances, that `body` names, each in the order of
/// its name. `None` when one of them has none.
#[cfg(feature = "native-project")]
pub(in crate::ir::identity) fn code_named_by(
    body: &CanonicalBody,
    provenance: &BTreeMap<String, ModuleIdentity>,
    closed: &ClosedCode,
) -> Option<Vec<CodeRef>> {
    let values = body
        .references
        .iter()
        .map(|id| value_member_from_provenance(provenance, &id.module, &id.name));
    let instances = body
        .instance_references
        .iter()
        .map(|id| instance_member_from_provenance(provenance, &id.module, &id.name));
    values.chain(instances).map(|id| closed.get(&id?)).collect()
}

struct Resolver<'a> {
    origins: &'a BTreeMap<String, String>,
    provenance: &'a BTreeMap<String, ModuleIdentity>,
    use_provenance_ids: bool,
}

impl Resolver<'_> {
    fn value_id(&self, module: &str, name: &str) -> Option<CodeMemberId> {
        if self.use_provenance_ids {
            value_member_from_provenance(self.provenance, module, name)
        } else {
            value_member_from_origins(self.origins, module, name)
        }
    }

    fn instance_id(&self, module: &str, name: &str) -> Option<CodeMemberId> {
        if self.use_provenance_ids {
            instance_member_from_provenance(self.provenance, module, name)
        } else {
            instance_member_from_origins(self.origins, module, name)
        }
    }
}

pub(super) fn extract_from_modules_with_origins<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    origins: &BTreeMap<String, String>,
) -> ExtractedGraph {
    let valid_provenance: BTreeMap<String, ModuleIdentity> = origins
        .iter()
        .filter_map(|(module, package)| {
            let id = ModuleId::try_new(package.clone(), module.clone())?;
            Some((module.clone(), ModuleIdentity::Source(id)))
        })
        .collect();
    let resolver = Resolver {
        origins,
        provenance: &valid_provenance,
        use_provenance_ids: false,
    };
    let mut graph = ExtractedGraph::default();
    for module in modules {
        for item in &module.items {
            extract_item(&module.name, item, None, &resolver, &mut graph);
        }
    }
    graph
}

pub(super) fn extract_from_modules_with_provenance(
    modules: &[Module],
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> ExtractedGraph {
    let origins: BTreeMap<String, String> = provenance
        .iter()
        .filter_map(|(module, identity)| {
            if !identity.is_resolved() {
                return None;
            }
            let package = match identity {
                ModuleIdentity::Source(id) if id.name == *module => id.package.clone(),
                ModuleIdentity::Application { site, .. } if site.name == *module => {
                    site.package.clone()
                }
                _ => return None,
            };
            Some((module.clone(), package))
        })
        .collect();
    let resolver = Resolver {
        origins: &origins,
        provenance,
        use_provenance_ids: true,
    };
    let mut graph = ExtractedGraph::default();
    for module in modules {
        for item in &module.items {
            extract_item(&module.name, item, None, &resolver, &mut graph);
        }
    }
    graph
}

pub(super) fn extract_from_program_and_sidecar(
    program: &Program,
    sidecar: &SemanticSidecar,
) -> Result<ExtractedGraph, SidecarError> {
    validate_sidecar(program, sidecar)?;
    let origins = origins_from_provenance(&sidecar.provenance)?;

    let mut sidecar_instances: BTreeMap<ItemRef, (&[String], InstanceHash)> = BTreeMap::new();
    for entry in &sidecar.evidence.instances {
        if let InstanceEvidenceKind::Declared { type_params, .. } = &entry.kind {
            sidecar_instances.insert(
                entry.item_ref,
                (type_params.as_slice(), entry.instance_hash),
            );
        }
    }

    let resolver = Resolver {
        origins: &origins,
        provenance: &sidecar.provenance,
        use_provenance_ids: true,
    };
    let mut graph = ExtractedGraph::default();
    for (m_idx, module) in program.modules.iter().enumerate() {
        if !sidecar.provenance.contains_key(&module.name) {
            continue;
        }
        let module_index = u32::try_from(m_idx)
            .map_err(|_| SidecarError::InvalidStructure("module index overflow"))?;
        for (i_idx, item) in module.items.iter().enumerate() {
            let item_index = u32::try_from(i_idx)
                .map_err(|_| SidecarError::InvalidStructure("item index overflow"))?;
            let item_ref = ItemRef {
                module_index,
                item_index,
            };
            let precomputed = sidecar_instances.get(&item_ref).copied();
            extract_item(&module.name, item, precomputed, &resolver, &mut graph);
        }
    }
    Ok(graph)
}

fn extract_item(
    module_name: &str,
    item: &Item,
    precomputed_instance: Option<(&[String], InstanceHash)>,
    resolver: &Resolver<'_>,
    graph: &mut ExtractedGraph,
) {
    match &item.kind {
        ItemKind::Value {
            name,
            type_params,
            dicts,
            dict_constraints,
            ty,
            inline: _,
            optimize: _,
            body,
        } => {
            let Some(id) = resolver.value_id(module_name, name) else {
                return;
            };
            let def = if dicts.is_empty() && !dict_constraints.is_empty() {
                None
            } else {
                let synthesized_tps;
                let effective_tps = if type_params.is_empty() && name.starts_with("$default_") {
                    synthesized_tps = collect_free_type_vars_for_value(ty.as_ref(), body);
                    synthesized_tps.as_slice()
                } else {
                    type_params.as_slice()
                };
                canonical_scoped_body(effective_tps, dicts, ty.as_ref(), body, resolver.origins)
                    .and_then(|local| {
                        let mut reads = BTreeSet::new();
                        for dep in &local.references {
                            reads.insert(resolver.value_id(&dep.module, &dep.name)?);
                        }
                        for dep in &local.instance_references {
                            reads.insert(resolver.instance_id(&dep.module, &dep.name)?);
                        }
                        Some(LocalDef {
                            digest: LocalCodeDigest::Body(local.hash()),
                            reads,
                        })
                    })
            };
            graph.record(id, def);
        }
        ItemKind::Instance { info, methods } => {
            let Some(id) = resolver.instance_id(&info.module, &info.name) else {
                return;
            };
            let def = extract_instance_def(info, methods, precomputed_instance, resolver);
            graph.record(id, def);
        }
        ItemKind::Destructure { .. }
        | ItemKind::Foreign(_)
        | ItemKind::Constructor(_)
        | ItemKind::Service { .. } => {}
    }
}

fn extract_instance_def(
    info: &InstanceInfo,
    methods: &[(String, Expr)],
    precomputed: Option<(&[String], InstanceHash)>,
    resolver: &Resolver<'_>,
) -> Option<LocalDef> {
    let owned_type_params: Vec<String>;
    let (type_params, inst_hash) = if let Some((tps, hash)) = precomputed {
        (tps, hash)
    } else {
        owned_type_params = collect_free_type_vars_for_instance(methods);
        let empty_supers = BTreeMap::new();
        let fp = canonical_instance_item(
            &InstanceItemInput {
                info,
                methods,
                type_params: &owned_type_params,
                head_type_args: &[],
                applied_args: Vec::new(),
                resolved_supers: &empty_supers,
            },
            resolver.provenance,
        )
        .ok()?;
        (owned_type_params.as_slice(), fp.hash())
    };

    let mut reads = BTreeSet::new();
    for (_, method_body) in methods {
        let local = canonical_instance_method_body(
            type_params,
            &info.context,
            method_body,
            resolver.origins,
        )?;
        for dep in &local.references {
            reads.insert(resolver.value_id(&dep.module, &dep.name)?);
        }
        for dep in &local.instance_references {
            reads.insert(resolver.instance_id(&dep.module, &dep.name)?);
        }
    }
    for (_, dict) in &info.supers {
        collect_dict_reads(dict, resolver, &mut reads)?;
    }
    for (method_name, _, extra_dicts) in &info.defaults {
        let default_name = default_method(&info.class.1, method_name);
        reads.insert(resolver.value_id(&info.class.0, &default_name)?);
        for dict in extra_dicts {
            collect_dict_reads(dict, resolver, &mut reads)?;
        }
    }
    if let Some((derived_dicts, _)) = &info.derived {
        for dict in derived_dicts {
            collect_dict_reads(dict, resolver, &mut reads)?;
        }
    }

    Some(LocalDef {
        digest: LocalCodeDigest::Instance(inst_hash),
        reads,
    })
}

fn collect_dict_reads(
    dict: &Dict,
    resolver: &Resolver<'_>,
    out: &mut BTreeSet<CodeMemberId>,
) -> Option<()> {
    match dict {
        Dict::Instance { module, name, args } => {
            out.insert(resolver.instance_id(module, name)?);
            for arg in args {
                collect_dict_reads(arg, resolver, out)?;
            }
            Some(())
        }
        Dict::Value { module, name } => {
            out.insert(resolver.value_id(module, name)?);
            Some(())
        }
        Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => {
            collect_dict_reads(dict, resolver, out)
        }
        Dict::Apply { func, args } => {
            collect_dict_reads(func, resolver, out)?;
            for arg in args {
                collect_dict_reads(arg, resolver, out)?;
            }
            Some(())
        }
        Dict::Structural { fields, .. } => {
            for field in fields {
                collect_dict_reads(field, resolver, out)?;
            }
            Some(())
        }
        Dict::Given(_)
        | Dict::Opened { .. }
        | Dict::Field(_)
        | Dict::Primitive { .. }
        | Dict::Site { .. } => Some(()),
        Dict::Error => None,
    }
}
