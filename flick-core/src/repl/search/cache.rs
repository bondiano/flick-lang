//! Per-interface-hash cache and interface extraction for [`super::SearchIndex`].

use std::collections::{BTreeMap, BTreeSet};
use std::hash::{Hash, Hasher};
use std::mem;

use crate::iface::{Decl, Entity, Interface, Namespace};
use crate::types::{Effects, Elem, Form, Instance, Row, Type};

use super::constraints::ClassEnv;
use super::matcher::decompose_signature;
use super::{IndexedEntry, InterfaceSource, ModuleOrigin, SearchIndex, tie_break};
use crate::repl::let_bang::is_internal_binding;

/// Per-interface-hash cache for [`SearchIndex`], invalidating automatically
/// whenever any interface's hash changes or on explicit [`SearchCache::clear`].
#[derive(Debug, Default)]
pub struct SearchCache {
    per_interface: BTreeMap<(String, ModuleOrigin), CachedInterface>,
    combined_hash: Option<u64>,
    merged: SearchIndex,
}

#[derive(Debug, Clone)]
struct CachedInterface {
    hash: u64,
    entries: Vec<IndexedEntry>,
    known_types: Vec<String>,
    instances: Vec<Instance>,
    supers: Vec<(String, Vec<String>, Vec<Type>)>,
}

impl SearchCache {
    /// Clears all cached interface entries and the merged index (e.g. on `:reload`).
    pub fn clear(&mut self) {
        self.per_interface.clear();
        self.combined_hash = None;
        self.merged = SearchIndex::default();
    }

    /// Returns a cached [`SearchIndex`] when all interface hashes match, or
    /// rebuilds only the changed interfaces and merges a fresh index.
    pub fn get_or_build<'a>(
        &mut self,
        sources: impl IntoIterator<Item = InterfaceSource<'a>>,
    ) -> &SearchIndex {
        let mut active_keys: Vec<(String, ModuleOrigin)> = Vec::new();
        let mut combined = FnvHasher::default();

        for src in sources {
            if src.interface.private {
                continue;
            }
            let hash = interface_search_hash(src.interface);
            let key = (src.interface.module.clone(), src.origin);
            key.hash(&mut combined);
            hash.hash(&mut combined);

            let needs_update = self
                .per_interface
                .get(&key)
                .is_none_or(|cached| cached.hash != hash);
            if needs_update {
                let extracted = extract_interface(src.interface, src.origin, hash);
                self.per_interface.insert(key.clone(), extracted);
            }
            active_keys.push(key);
        }

        let total_hash = combined.finish();
        if self.combined_hash == Some(total_hash) {
            return &self.merged;
        }

        // Merge active cached interfaces, deduplicating re-exported canonical
        // entities (keeping the most visible module) and shadowing older session
        // bindings by newer phrases.
        let mut by_entity: BTreeMap<Entity, IndexedEntry> = BTreeMap::new();
        let mut session_by_name: BTreeMap<(Namespace, String), IndexedEntry> = BTreeMap::new();
        let mut known_types = BTreeSet::new();
        let mut seen_instances: BTreeSet<(String, String)> = BTreeSet::new();
        let mut class_env = ClassEnv::default();

        for key in &active_keys {
            let Some(cached) = self.per_interface.get(key) else {
                continue;
            };
            known_types.extend(cached.known_types.iter().cloned());
            for (class_name, params, supers) in &cached.supers {
                let list = class_env.supers.entry(class_name.clone()).or_default();
                let item = (params.clone(), supers.clone());
                if !list.contains(&item) {
                    list.push(item);
                }
            }
            for inst in &cached.instances {
                if seen_instances.insert((inst.module.clone(), inst.name.clone())) {
                    class_env.instances.push(inst.clone());
                }
            }
            for entry in &cached.entries {
                if let ModuleOrigin::Session { phrase } = entry.origin {
                    let s_key = (entry.entity.namespace, entry.name.clone());
                    let replace = session_by_name.get(&s_key).is_none_or(|prev| {
                        matches!(prev.origin, ModuleOrigin::Session { phrase: old } if phrase >= old)
                    });
                    if replace {
                        session_by_name.insert(s_key, entry.clone());
                    }
                    continue;
                }
                match by_entity.get(&entry.entity) {
                    Some(prev) if tie_break(prev) <= tie_break(entry) => {}
                    _ => {
                        by_entity.insert(entry.entity.clone(), entry.clone());
                    }
                }
            }
        }

        let mut entries: Vec<IndexedEntry> = by_entity.into_values().collect();
        entries.extend(session_by_name.into_values());

        self.merged = SearchIndex {
            entries,
            known_types,
            class_env,
        };
        self.combined_hash = Some(total_hash);
        &self.merged
    }
}

fn extract_interface(iface: &Interface, origin: ModuleOrigin, hash: u64) -> CachedInterface {
    let mut entries = Vec::new();
    let mut known_types = Vec::new();
    let mut supers = Vec::new();
    let is_session = matches!(origin, ModuleOrigin::Session { .. });

    for export in &iface.exports {
        if is_internal_binding(&export.entity.name) {
            continue;
        }
        if is_session && export.entity.name == "it" {
            continue;
        }
        match export.entity.namespace {
            Namespace::Type => {
                known_types.push(export.entity.name.clone());
                known_types.push(format!("{}.{}", iface.module, export.entity.name));
                if let Some(def) = &export.definition {
                    match &def.form {
                        Form::Class {
                            params,
                            supers: class_supers,
                            ..
                        } if !class_supers.is_empty() => {
                            supers.push((
                                export.entity.name.clone(),
                                params.clone(),
                                class_supers.clone(),
                            ));
                        }
                        Form::Service { operations, .. }
                            if export.entity.module == iface.module =>
                        {
                            let service_elem =
                                Elem::Named(format!("{}.{}", iface.module, export.entity.name));
                            let service_ty = Type::con(&iface.module, &export.entity.name);
                            for op in operations {
                                let op_ty =
                                    attach_service_effect(&op.ty, &service_elem, &service_ty);
                                let op_name = format!("{}.{}", export.entity.name, op.name);
                                let qualified = if is_session || export.entity.name == iface.module
                                {
                                    op_name.clone()
                                } else {
                                    format!("{}.{op_name}", iface.module)
                                };
                                entries.push(IndexedEntry {
                                    entity: Entity {
                                        module: iface.module.clone(),
                                        namespace: Namespace::Value,
                                        name: op_name.clone(),
                                    },
                                    module: iface.module.clone(),
                                    name_lower: op_name.to_ascii_lowercase(),
                                    qualified_lower: qualified.to_ascii_lowercase(),
                                    name: op_name,
                                    qualified,
                                    decomposed: decompose_signature(&op_ty),
                                    scheme: op_ty,
                                    origin,
                                });
                            }
                        }
                        _ => {}
                    }
                }
            }
            Namespace::Value | Namespace::Constructor => {
                if export.decl == Decl::Blocked {
                    continue;
                }
                let Some(scheme) = &export.scheme else {
                    continue;
                };
                let name = export.entity.name.clone();
                let qualified =
                    if matches!(origin, ModuleOrigin::Prelude | ModuleOrigin::Session { .. }) {
                        name.clone()
                    } else {
                        format!("{}.{name}", iface.module)
                    };
                entries.push(IndexedEntry {
                    entity: export.entity.clone(),
                    module: iface.module.clone(),
                    name_lower: name.to_ascii_lowercase(),
                    qualified_lower: qualified.to_ascii_lowercase(),
                    name,
                    qualified,
                    decomposed: decompose_signature(scheme),
                    scheme: scheme.clone(),
                    origin,
                });
            }
        }
    }

    CachedInterface {
        hash,
        entries,
        known_types,
        instances: iface.instances.clone(),
        supers,
    }
}

fn attach_service_effect(op_ty: &Type, service_elem: &Elem, service_ty: &Type) -> Type {
    match op_ty {
        Type::Forall {
            vars,
            constraints,
            body,
        } => Type::Forall {
            vars: vars.clone(),
            constraints: constraints.clone(),
            body: Box::new(attach_service_effect(body, service_elem, service_ty)),
        },
        Type::Fun {
            param,
            effects,
            result,
        } => {
            let eff = match effects {
                Some(existing) => {
                    let services = Type::Union(
                        Box::new(Type::Row(Row::closed(vec![(
                            service_elem.clone(),
                            service_ty.clone(),
                        )]))),
                        Box::new(existing.services.clone()),
                    );
                    Effects::new(services, existing.errors.clone())
                }
                None => Effects::new(
                    Type::Row(Row::closed(vec![(
                        service_elem.clone(),
                        service_ty.clone(),
                    )])),
                    Type::empty_row(),
                ),
            };
            Type::Fun {
                param: param.clone(),
                effects: Some(Box::new(eff)),
                result: result.clone(),
            }
        }
        other => other.clone(),
    }
}

/// Fast deterministic content hash over the search-relevant fields of an [`Interface`].
pub(super) fn interface_search_hash(iface: &Interface) -> u64 {
    let mut h = FnvHasher::default();
    iface.module.hash(&mut h);
    iface.private.hash(&mut h);
    iface.exports.len().hash(&mut h);
    for exp in &iface.exports {
        exp.entity.hash(&mut h);
        mem::discriminant(&exp.decl).hash(&mut h);
        exp.scheme.hash(&mut h);
        if let Some(def) = &exp.definition {
            match &def.form {
                Form::Class { params, supers, .. } => {
                    1u8.hash(&mut h);
                    params.hash(&mut h);
                    supers.hash(&mut h);
                }
                Form::Service {
                    operations, effect, ..
                } => {
                    2u8.hash(&mut h);
                    effect.hash(&mut h);
                    for op in operations {
                        op.name.hash(&mut h);
                        op.ty.hash(&mut h);
                    }
                }
                _ => 0u8.hash(&mut h),
            }
        }
    }
    iface.instances.len().hash(&mut h);
    for inst in &iface.instances {
        inst.module.hash(&mut h);
        inst.name.hash(&mut h);
        inst.head.hash(&mut h);
        inst.context.hash(&mut h);
    }
    h.finish()
}

struct FnvHasher(u64);

impl Default for FnvHasher {
    fn default() -> Self {
        Self(0xcbf2_9ce4_8422_2325)
    }
}

impl Hasher for FnvHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0 ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
        }
    }
}
