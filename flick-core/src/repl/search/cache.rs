//! Per-interface-hash cache and interface extraction for [`super::SearchIndex`].

use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::mem;
use std::sync::Arc;

use crate::iface::{Decl, Entity, Export, Interface, Namespace};
use crate::types::{ArrowStage, Effects, Elem, Form, Instance, Operation, Row, Type};

use super::constraints::ClassEnv;
use super::matcher::decompose_signature;
use super::{IndexedEntry, InterfaceSource, ModuleOrigin, SearchIndex, tie_break};
use crate::repl::let_bang::is_internal_binding;

/// Per-interface-hash cache for [`SearchIndex`], invalidating automatically
/// whenever any interface's hash changes or on explicit [`SearchCache::clear`].
#[derive(Debug, Default)]
pub struct SearchCache {
    per_interface: HashMap<(String, ModuleOrigin), CachedInterface>,
    combined_hash: Option<u64>,
    merged: SearchIndex,
}

#[derive(Debug, Clone)]
struct CachedInterface {
    hash: u64,
    entries: Vec<Arc<IndexedEntry>>,
    known_types: Vec<String>,
    instances: Vec<Instance>,
    supers: Vec<(String, Vec<String>, Vec<Type>)>,
}

/// Builds a [`SearchIndex`] directly from `sources` in a single pass without
/// computing per-interface hashes or populating an intermediate cache.
pub(super) fn build_index_direct<'a>(
    sources: impl IntoIterator<Item = InterfaceSource<'a>>,
) -> SearchIndex {
    let mut builder = IndexBuilder::default();
    for src in sources {
        if src.interface.private {
            continue;
        }
        builder.ingest_interface(src.interface, src.origin);
    }
    builder.finish()
}

#[derive(Default)]
struct IndexBuilder {
    by_entity: HashMap<Entity, Arc<IndexedEntry>>,
    session_by_name: HashMap<(Namespace, String), Arc<IndexedEntry>>,
    known_types: HashSet<String>,
    seen_instances: HashSet<(String, String)>,
    class_env: ClassEnv,
}

impl IndexBuilder {
    fn ingest_cached(&mut self, cached: &CachedInterface) {
        self.known_types.extend(cached.known_types.iter().cloned());
        for (class_name, params, supers) in &cached.supers {
            let list = self.class_env.supers.entry(class_name.clone()).or_default();
            let item = (params.clone(), supers.clone());
            if !list.contains(&item) {
                list.push(item);
            }
        }
        for inst in &cached.instances {
            if self
                .seen_instances
                .insert((inst.module.clone(), inst.name.clone()))
            {
                self.class_env.instances.push(inst.clone());
            }
        }
        for entry in &cached.entries {
            self.insert_entry(Arc::clone(entry));
        }
    }

    fn ingest_interface(&mut self, iface: &Interface, origin: ModuleOrigin) {
        let is_session = matches!(origin, ModuleOrigin::Session { .. });
        for inst in &iface.instances {
            if self
                .seen_instances
                .insert((inst.module.clone(), inst.name.clone()))
            {
                self.class_env.instances.push(inst.clone());
            }
        }
        for export in &iface.exports {
            if is_internal_binding(&export.entity.name) {
                continue;
            }
            if is_session && export.entity.name == "it" {
                continue;
            }
            match export.entity.namespace {
                Namespace::Type => self.ingest_type_export(iface, export, origin, is_session),
                Namespace::Value | Namespace::Constructor => {
                    if export.decl == Decl::Blocked {
                        continue;
                    }
                    let Some(scheme) = &export.scheme else {
                        continue;
                    };
                    if let ModuleOrigin::Session { phrase } = origin {
                        let s_key = (export.entity.namespace, export.entity.name.clone());
                        let replace = self.session_by_name.get(&s_key).is_none_or(|prev| {
                            matches!(prev.origin, ModuleOrigin::Session { phrase: old } if phrase >= old)
                        });
                        if !replace {
                            continue;
                        }
                        let entry = build_value_entry(iface, &export.entity, scheme, origin);
                        self.session_by_name.insert(s_key, Arc::new(entry));
                        continue;
                    }
                    let qualified = if matches!(origin, ModuleOrigin::Prelude) {
                        None
                    } else {
                        Some(format!("{}.{}", iface.module, export.entity.name))
                    };
                    let qualified_ref = qualified.as_deref().unwrap_or(&export.entity.name);
                    if let Some(prev) = self.by_entity.get(&export.entity)
                        && tie_break(prev)
                            <= tie_break_parts(
                                origin,
                                &iface.module,
                                &export.entity.name,
                                qualified_ref,
                            )
                    {
                        continue;
                    }
                    let entry = build_value_entry_with_qualified(
                        iface,
                        &export.entity,
                        scheme,
                        origin,
                        qualified,
                    );
                    self.by_entity
                        .insert(export.entity.clone(), Arc::new(entry));
                }
            }
        }
    }

    fn ingest_type_export(
        &mut self,
        iface: &Interface,
        export: &Export,
        origin: ModuleOrigin,
        is_session: bool,
    ) {
        self.known_types.insert(export.entity.name.clone());
        self.known_types
            .insert(format!("{}.{}", iface.module, export.entity.name));
        let Some(def) = &export.definition else {
            return;
        };
        match &def.form {
            Form::Class {
                params,
                supers: class_supers,
                ..
            } if !class_supers.is_empty() => {
                let list = self
                    .class_env
                    .supers
                    .entry(export.entity.name.clone())
                    .or_default();
                let item = (params.clone(), class_supers.clone());
                if !list.contains(&item) {
                    list.push(item);
                }
            }
            Form::Service { operations, .. } if export.entity.module == iface.module => {
                let service_elem = Elem::Named(format!("{}.{}", iface.module, export.entity.name));
                let service_ty = Type::con(&iface.module, &export.entity.name);
                for op in operations {
                    let entry = build_service_op_entry(
                        iface,
                        &export.entity.name,
                        op,
                        &service_elem,
                        &service_ty,
                        origin,
                        is_session,
                    );
                    self.insert_entry(Arc::new(entry));
                }
            }
            _ => {}
        }
    }

    fn insert_entry(&mut self, entry: Arc<IndexedEntry>) {
        if let ModuleOrigin::Session { phrase } = entry.origin {
            let s_key = (entry.entity.namespace, entry.name.clone());
            let replace = self.session_by_name.get(&s_key).is_none_or(|prev| {
                matches!(prev.origin, ModuleOrigin::Session { phrase: old } if phrase >= old)
            });
            if replace {
                self.session_by_name.insert(s_key, entry);
            }
            return;
        }
        match self.by_entity.get(&entry.entity) {
            Some(prev) if tie_break(prev) <= tie_break(&entry) => {}
            _ => {
                self.by_entity.insert(entry.entity.clone(), entry);
            }
        }
    }

    fn finish(self) -> SearchIndex {
        let mut entries: Vec<Arc<IndexedEntry>> =
            Vec::with_capacity(self.by_entity.len() + self.session_by_name.len());
        entries.extend(self.by_entity.into_values());
        entries.extend(self.session_by_name.into_values());
        SearchIndex {
            entries,
            known_types: self.known_types,
            class_env: self.class_env,
        }
    }
}

fn tie_break_parts<'a>(
    origin: ModuleOrigin,
    module: &str,
    name: &str,
    qualified: &'a str,
) -> (u8, usize, usize, &'a str) {
    let bucket = match origin {
        ModuleOrigin::Session { .. } | ModuleOrigin::Project => 0,
        ModuleOrigin::Prelude => 1,
        ModuleOrigin::Std if !module.contains('.') => 2,
        ModuleOrigin::Std | ModuleOrigin::Dependency => 3,
    };
    let mod_depth = module.matches('.').count();
    (bucket, mod_depth, name.len(), qualified)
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

        let mut builder = IndexBuilder::default();
        for key in &active_keys {
            if let Some(cached) = self.per_interface.get(key) {
                builder.ingest_cached(cached);
            }
        }

        self.merged = builder.finish();
        self.combined_hash = Some(total_hash);
        &self.merged
    }
}

fn build_service_op_entry(
    iface: &Interface,
    service_name: &str,
    op: &Operation,
    service_elem: &Elem,
    service_ty: &Type,
    origin: ModuleOrigin,
    is_session: bool,
) -> IndexedEntry {
    let op_ty = attach_service_effect(&op.ty, service_elem, service_ty);
    let op_name = format!("{service_name}.{}", op.name);
    let qualified = if is_session || service_name == iface.module {
        op_name.clone()
    } else {
        format!("{}.{op_name}", iface.module)
    };
    IndexedEntry {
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
    }
}

fn build_value_entry(
    iface: &Interface,
    entity: &Entity,
    scheme: &Type,
    origin: ModuleOrigin,
) -> IndexedEntry {
    let qualified = if matches!(origin, ModuleOrigin::Prelude | ModuleOrigin::Session { .. }) {
        None
    } else {
        Some(format!("{}.{}", iface.module, entity.name))
    };
    build_value_entry_with_qualified(iface, entity, scheme, origin, qualified)
}

fn build_value_entry_with_qualified(
    iface: &Interface,
    entity: &Entity,
    scheme: &Type,
    origin: ModuleOrigin,
    qualified: Option<String>,
) -> IndexedEntry {
    let name = entity.name.clone();
    let qualified = qualified.unwrap_or_else(|| name.clone());
    IndexedEntry {
        entity: entity.clone(),
        module: iface.module.clone(),
        name_lower: name.to_ascii_lowercase(),
        qualified_lower: qualified.to_ascii_lowercase(),
        name,
        qualified,
        decomposed: decompose_signature(scheme),
        scheme: scheme.clone(),
        origin,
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
                                entries.push(Arc::new(build_service_op_entry(
                                    iface,
                                    &export.entity.name,
                                    op,
                                    &service_elem,
                                    &service_ty,
                                    origin,
                                    is_session,
                                )));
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
                entries.push(Arc::new(build_value_entry(
                    iface,
                    &export.entity,
                    scheme,
                    origin,
                )));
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
            param_name,
            param,
            effects,
            stage: _,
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
                param_name: param_name.clone(),
                param: param.clone(),
                effects: Some(Box::new(eff)),
                stage: ArrowStage::Pure,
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
