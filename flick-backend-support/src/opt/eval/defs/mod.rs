//! Bounded, deterministic definition table for the portable-IR evaluator.
//!
//! Snapshots own-module pure definitions and transitively preloads reachable
//! external pure definitions, superclass dictionaries, and instance methods
//! with deterministic lexicographical ordering, lazy polymorphic candidate
//! generation, and hard caps on both loaded definitions ([`MAX_EXTERNAL_DEFS`])
//! and attempted lookup probes ([`MAX_EXTERNAL_PROBES`]).

mod queues;

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, DefaultHasher};
use std::mem;

use flick_ir::{Dict, Expr, ExprKind, ItemKind, Module, OptimizeMode};

use self::queues::{PolyCursor, RefQueues, enqueue_refs, walk_dict};
use super::telemetry::BodyKey;
use super::value::Copying;
use crate::Known;
use crate::opt::{Generics, devirt};

/// Maximum number of external definitions pre-loaded into a [`DefTable`] per round.
pub(super) const MAX_EXTERNAL_DEFS: usize = 1_024;
/// Maximum number of external lookup probes (and distinct queued candidates)
/// attempted while building a [`DefTable`] per round.
pub(super) const MAX_EXTERNAL_PROBES: usize = 4_096;

#[derive(Debug)]
struct DefEntry {
    type_params: Vec<String>,
    dicts: Vec<String>,
    body: Expr,
    copying: Copying,
}

/// Immutable snapshot of pure definitions and instance methods available to
/// the evaluator during an optimization round.
///
/// Shares a single `HashMap<String, DefEntry>` (already monomorphized by
/// [`crate::opt::specialize`]) with disjoint NUL-delimited keys for values
/// (`"v\0<module>\0<name>"`) and methods (`"m\0<module>\0<instance>\0<method>"`).
#[derive(Debug, Default)]
pub struct DefTable {
    // fixed keys: a backend component may have no source of randomness
    defs: HashMap<String, DefEntry, BuildHasherDefault<DefaultHasher>>,
    /// Superclass dictionaries keyed by `"s\0<module>\0<instance>\0<class>"`.
    supers: HashMap<String, (Vec<String>, Dict), BuildHasherDefault<DefaultHasher>>,
}

/// Joins `parts` with `'\0'` into a compact composite key.
pub(super) fn join_nul(parts: &[&str]) -> String {
    let mut cap = parts.len().saturating_sub(1);
    for part in parts {
        cap += part.len();
    }
    let mut k = String::with_capacity(cap);
    for (i, part) in parts.iter().enumerate() {
        if i > 0 {
            k.push('\0');
        }
        k.push_str(part);
    }
    k
}

fn value_key(module: &str, name: &str) -> String {
    join_nul(&["v", module, name])
}

fn method_key(module: &str, instance: &str, method: &str) -> String {
    join_nul(&["m", module, instance, method])
}

fn super_key(module: &str, instance: &str, super_class: &str) -> String {
    join_nul(&["s", module, instance, super_class])
}

fn split_value_key(key: &str) -> Option<(&str, &str)> {
    key.strip_prefix("v\0")?.split_once('\0')
}

fn split_method_key(key: &str) -> Option<(&str, &str, &str)> {
    let rest = key.strip_prefix("m\0")?;
    let (owner, rest) = rest.split_once('\0')?;
    let (instance, method) = rest.split_once('\0')?;
    Some((owner, instance, method))
}

fn split_super_key(key: &str) -> Option<(&str, &str, &str)> {
    let rest = key.strip_prefix("s\0")?;
    let (owner, rest) = rest.split_once('\0')?;
    let (instance, class) = rest.split_once('\0')?;
    Some((owner, instance, class))
}

impl DefTable {
    #[inline(never)]
    fn record_own(&mut self, seen: &mut HashSet<String>, key: String, entry: DefEntry) {
        seen.insert(key.clone());
        self.defs.insert(key, entry);
    }

    fn record_own_module(
        &mut self,
        module: &Module,
        lookup: &devirt::Lookup<'_>,
        queues: &mut RefQueues,
    ) {
        // Pass 1: register all own-module definitions before scanning bodies so
        // forward references within `module` never consume external probe slots.
        for item in &module.items {
            match &item.kind {
                ItemKind::Value {
                    name,
                    type_params,
                    dicts,
                    body,
                    inline,
                    ..
                } => {
                    let key = value_key(&module.name, name);
                    if !item.allows_optimization() {
                        // Reserve this name even for references from a preloaded module.
                        queues.seen.insert(key);
                        continue;
                    }
                    self.record_own(
                        &mut queues.seen,
                        key,
                        DefEntry {
                            type_params: type_params.clone(),
                            dicts: dicts.clone(),
                            body: body.clone(),
                            copying: Copying::of(*inline, true),
                        },
                    );
                }
                ItemKind::Instance { info, methods } => {
                    for (m, code) in methods {
                        let key = method_key(&module.name, &info.name, m);
                        self.record_own(
                            &mut queues.seen,
                            key,
                            DefEntry {
                                type_params: Vec::new(),
                                dicts: info.context.clone(),
                                body: code.clone(),
                                copying: Copying::Anywhere,
                            },
                        );
                    }
                    for (idx, (class, dict)) in info.supers.iter().enumerate() {
                        let duplicate = info
                            .supers
                            .iter()
                            .enumerate()
                            .any(|(j, (other, _))| j != idx && other == class);
                        if !duplicate {
                            let key = super_key(&module.name, &info.name, class);
                            queues.seen.insert(key.clone());
                            self.supers
                                .insert(key, (info.context.clone(), dict.clone()));
                        }
                    }
                    for (m, n, _) in &info.defaults {
                        if *n == 0 {
                            let key = method_key(&module.name, &info.name, m);
                            if queues.seen.insert(key.clone())
                                && let Some((dicts, body)) =
                                    lookup.raw_method(&module.name, &info.name, m)
                            {
                                self.defs.insert(
                                    key,
                                    DefEntry {
                                        type_params: Vec::new(),
                                        dicts,
                                        body,
                                        copying: Copying::Anywhere,
                                    },
                                );
                            }
                        }
                    }
                }
                ItemKind::Destructure { .. }
                | ItemKind::Foreign(_)
                | ItemKind::Constructor(_)
                | ItemKind::Service { .. } => {}
            }
        }

        // Pass 2: collect external references from own items and own default methods.
        for item in &module.items {
            if !item.allows_optimization() {
                continue;
            }
            item.each_body(&mut |body| enqueue_refs(body, &module.name, queues));
            if let ItemKind::Instance { info, .. } = &item.kind {
                for (_, dict) in &info.supers {
                    walk_dict(dict, None, &module.name, queues);
                }
                for (m, n, _) in &info.defaults {
                    if *n == 0
                        && let Some((_, body, _)) = self.method(&module.name, &info.name, m)
                    {
                        enqueue_refs(body, &module.name, queues);
                    }
                }
            }
        }
    }

    /// Builds a [`DefTable`] for `module` by snapshotting own items and
    /// transitively pre-loading reachable external pure definitions via `generics`
    /// and `lookup` (bounded by [`MAX_EXTERNAL_DEFS`] and [`MAX_EXTERNAL_PROBES`]).
    pub fn build(
        module: &Module,
        lookup: &devirt::Lookup<'_>,
        generics: Generics<'_>,
        lang: &Known<'_>,
    ) -> Self {
        Self::build_with_exports(module, lookup, generics, generics, lang)
    }

    /// Builds a [`DefTable`] using `definitions` for evaluator execution while
    /// tracking whether each external entry is also exposed via `export_generics`.
    pub(crate) fn build_with_exports(
        module: &Module,
        lookup: &devirt::Lookup<'_>,
        definitions: Generics<'_>,
        export_generics: Generics<'_>,
        _lang: &Known<'_>,
    ) -> Self {
        let mut table = DefTable::default();
        let mut queues = RefQueues::default();
        table.record_own_module(module, lookup, &mut queues);
        table.preload_external(
            &module.name,
            lookup,
            definitions,
            export_generics,
            &mut queues,
        );
        table
    }

    fn preload_external(
        &mut self,
        own_module: &str,
        lookup: &devirt::Lookup<'_>,
        definitions: Generics<'_>,
        export_generics: Generics<'_>,
        queues: &mut RefQueues,
    ) {
        let mut external_loaded = 0_usize;
        let mut external_probes = 0_usize;
        let mut poly_supers: Option<PolyCursor> = None;
        let mut poly_methods: Option<PolyCursor> = None;
        while external_loaded < MAX_EXTERNAL_DEFS && external_probes < MAX_EXTERNAL_PROBES {
            if let Some(key) = queues.values.pop() {
                let found = split_value_key(&key).and_then(|(owner, name)| {
                    external_probes += 1;
                    definitions(owner, name)
                        .filter(|g| g.optimize != Some(OptimizeMode::None))
                        .map(|g| DefEntry {
                            type_params: g.type_params,
                            dicts: g.dicts,
                            body: g.body,
                            copying: Copying::of(g.inline, export_generics(owner, name).is_some()),
                        })
                });
                if let Some(entry) = found {
                    enqueue_refs(&entry.body, own_module, queues);
                    self.defs.insert(key, entry);
                    external_loaded += 1;
                }
            } else if let Some(key) = queues.supers.pop() {
                let found = split_super_key(&key).and_then(|(owner, instance, class)| {
                    external_probes += 1;
                    lookup.raw_super(owner, instance, class)
                });
                if let Some((ctx, dict)) = found {
                    walk_dict(&dict, None, own_module, queues);
                    self.supers.insert(key, (ctx, dict));
                    external_loaded += 1;
                }
            } else if let Some(key) = queues.methods.pop() {
                let found = split_method_key(&key).and_then(|(owner, instance, method)| {
                    external_probes += 1;
                    lookup_method_entry(lookup, export_generics, owner, instance, method)
                });
                if let Some(entry) = found {
                    enqueue_refs(&entry.body, own_module, queues);
                    self.defs.insert(key, entry);
                    external_loaded += 1;
                }
            } else {
                // Drain polymorphic `ext_instances × super_classes` before
                // `ext_instances × polymorphic_methods` so newly discovered
                // superclass target instances also participate in method lookup.
                let super_cursor = poly_supers.get_or_insert_with(|| {
                    PolyCursor::from_parts(
                        queues.ext_instances.clone(),
                        mem::take(&mut queues.super_classes),
                    )
                });
                if let Some((owner, instance, class)) = super_cursor.next() {
                    let key = super_key(owner, instance, class);
                    if !queues.seen.insert(key.clone()) {
                        continue;
                    }
                    external_probes += 1;
                    if let Some((ctx, dict)) = lookup.raw_super(owner, instance, class) {
                        walk_dict(&dict, None, own_module, queues);
                        self.supers.insert(key, (ctx, dict));
                        external_loaded += 1;
                    }
                    continue;
                }
                let method_cursor = poly_methods.get_or_insert_with(|| {
                    PolyCursor::from_parts(
                        mem::take(&mut queues.ext_instances),
                        mem::take(&mut queues.polymorphic_methods),
                    )
                });
                let Some((owner, instance, method)) = method_cursor.next() else {
                    break;
                };
                let key = method_key(owner, instance, method);
                if !queues.seen.insert(key.clone()) {
                    continue;
                }
                external_probes += 1;
                if let Some(entry) =
                    lookup_method_entry(lookup, export_generics, owner, instance, method)
                {
                    enqueue_refs(&entry.body, own_module, queues);
                    self.defs.insert(key, entry);
                    external_loaded += 1;
                }
            }
        }
    }

    /// Inserts a single value definition (useful for unit tests).
    pub fn insert_value(&mut self, module: &str, name: &str, dicts: Vec<String>, body: Expr) {
        self.defs.insert(
            value_key(module, name),
            DefEntry {
                type_params: Vec::new(),
                dicts,
                body,
                copying: Copying::Anywhere,
            },
        );
    }

    /// Inserts a single instance method definition (useful for unit tests).
    pub fn insert_method(
        &mut self,
        module: &str,
        instance: &str,
        method: &str,
        context: Vec<String>,
        body: Expr,
    ) {
        self.defs.insert(
            method_key(module, instance, method),
            DefEntry {
                type_params: Vec::new(),
                dicts: context,
                body,
                copying: Copying::Anywhere,
            },
        );
    }

    pub(super) fn value(
        &self,
        module: &str,
        name: &str,
    ) -> Option<(&[String], &[String], &Expr, Copying)> {
        self.defs.get(value_key(module, name).as_str()).map(|e| {
            (
                e.type_params.as_slice(),
                e.dicts.as_slice(),
                &e.body,
                e.copying,
            )
        })
    }

    pub(super) fn method(
        &self,
        module: &str,
        instance: &str,
        method: &str,
    ) -> Option<(&[String], &Expr, Copying)> {
        self.defs
            .get(method_key(module, instance, method).as_str())
            .map(|e| (e.dicts.as_slice(), &e.body, e.copying))
    }

    pub(super) fn super_dict(
        &self,
        module: &str,
        instance: &str,
        class: &str,
    ) -> Option<(&[String], &Dict)> {
        self.supers
            .get(super_key(module, instance, class).as_str())
            .map(|(c, d)| (c.as_slice(), d))
    }

    /// Maps each loaded definition body (and its outer `Lambda` body, if any)
    /// to its semantic [`BodyKey`] for opt-in telemetry attribution.
    pub(super) fn body_labels(
        &self,
    ) -> HashMap<*const Expr, BodyKey, BuildHasherDefault<DefaultHasher>> {
        let mut labels = HashMap::default();
        for (key, entry) in &self.defs {
            let body_key = if let Some((module, name)) = split_value_key(key) {
                BodyKey::Global {
                    module: module.to_owned(),
                    name: name.to_owned(),
                }
            } else if let Some((module, instance, method)) = split_method_key(key) {
                BodyKey::Method {
                    module: module.to_owned(),
                    instance: instance.to_owned(),
                    method: method.to_owned(),
                }
            } else {
                continue;
            };
            labels.insert(&raw const entry.body, body_key.clone());
            let mut inner = &entry.body;
            if let ExprKind::Abstract(_, next) = &inner.kind {
                inner = next;
                labels.insert(&raw const *inner, body_key.clone());
            }
            if let ExprKind::Lambda { body, .. } = &inner.kind {
                labels.insert(&raw const **body, body_key);
            }
        }
        labels
    }
}

fn lookup_method_entry(
    lookup: &devirt::Lookup<'_>,
    export_generics: Generics<'_>,
    owner: &str,
    instance: &str,
    method: &str,
) -> Option<DefEntry> {
    lookup
        .raw_method(owner, instance, method)
        .map(|(dicts, body)| {
            let exported = export_generics(owner, &format!("{instance}#{method}")).is_some();
            DefEntry {
                type_params: Vec::new(),
                dicts,
                body,
                copying: Copying::of(None, exported),
            }
        })
}
