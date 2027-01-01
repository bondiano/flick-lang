//! The definitions the portable-IR evaluator may run: those of the module, and
//! of other modules those it comes to. One is asked for when the evaluator
//! first needs it, so that a module depends on no more than that. The order of
//! evaluation decides which the [`MAX_EXTERNAL_DEFS`] first are.

mod loaded;

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, DefaultHasher};
use std::{cell::RefCell, fmt};

use flick_ir::{Dict, Expr, ExprKind, ItemKind, Module, OptimizeMode};

use self::loaded::Loaded;
use super::telemetry::BodyKey;
use super::value::Copying;
use crate::opt::{Generics, devirt};

/// Maximum number of definitions of other modules a [`DefTable`] takes.
pub(super) const MAX_EXTERNAL_DEFS: usize = 1_024;

// fixed keys: a backend component may have no source of randomness
type Hasher = BuildHasherDefault<DefaultHasher>;

/// The semantic key of each definition body by where it is.
type Labels = HashMap<*const Expr, BodyKey, Hasher>;

#[derive(Debug)]
struct DefEntry {
    type_params: Vec<String>,
    dicts: Vec<String>,
    body: Expr,
    copying: Copying,
}

/// Pure definitions and instance methods available to the evaluator during an
/// optimization round.
///
/// Shares a single `HashMap<String, DefEntry>` (already monomorphized by
/// [`crate::opt::specialize`]) with disjoint NUL-delimited keys for values
/// (`"v\0<module>\0<name>"`) and methods (`"m\0<module>\0<instance>\0<method>"`).
#[derive(Debug, Default)]
pub struct DefTable<'d> {
    defs: HashMap<String, DefEntry, Hasher>,
    /// Superclass dictionaries keyed by `"s\0<module>\0<instance>\0<class>"`.
    supers: HashMap<String, (Vec<String>, Dict), Hasher>,
    elsewhere: Option<Elsewhere<'d>>,
    /// Only for telemetry.
    labels: Option<RefCell<Labels>>,
}

/// The definitions of the modules other than `own`.
struct Elsewhere<'d> {
    own: String,
    lookup: &'d devirt::Lookup<'d>,
    definitions: Generics<'d>,
    /// What the module may also name or copy.
    exported: Generics<'d>,
    defs: Loaded<DefEntry>,
    supers: Loaded<(Vec<String>, Dict)>,
}

impl fmt::Debug for Elsewhere<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        (f.debug_struct("Elsewhere").field("own", &self.own)).finish_non_exhaustive()
    }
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

impl<'d> DefTable<'d> {
    fn record_own_module(&mut self, module: &Module, lookup: &devirt::Lookup<'_>) {
        for item in &module.items {
            match &item.kind {
                ItemKind::Value {
                    name,
                    type_params,
                    dicts,
                    body,
                    inline,
                    ..
                } if item.allows_optimization() => {
                    let entry = DefEntry {
                        type_params: type_params.clone(),
                        dicts: dicts.clone(),
                        body: body.clone(),
                        copying: Copying::of(*inline, true),
                    };
                    self.defs.insert(value_key(&module.name, name), entry);
                }
                ItemKind::Instance { info, methods } => {
                    for (m, code) in methods {
                        let key = method_key(&module.name, &info.name, m);
                        self.defs
                            .insert(key, DefEntry::method(info.context.clone(), code.clone()));
                    }
                    for (idx, (class, dict)) in info.supers.iter().enumerate() {
                        let duplicate = info
                            .supers
                            .iter()
                            .enumerate()
                            .any(|(j, (other, _))| j != idx && other == class);
                        if !duplicate {
                            let key = super_key(&module.name, &info.name, class);
                            self.supers
                                .insert(key, (info.context.clone(), dict.clone()));
                        }
                    }
                    for (m, n, _) in &info.defaults {
                        let key = method_key(&module.name, &info.name, m);
                        if *n == 0
                            && !self.defs.contains_key(&key)
                            && let Some((dicts, body)) =
                                lookup.raw_method(&module.name, &info.name, m)
                        {
                            self.defs.insert(key, DefEntry::method(dicts, body));
                        }
                    }
                }
                ItemKind::Value { .. }
                | ItemKind::Destructure { .. }
                | ItemKind::Foreign(_)
                | ItemKind::Constructor(_)
                | ItemKind::Service { .. } => {}
            }
        }
    }

    /// The definitions of `module` and, as they are asked for, those of other
    /// modules that `definitions` and `lookup` have. One that `exported` has
    /// too may be copied.
    pub(crate) fn of_module(
        module: &Module,
        lookup: &'d devirt::Lookup<'d>,
        definitions: Generics<'d>,
        exported: Generics<'d>,
    ) -> Self {
        let mut table = DefTable {
            elsewhere: Some(Elsewhere {
                own: module.name.clone(),
                lookup,
                definitions,
                exported,
                defs: Loaded::new(MAX_EXTERNAL_DEFS),
                supers: Loaded::new(MAX_EXTERNAL_DEFS),
            }),
            ..DefTable::default()
        };
        table.record_own_module(module, lookup);
        table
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
            DefEntry::method(context, body),
        );
    }

    /// The entry `key` is of in this table, or the one `load` has elsewhere.
    fn entry(
        &self,
        module: &str,
        key: &str,
        load: impl FnOnce(&Elsewhere<'_>) -> Option<DefEntry>,
    ) -> Option<&DefEntry> {
        if let Some(own) = self.defs.get(key) {
            return Some(own);
        }
        // an own one that is not there is one no evaluation may run
        let elsewhere = self.elsewhere.as_ref().filter(|e| e.own != module)?;
        let (found, is_new) = elsewhere.defs.get(key, || load(elsewhere));
        if let (Some(entry), true, Some(labels)) = (found, is_new, &self.labels) {
            label(key, entry, &mut labels.borrow_mut());
        }
        found
    }

    pub(super) fn value(
        &self,
        module: &str,
        name: &str,
    ) -> Option<(&[String], &[String], &Expr, Copying)> {
        let load = |elsewhere: &Elsewhere<'_>| {
            let found = elsewhere.definitions.body(module, name);
            let found = found.filter(|g| g.optimize != Some(OptimizeMode::None))?;
            let exported = elsewhere.exported.head(module, name).is_some();
            Some(DefEntry {
                type_params: found.type_params,
                dicts: found.dicts,
                body: found.body,
                copying: Copying::of(found.inline, exported),
            })
        };
        let entry = self.entry(module, &value_key(module, name), load)?;
        Some((&entry.type_params, &entry.dicts, &entry.body, entry.copying))
    }

    pub(super) fn method(
        &self,
        module: &str,
        instance: &str,
        method: &str,
    ) -> Option<(&[String], &Expr, Copying)> {
        let load = |elsewhere: &Elsewhere<'_>| {
            let (dicts, body) = elsewhere.lookup.raw_method(module, instance, method)?;
            let name = format!("{instance}#{method}");
            let exported = elsewhere.exported.head(module, &name).is_some();
            Some(DefEntry {
                copying: Copying::of(None, exported),
                ..DefEntry::method(dicts, body)
            })
        };
        let entry = self.entry(module, &method_key(module, instance, method), load)?;
        Some((&entry.dicts, &entry.body, entry.copying))
    }

    pub(super) fn super_dict(
        &self,
        module: &str,
        instance: &str,
        class: &str,
    ) -> Option<(&[String], &Dict)> {
        let key = super_key(module, instance, class);
        let own = self.supers.get(&key);
        let (context, dict) = own.or_else(|| {
            let elsewhere = self.elsewhere.as_ref().filter(|e| e.own != module)?;
            let load = || elsewhere.lookup.raw_super(module, instance, class);
            elsewhere.supers.get(&key, load).0
        })?;
        Some((context, dict))
    }

    /// The same with the [`BodyKey`] of each body it gives, for telemetry.
    pub(super) fn labelled(self) -> Self {
        let mut labels = Labels::default();
        for (key, entry) in &self.defs {
            label(key, entry, &mut labels);
        }
        DefTable {
            labels: Some(RefCell::new(labels)),
            ..self
        }
    }

    /// What `body`, one this table gave or the code of its outer function, is
    /// the code of.
    pub(super) fn label(&self, body: &Expr) -> Option<BodyKey> {
        let labels = self.labels.as_ref()?.borrow();
        labels.get(&(&raw const *body)).cloned()
    }
}

impl DefEntry {
    fn method(dicts: Vec<String>, body: Expr) -> Self {
        DefEntry {
            type_params: Vec::new(),
            dicts,
            body,
            copying: Copying::Anywhere,
        }
    }
}

/// Labels the body of `entry`, which `key` is of, and that of its function.
fn label(key: &str, entry: &DefEntry, labels: &mut Labels) {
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
        return;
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
