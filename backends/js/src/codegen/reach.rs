//! Reachability of built-in module items for JavaScript builds (#1079).

use std::collections::{BTreeSet, HashMap, HashSet};

use flick_backend_support::{Known, reach};
use flick_ir::{Expr, ExprKind, ItemKind, Lang, Module};

/// Items of built-in modules reachable from a build's roots, plus the
/// cross-module value keys referenced by reachable items.
pub struct ReachedBuiltins {
    pub items: HashSet<(usize, usize)>,
    pub external_refs: HashSet<reach::Key>,
    defined: ItemIndex,
}

impl ReachedBuiltins {
    /// What `module`, at the index `at`, keeps: its items, and the names other
    /// modules use.
    pub fn of_module(&self, at: usize, module: &Module) -> (Vec<usize>, BTreeSet<String>) {
        let items = (0..module.items.len())
            .filter(|item| self.items.contains(&(at, *item)))
            .collect();
        let named = (self.external_refs.iter())
            .filter(|(owner, _)| *owner == module.name)
            .map(|(_, name)| name.clone())
            .collect();
        (items, named)
    }

    /// The functions `module` names that are not among the items: the optimizer
    /// calls them although nothing did before it.
    pub fn missing(&self, module: &Module) -> Vec<reach::Key> {
        let mut named = Vec::new();
        for item in &module.items {
            reach::uses(item, &mut named);
        }
        named.retain(|key| (self.defined.get(key)).is_some_and(|at| !self.items.contains(at)));
        named
    }
}

/// Computes the items of `modules` reachable from modules satisfying
/// `is_root_module`, `extra_seeds`, re-exports of root modules, and
/// optimizer-synthesized lang hooks.
pub fn reachable_builtin_items(
    modules: &[&Module],
    is_root_module: &dyn Fn(&str) -> bool,
    extra_seeds: &[reach::Key],
    lang: &Known<'_>,
) -> ReachedBuiltins {
    let val_index = reach::index(modules);
    let (service_index, ctor_index) = index_services_and_ctors(modules);

    let mut seen: HashSet<(usize, usize)> = HashSet::new();
    let mut external_refs: HashSet<reach::Key> = HashSet::new();
    let mut pending_items: Vec<(usize, usize)> = Vec::new();
    let mut pending_val: Vec<reach::Key> = Vec::new();
    let mut pending_svc: Vec<reach::Key> = Vec::new();
    let mut pending_ctor: Vec<reach::Key> = Vec::new();

    let mut seed_key = |key: reach::Key| {
        external_refs.insert(key.clone());
        pending_val.push(key.clone());
        pending_svc.push(key.clone());
        pending_ctor.push(key);
    };

    for (m, module) in modules.iter().enumerate() {
        if !is_root_module(&module.name) {
            continue;
        }
        for i in 0..module.items.len() {
            pending_items.push((m, i));
        }
        for re in &module.exports.reexports {
            seed_key((re.module.clone(), re.name.clone()));
        }
    }
    // Seed zero-import constructors that release evaluation may materialize.
    // Other optimizer dependencies are added when their producers are reached.
    for role in [Lang::Some, Lang::None, Lang::Ok, Lang::Err] {
        if let Some((module, name)) = lang.get(role) {
            seed_key((module.to_owned(), name.to_owned()));
        }
    }
    let mut seeded_lazy = false;
    let mut seeded_bytes = false;
    for key in extra_seeds {
        seed_key(key.clone());
    }

    loop {
        while let Some(key) = pending_val.pop() {
            if !seeded_lazy && is_lazy_trigger(lang, &key) {
                seeded_lazy = true;
                seed_helpers(lang, LAZY_HELPERS, &mut external_refs, &mut pending_val);
            }
            // Built-ins are pruned before list fusion can replace a byte
            // producer by a loop over length and proven indexed reads.
            if !seeded_bytes
                && key.0 == "Bytes"
                && lang.builtin(&key.0)
                && matches!(key.1.as_str(), "bytes_to_seq" | "to_list")
            {
                seeded_bytes = true;
                seed_helpers(lang, BYTE_HELPERS, &mut external_refs, &mut pending_val);
            }
            if let Some(&at) = val_index.get(&key) {
                pending_items.push(at);
            }
        }
        while let Some(key) = pending_svc.pop() {
            if let Some(&at) = service_index.get(&key) {
                pending_items.push(at);
            }
        }
        while let Some(key) = pending_ctor.pop() {
            if let Some(&at) = ctor_index.get(&key) {
                pending_items.push(at);
            }
        }
        let Some(at) = pending_items.pop() else {
            break;
        };
        if !seen.insert(at) {
            continue;
        }
        let source_mod = &modules[at.0].name;
        let item = &modules[at.0].items[at.1];
        let before = pending_val.len();
        reach::uses(item, &mut pending_val);
        for key in &pending_val[before..] {
            if key.0 != *source_mod {
                external_refs.insert(key.clone());
            }
        }
        item.each_body(&mut |e| collect_js_refs(e, &mut pending_svc, &mut pending_ctor));
    }
    ReachedBuiltins {
        items: seen,
        external_refs,
        defined: val_index,
    }
}

type ItemIndex = HashMap<reach::Key, (usize, usize)>;

fn index_services_and_ctors(modules: &[&Module]) -> (ItemIndex, ItemIndex) {
    let mut services = HashMap::new();
    let mut ctors = HashMap::new();
    for (m, module) in modules.iter().enumerate() {
        for (i, item) in module.items.iter().enumerate() {
            match &item.kind {
                ItemKind::Service { name, .. } => {
                    services.insert((module.name.clone(), name.clone()), (m, i));
                }
                ItemKind::Constructor(c) => {
                    ctors.insert((module.name.clone(), c.name.clone()), (m, i));
                }
                _ => {}
            }
        }
    }
    (services, ctors)
}

fn is_lazy_trigger(lang: &Known<'_>, key: &reach::Key) -> bool {
    lang.is(Lang::LazyMake, &key.0, &key.1) || lang.is(Lang::LazyForce, &key.0, &key.1)
}

const LAZY_HELPERS: &[Lang] = &[
    Lang::LazyMakeLocal,
    Lang::LazyDone,
    Lang::LazyRead,
    Lang::LazyForce,
];
const BYTE_HELPERS: &[Lang] = &[Lang::BytesLength, Lang::BytesGetProven];

fn seed_helpers(
    lang: &Known<'_>,
    roles: &[Lang],
    external_refs: &mut HashSet<reach::Key>,
    pending_val: &mut Vec<reach::Key>,
) {
    for &role in roles {
        if let Some((module, name)) = lang.get(role) {
            let key = (module.to_owned(), name.to_owned());
            external_refs.insert(key.clone());
            pending_val.push(key);
        }
    }
}

/// Collects constructor and service tag references that JS codegen emits as
/// cross-module globals in addition to `reach::uses`.
fn collect_js_refs(
    root: &Expr,
    pending_svc: &mut Vec<reach::Key>,
    pending_ctor: &mut Vec<reach::Key>,
) {
    let mut stack = vec![root];
    let mut children = Vec::new();
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Con(c) => {
                pending_ctor.push((c.module.clone(), c.name.clone()));
            }
            ExprKind::Perform { effect: key, .. } | ExprKind::ServiceTag(key) => {
                if let Some((module, name)) = key.rsplit_once('.') {
                    pending_svc.push((module.to_owned(), name.to_owned()));
                }
            }
            ExprKind::Handle(h) => {
                for handled in &h.effects {
                    if let Some((module, name)) = handled.effect.rsplit_once('.') {
                        pending_svc.push((module.to_owned(), name.to_owned()));
                    }
                }
            }
            _ => {}
        }
        e.each_child(&mut |c| children.push(c));
        while let Some(c) = children.pop() {
            stack.push(c);
        }
    }
}
