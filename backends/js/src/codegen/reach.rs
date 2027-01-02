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
    pub fn of_module(
        &self,
        at: usize,
        module: &impl ReachModule,
    ) -> (Vec<usize>, BTreeSet<String>) {
        let items = (0..module.items())
            .filter(|item| self.items.contains(&(at, *item)))
            .collect();
        let named = (self.external_refs.iter())
            .filter(|(owner, _)| owner == module.name())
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
        self.without(named)
    }

    /// The functions of `named` that are not among the items.
    pub fn without(&self, mut named: Vec<reach::Key>) -> Vec<reach::Key> {
        named.retain(|key| (self.defined.get(key)).is_some_and(|at| !self.items.contains(at)));
        named
    }
}

/// A module as reachability reads it: of the IR, or what a plan kept of one.
/// Items go by their index.
pub trait ReachModule {
    fn name(&self) -> &str;
    fn items(&self) -> usize;
    fn reexports(&self, each: &mut dyn FnMut(reach::Key));
    /// The names `item` defines as values.
    fn defined(&self, item: usize) -> Vec<String>;
    /// The service `item` declares.
    fn service(&self, item: usize) -> Option<&str>;
    /// The constructor `item` declares.
    fn constructor(&self, item: usize) -> Option<&str>;
    fn uses(&self, item: usize, out: &mut Vec<reach::Key>);
    /// The services and constructors the code of `item` names apart from
    /// [`Self::uses`].
    fn tags(&self, item: usize, services: &mut Vec<reach::Key>, ctors: &mut Vec<reach::Key>);
}

impl ReachModule for Module {
    fn name(&self) -> &str {
        &self.name
    }

    fn items(&self) -> usize {
        self.items.len()
    }

    fn reexports(&self, each: &mut dyn FnMut(reach::Key)) {
        for re in &self.exports.reexports {
            each((re.module.clone(), re.name.clone()));
        }
    }

    fn defined(&self, item: usize) -> Vec<String> {
        reach::defined(&self.items[item])
    }

    fn service(&self, item: usize) -> Option<&str> {
        match &self.items[item].kind {
            ItemKind::Service { name, .. } => Some(name),
            _ => None,
        }
    }

    fn constructor(&self, item: usize) -> Option<&str> {
        match &self.items[item].kind {
            ItemKind::Constructor(c) => Some(&c.name),
            _ => None,
        }
    }

    fn uses(&self, item: usize, out: &mut Vec<reach::Key>) {
        reach::uses(&self.items[item], out);
    }

    fn tags(&self, item: usize, services: &mut Vec<reach::Key>, ctors: &mut Vec<reach::Key>) {
        self.items[item].each_body(&mut |e| collect_js_refs(e, services, ctors));
    }
}

/// Computes the items of `modules` reachable from modules satisfying
/// `is_root_module`, `extra_seeds`, re-exports of root modules, and
/// optimizer-synthesized lang hooks.
pub fn reachable_builtin_items<M: ReachModule>(
    modules: &[&M],
    is_root_module: &dyn Fn(&str) -> bool,
    extra_seeds: &[reach::Key],
    lang: &Known<'_>,
) -> ReachedBuiltins {
    let (val_index, service_index, ctor_index) = index(modules);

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
        if !is_root_module(module.name()) {
            continue;
        }
        pending_items.extend((0..module.items()).map(|i| (m, i)));
        module.reexports(&mut seed_key);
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
        let module = modules[at.0];
        let before = pending_val.len();
        module.uses(at.1, &mut pending_val);
        for key in &pending_val[before..] {
            if key.0 != module.name() {
                external_refs.insert(key.clone());
            }
        }
        module.tags(at.1, &mut pending_svc, &mut pending_ctor);
    }
    ReachedBuiltins {
        items: seen,
        external_refs,
        defined: val_index,
    }
}

type ItemIndex = HashMap<reach::Key, (usize, usize)>;

/// Where each value, service and constructor of `modules` is.
fn index<M: ReachModule>(modules: &[&M]) -> (ItemIndex, ItemIndex, ItemIndex) {
    let (mut values, mut services, mut ctors) = (HashMap::new(), HashMap::new(), HashMap::new());
    for (m, module) in modules.iter().enumerate() {
        let key = |name: String| (module.name().to_owned(), name);
        for i in 0..module.items() {
            values.extend(
                module
                    .defined(i)
                    .into_iter()
                    .map(|name| (key(name), (m, i))),
            );
            if let Some(name) = module.service(i) {
                services.insert(key(name.to_owned()), (m, i));
            }
            if let Some(name) = module.constructor(i) {
                ctors.insert(key(name.to_owned()), (m, i));
            }
        }
    }
    (values, services, ctors)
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
