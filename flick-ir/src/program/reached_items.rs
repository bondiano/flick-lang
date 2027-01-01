//! The items a program runs, for counting what its storage operations
//! demand of a backend. A module the host did not add as a built-in runs
//! whole. Of a built-in module the program reaches, what its initialization
//! may run counts: its top-level values that are not functions, its
//! destructuring bindings and its instances. Any other item of a built-in
//! module counts only when a root, or an item that counts, names it.

use std::collections::HashMap;

use super::reached::reached_with_flags;
use super::{ModuleRef, Program, ProgramView};
use crate::{Expr, ExprKind, Item, ItemKind, Module};

impl Program {
    /// Whether the program runs each item of each module, in program order:
    /// [`Program::reached_modules`] narrowed to items, with the lang items as
    /// the roots.
    pub fn reached_items(&self) -> Vec<Vec<bool>> {
        let modules: Vec<_> = self.modules.iter().collect();
        let lang = self
            .lang
            .iter()
            .map(|l| (l.module.as_str(), l.name.as_str()));
        Self::reached_items_from(&modules, [], lang)
    }

    /// The same closure from explicit roots: every item of each module of
    /// `module_roots`, and each `(module, name)` of `item_roots`.
    pub fn reached_items_from<'a>(
        modules: &[&Module],
        module_roots: impl IntoIterator<Item = &'a str>,
        item_roots: impl IntoIterator<Item = (&'a str, &'a str)>,
    ) -> Vec<Vec<bool>> {
        let builtin: Vec<bool> = modules.iter().map(|m| m.builtin).collect();
        let modules: Vec<ModuleRef<'_>> = modules.iter().map(|&m| m.into()).collect();
        reached_items_with_flags(&modules, &builtin, module_roots, item_roots)
    }
}

impl ProgramView<'_> {
    /// [`Program::reached_items_from`], honoring each view's `builtin` flag.
    pub fn reached_items_from<'a>(
        &self,
        module_roots: impl IntoIterator<Item = &'a str>,
        item_roots: impl IntoIterator<Item = (&'a str, &'a str)>,
    ) -> Vec<Vec<bool>> {
        let modules: Vec<ModuleRef<'_>> = self.modules.iter().map(|m| m.module).collect();
        let builtin: Vec<bool> = self.modules.iter().map(|m| m.builtin).collect();
        reached_items_with_flags(&modules, &builtin, module_roots, item_roots)
    }
}

fn reached_items_with_flags<'a>(
    modules: &[ModuleRef<'_>],
    builtin: &[bool],
    module_roots: impl IntoIterator<Item = &'a str>,
    item_roots: impl IntoIterator<Item = (&'a str, &'a str)>,
) -> Vec<Vec<bool>> {
    let module_roots: Vec<&str> = module_roots.into_iter().collect();
    let item_roots: Vec<(&str, &str)> = item_roots.into_iter().collect();
    let roots = module_roots.iter().copied();
    // an item counts only in a module that runs, so the module closure bounds it
    let live = reached_with_flags(
        modules,
        builtin,
        roots.chain(item_roots.iter().map(|r| r.0)),
    );
    let index: HashMap<&str, usize> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name(), i))
        .collect();
    let whole: Vec<bool> = (modules.iter().zip(builtin))
        .map(|(module, builtin)| !builtin || module_roots.contains(&module.name()))
        .collect();
    // all of a module that runs whole counts already, whatever names its items
    let names: Vec<HashMap<&str, usize>> = (modules.iter().zip(&whole))
        .map(|(module, whole)| {
            if *whole {
                HashMap::new()
            } else {
                item_names(module.read())
            }
        })
        .collect();
    let resolve = |module: &str, name: &str| {
        let m = *index.get(module)?;
        // `<instance>#<method>` and `<instance>^<super>` stand on the instance
        let head = name.split(['#', '^']).next().unwrap_or(name);
        let i = names[m].get(name).or_else(|| names[m].get(head))?;
        Some((m, *i))
    };
    let mut reached: Vec<Vec<bool>> = (modules.iter().zip(&whole))
        .map(|(module, whole)| match module.facts() {
            Some(facts) if *whole => vec![true; facts.items],
            _ => vec![*whole; module.read().items.len()],
        })
        .collect();
    let mut pending = Vec::new();
    let mut mark = |(m, i): (usize, usize), pending: &mut Vec<(usize, usize)>| {
        if live[m] && !reached[m][i] {
            reached[m][i] = true;
            pending.push((m, i));
        }
    };
    for (m, module) in modules.iter().enumerate() {
        if !whole[m] {
            for (i, item) in module.read().items.iter().enumerate() {
                if runs_at_initialization(item) {
                    mark((m, i), &mut pending);
                }
            }
            continue;
        }
        let mut stands_on = |module: &str, name: &str| {
            if let Some(at) = resolve(module, name) {
                mark(at, &mut pending);
            }
        };
        match module.facts() {
            Some(facts) => (facts.globals.iter()).for_each(|(m, name)| stands_on(m, name)),
            None => {
                for item in &module.read().items {
                    item_globals(item, &mut stands_on);
                }
            }
        }
    }
    for (module, name) in item_roots {
        if let Some(at) = resolve(module, name) {
            mark(at, &mut pending);
        }
    }
    while let Some((m, i)) = pending.pop() {
        item_globals(&modules[m].read().items[i], &mut |module, name| {
            if let Some(at) = resolve(module, name) {
                mark(at, &mut pending);
            }
        });
    }
    reached
}

/// The item each top-level name of `module` belongs to.
fn item_names(module: &Module) -> HashMap<&str, usize> {
    let mut names = HashMap::new();
    for (i, item) in module.items.iter().enumerate() {
        match &item.kind {
            ItemKind::Value { name, .. } | ItemKind::Service { name, .. } => {
                names.insert(name.as_str(), i);
            }
            ItemKind::Foreign(foreign) => {
                names.insert(foreign.name.as_str(), i);
            }
            ItemKind::Constructor(c) => {
                names.insert(c.name.as_str(), i);
            }
            ItemKind::Instance { info, .. } => {
                names.insert(info.name.as_str(), i);
            }
            ItemKind::Destructure { pattern, .. } => {
                let mut bound = Vec::new();
                pattern.binders(&mut bound);
                for name in bound {
                    names.insert(name, i);
                }
            }
        }
    }
    names
}

/// What a module's initialization may run: a value that is not a function
/// of its arguments or dictionaries, a destructuring binding, and an
/// instance, which a backend may build or use without naming it.
fn runs_at_initialization(item: &Item) -> bool {
    match &item.kind {
        ItemKind::Value { dicts, body, .. } => {
            dicts.is_empty() && !matches!(body.kind, ExprKind::Lambda { .. })
        }
        ItemKind::Destructure { .. } | ItemKind::Instance { .. } => true,
        ItemKind::Foreign(_) | ItemKind::Constructor(_) | ItemKind::Service { .. } => false,
    }
}

/// Each top-level name an item's code stands on, as its module and name.
pub(super) fn item_globals(item: &Item, f: &mut dyn FnMut(&str, &str)) {
    item.each_body(&mut |body| expr_globals(body, f));
    if let ItemKind::Instance { info, .. } = &item.kind {
        let derived = info.derived.iter().flat_map(|(dicts, _)| dicts);
        let defaults = info.defaults.iter().flat_map(|(_, _, extra)| extra);
        let supers = info.supers.iter().map(|(_, d)| d);
        for d in supers.chain(derived).chain(defaults) {
            d.each_global(&mut |_, m, n| f(m, n));
        }
    }
}

fn expr_globals(root: &Expr, f: &mut dyn FnMut(&str, &str)) {
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Global { module, name, .. } => f(module, name),
            ExprKind::Method { dict, .. } => dict.each_global(&mut |_, m, n| f(m, n)),
            ExprKind::Dicts(_, dicts) => {
                for d in dicts {
                    d.each_global(&mut |_, m, n| f(m, n));
                }
            }
            _ => {}
        }
        e.each_child(&mut |c| stack.push(c));
    }
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};
    use std::sync::atomic::{AtomicBool, Ordering};

    use super::{reached_items_with_flags, reached_with_flags};
    use crate::{
        Exports, Expr, ExprKind, FileId, Item, ItemKind, LangItem, LazyModule, Lit, Module,
        ModuleFacts, ModuleRef, Namespace, Program, Span, StorageExpr, StorageOp,
    };

    fn at(kind: ExprKind) -> Expr {
        Expr::new(kind, Span::new(FileId::new(0), 0, 0))
    }

    fn global(module: &str, name: &str) -> Expr {
        at(ExprKind::Global {
            module: module.into(),
            name: name.into(),
            type_args: Vec::new(),
        })
    }

    fn storage() -> Expr {
        at(ExprKind::Storage(Box::new(StorageExpr {
            evidence: None,
            op: StorageOp::ArrayLength,
            operands: vec![at(ExprKind::Lit(Lit::Unit))],
        })))
    }

    fn function(body: Expr) -> Expr {
        at(ExprKind::Lambda {
            params: Vec::new(),
            body: Box::new(body),
        })
    }

    fn value(name: &str, body: Expr) -> Item {
        Item {
            kind: ItemKind::Value {
                name: name.into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: None,
                inline: None,
                optimize: None,
                body,
            },
            span: Span::new(FileId::new(0), 0, 0),
        }
    }

    fn module(name: &str, builtin: bool, items: Vec<Item>) -> Module {
        Module {
            name: name.into(),
            items,
            types: Vec::new(),
            preambles: Vec::new(),
            labels: BTreeMap::default(),
            initialization: crate::Initialization::default(),
            records: BTreeMap::default(),
            package: None,
            exports: crate::Exports::default(),
            builtin,
        }
    }

    /// `Main.main` runs `main_body`. The built-in `Codec` has `plain`, a
    /// function without storage, `transform`, a function whose body is a
    /// storage operation, and `table`, a value of `extra_table` when given.
    fn program(main_body: Expr, extra_table: Option<Expr>) -> Program {
        let mut codec = vec![
            value("plain", function(at(ExprKind::Lit(Lit::Unit)))),
            value("transform", function(storage())),
        ];
        codec.extend(extra_table.map(|body| value("table", body)));
        Program {
            ir_version: crate::VERSION.into(),
            compiler: "test".into(),
            files: Vec::new(),
            modules: vec![
                module("Main", false, vec![value("main", function(main_body))]),
                module("Codec", true, codec),
            ],
            lang: Vec::new(),
        }
    }

    #[test]
    fn a_function_of_a_reached_builtin_demands_storage_only_when_something_runs_it() {
        // `Codec` runs, through `plain`, but nothing runs `transform`
        let plain = program(global("Codec", "plain"), None);
        assert_eq!(plain.reached_modules(), [true, true]);
        assert_eq!(plain.reached_items(), [vec![true], vec![true, false]]);
        assert!(plain.storage_requirements().is_empty());
        let calls = program(global("Codec", "transform"), None);
        assert_eq!(calls.reached_items(), [vec![true], vec![false, true]]);
        assert_eq!(
            calls.storage_requirements(),
            BTreeSet::from(["storage.local"])
        );
    }

    #[test]
    fn what_initialization_runs_counts_once_its_module_is_reached() {
        // a value that is not a function runs when its module starts
        let unit = at(ExprKind::Lit(Lit::Unit));
        let table = program(global("Codec", "plain"), Some(storage()));
        assert_eq!(
            table.storage_requirements(),
            BTreeSet::from(["storage.local"])
        );
        // its module unreached, it runs no more than the rest
        let alone = program(unit.clone(), Some(storage()));
        assert_eq!(alone.reached_modules(), [true, false]);
        assert!(alone.storage_requirements().is_empty());
        // and what it names runs with it
        let names = program(global("Codec", "plain"), Some(global("Codec", "transform")));
        assert_eq!(names.reached_items()[1], [true, true, true]);
        assert_eq!(
            names.storage_requirements(),
            BTreeSet::from(["storage.local"])
        );
    }

    #[test]
    fn a_lang_item_is_a_root() {
        let mut p = program(at(ExprKind::Lit(Lit::Unit)), None);
        assert!(p.storage_requirements().is_empty());
        p.lang.push(LangItem {
            lang: "codec_transform".into(),
            module: "Codec".into(),
            namespace: Namespace::Value,
            name: "transform".into(),
            package: None,
        });
        assert_eq!(p.reached_items()[1], [false, true]);
        assert_eq!(p.storage_requirements(), BTreeSet::from(["storage.local"]));
    }

    /// A module that knows its facts and tells whether its code was read.
    #[derive(Debug)]
    struct Kept(Module, ModuleFacts, AtomicBool);

    impl LazyModule for Kept {
        fn name(&self) -> &str {
            &self.0.name
        }

        fn package(&self) -> Option<&str> {
            self.0.package.as_deref()
        }

        fn exports(&self) -> &Exports {
            &self.0.exports
        }

        fn facts(&self) -> &ModuleFacts {
            &self.1
        }

        fn module(&self) -> &Module {
            self.2.store(true, Ordering::Relaxed);
            &self.0
        }

        fn digest(&self) -> Option<&[u8; 32]> {
            None
        }
    }

    #[test]
    fn a_module_that_runs_whole_is_not_read_for_what_it_reaches() {
        let main = [
            global("Codec", "plain"),
            global("Codec", "transform"),
            global("Codec", "table"),
            at(ExprKind::Lit(Lit::Unit)),
        ];
        for body in main {
            let program = program(body, Some(storage()));
            let kept: Vec<Kept> = (program.modules.iter())
                .map(|module| Kept(module.clone(), ModuleFacts::of(module), false.into()))
                .collect();
            let modules: Vec<_> = kept.iter().map(|kept| ModuleRef::Lazy(kept)).collect();
            let builtin = [false, true];
            assert_eq!(
                reached_with_flags(&modules, &builtin, []),
                program.reached_modules()
            );
            assert!(kept.iter().all(|kept| !kept.2.load(Ordering::Relaxed)));
            assert_eq!(
                reached_items_with_flags(&modules, &builtin, [], []),
                program.reached_items()
            );
            assert!(!kept[0].2.load(Ordering::Relaxed), "`Main` runs whole");
        }
    }
}
