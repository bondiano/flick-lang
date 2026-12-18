//! The modules a program runs: each module of its own, and each built-in
//! module the host added that a module it runs refers to. A built-in module
//! no such module refers to is unused code, so its storage operations demand
//! no capability of the backend.

use std::collections::HashMap;

use super::Program;
use crate::{Expr, ExprKind, ItemKind, Module};

impl Program {
    /// Whether the program runs each of its modules, in order: one the host
    /// did not add as a built-in, a lang item's, and a built-in that such a
    /// module refers to by a global or a dictionary, directly or through
    /// other built-ins.
    pub fn reached_modules(&self) -> Vec<bool> {
        let modules: Vec<_> = self.modules.iter().collect();
        Self::reached_from(&modules, self.lang.iter().map(|item| item.module.as_str()))
    }

    /// The same closure for consumers of borrowed modules such as VM lowering.
    /// Explicit roots include built-in entry points even when no user module refers to them.
    pub fn reached_from<'a>(
        modules: &[&Module],
        roots: impl IntoIterator<Item = &'a str>,
    ) -> Vec<bool> {
        let index: HashMap<&str, usize> = modules
            .iter()
            .enumerate()
            .map(|(i, m)| (m.name.as_str(), i))
            .collect();
        let mut reached: Vec<bool> = modules.iter().map(|m| !m.builtin).collect();
        for name in roots {
            if let Some(&i) = index.get(name) {
                reached[i] = true;
            }
        }
        let mut pending: Vec<usize> = (0..reached.len()).filter(|&i| reached[i]).collect();
        while let Some(i) = pending.pop() {
            referred(modules[i], &mut |name| {
                if let Some(&j) = index.get(name)
                    && !reached[j]
                {
                    reached[j] = true;
                    pending.push(j);
                }
            });
        }
        reached
    }
}

/// Each module `module` names in a global, a dictionary or a re-export.
fn referred(module: &Module, f: &mut dyn FnMut(&str)) {
    for item in &module.items {
        item.each_body(&mut |body| expr_referred(body, f));
        if let ItemKind::Instance { info, .. } = &item.kind {
            f(&info.class.0);
            let derived = info.derived.iter().flat_map(|(dicts, _)| dicts);
            let defaults = info.defaults.iter().flat_map(|(_, _, extra)| extra);
            for d in info
                .supers
                .iter()
                .map(|(_, d)| d)
                .chain(derived)
                .chain(defaults)
            {
                d.each_global(&mut |_, m, _| f(m));
            }
        }
    }
    for reexport in &module.exports.reexports {
        f(&reexport.module);
    }
}

fn expr_referred(root: &Expr, f: &mut dyn FnMut(&str)) {
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Global { module, .. } => f(module),
            ExprKind::Method { dict, .. } => dict.each_global(&mut |_, m, _| f(m)),
            ExprKind::Dicts(_, dicts) => {
                for d in dicts {
                    d.each_global(&mut |_, m, _| f(m));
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

    use crate::{
        Expr, ExprKind, FileId, Item, ItemKind, Lit, Module, Program, Span, StorageExpr, StorageOp,
    };

    fn at(kind: ExprKind) -> Expr {
        Expr::new(kind, Span::new(FileId::new(0), 0, 0))
    }

    fn global(module: &str) -> Expr {
        at(ExprKind::Global {
            module: module.into(),
            name: "f".into(),
            type_args: Vec::new(),
        })
    }

    fn module(name: &str, builtin: bool, body: Expr) -> Module {
        let item = Item {
            kind: ItemKind::Value {
                name: "f".into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: None,
                inline: None,
                body,
            },
            span: Span::new(FileId::new(0), 0, 0),
        };
        Module {
            name: name.into(),
            items: vec![item],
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

    /// `Main` refers to `main`; the built-in `Lib` refers to the built-in
    /// `Store`, whose one value is a storage operation; `Store` is a module
    /// of the program's own unless `store_builtin`.
    fn program(main: Expr, store_builtin: bool) -> Program {
        let length = at(ExprKind::Storage(Box::new(StorageExpr {
            evidence: None,
            op: StorageOp::ArrayLength,
            operands: vec![at(ExprKind::Lit(Lit::Unit))],
        })));
        Program {
            ir_version: crate::VERSION.into(),
            compiler: "test".into(),
            files: Vec::new(),
            modules: vec![
                module("Main", false, main),
                module("Lib", true, global("Store")),
                module("Store", store_builtin, length),
            ],
            lang: Vec::new(),
        }
    }

    #[test]
    fn unavailable_operations_in_an_unused_builtin_do_not_reject_private_storage() {
        let mut p = program(at(ExprKind::Lit(Lit::Unit)), true);
        let ItemKind::Value { body, .. } = &mut p.modules[2].items[0].kind else {
            unreachable!()
        };
        let ExprKind::Storage(operation) = &mut body.kind else {
            unreachable!()
        };
        operation.op = StorageOp::Transfer;
        assert_eq!(p.unsupported_private_storage(), None);
        p.modules[0] = module("Main", false, global("Lib"));
        assert_eq!(p.unsupported_private_storage(), Some("storage.transfer"));
    }

    #[test]
    fn an_unreached_builtin_demands_no_storage_capability() {
        let unit = at(ExprKind::Lit(Lit::Unit));
        let alone = program(unit.clone(), true);
        assert_eq!(alone.reached_modules(), [true, false, false]);
        assert!(alone.storage_requirements().is_empty());
        // through another built-in
        let through = program(global("Lib"), true);
        assert_eq!(through.reached_modules(), [true, true, true]);
        assert_eq!(
            through.storage_requirements(),
            BTreeSet::from(["storage.local"])
        );
        // a module of the program's own always counts
        let own = program(unit, false);
        assert_eq!(own.reached_modules(), [true, false, true]);
        assert_eq!(
            own.storage_requirements(),
            BTreeSet::from(["storage.local"])
        );
    }
}
