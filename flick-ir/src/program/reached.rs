//! The modules a program runs: each module of its own, and each built-in
//! module the host added that a module it runs refers to. A built-in module
//! no such module refers to is unused code, so its storage operations demand
//! no capability of the backend.

use std::collections::{HashMap, HashSet};
use std::ptr;

use super::{ModuleRef, ModuleView, Program, ProgramView};
use crate::{Constraint, Expr, ExprKind, IrType, ItemKind, Module, Pat, Stmt};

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
        let builtin: Vec<bool> = modules.iter().map(|m| m.builtin).collect();
        let modules: Vec<ModuleRef<'_>> = modules.iter().map(|&m| m.into()).collect();
        reached_with_flags(&modules, &builtin, roots)
    }
}

impl ProgramView<'_> {
    /// Same runtime module reachability closure as [`Program::reached_from`],
    /// honoring each [`ModuleView`]'s `builtin` flag without cloning.
    pub fn reached_from<'a>(&self, roots: impl IntoIterator<Item = &'a str>) -> Vec<bool> {
        let modules: Vec<ModuleRef<'_>> = self.modules.iter().map(|m| m.module).collect();
        let builtin: Vec<bool> = self.modules.iter().map(|m| m.builtin).collect();
        reached_with_flags(&modules, &builtin, roots)
    }

    /// The module views reached by `roots`, in program order.
    #[must_use]
    pub fn reached_views<'a, 'r>(
        &'a self,
        roots: impl IntoIterator<Item = &'r str>,
    ) -> Vec<&'a ModuleView<'a>> {
        let used = self.reached_from(roots);
        self.modules
            .iter()
            .zip(used)
            .filter_map(|(view, live)| live.then_some(view))
            .collect()
    }
}

pub(super) fn reached_with_flags<'a>(
    modules: &[ModuleRef<'_>],
    builtin: &[bool],
    roots: impl IntoIterator<Item = &'a str>,
) -> Vec<bool> {
    let index: HashMap<&str, usize> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name(), i))
        .collect();
    let mut reached: Vec<bool> = builtin.iter().map(|&b| !b).collect();
    for name in roots {
        if let Some(&i) = index.get(name) {
            reached[i] = true;
        }
    }
    let mut pending: Vec<usize> = (0..reached.len()).filter(|&i| reached[i]).collect();
    while let Some(i) = pending.pop() {
        modules[i].each_run(&mut |name| {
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

impl Module {
    /// Calls `f` with every module name referenced anywhere in this module's IR:
    /// globals, dictionaries, constructors, services/effects, instances,
    /// re-exports, class constraints, and layout-relevant types.
    pub fn each_referenced_module(&self, f: &mut dyn FnMut(&str)) {
        for reexport in &self.exports.reexports {
            f(&reexport.module);
        }
        for decl in &self.types {
            for ctor in &decl.constructors {
                for constraint in &ctor.constraints {
                    constraint_referenced(constraint, f);
                }
            }
        }
        for item in &self.items {
            match &item.kind {
                ItemKind::Value {
                    dict_constraints,
                    body,
                    ..
                } => {
                    for constraint in dict_constraints {
                        constraint_referenced(constraint, f);
                    }
                    expr_referenced(body, f);
                }
                ItemKind::Destructure { pattern, body, .. } => {
                    pat_referenced(pattern, f);
                    expr_referenced(body, f);
                }
                ItemKind::Foreign(foreign) => {
                    if let Some(catch) = &foreign.catch {
                        expr_referenced(catch, f);
                    }
                }
                ItemKind::Constructor(c) => f(&c.module),
                ItemKind::Service { key, .. } => {
                    if let Some((module, _)) = key.rsplit_once('.') {
                        f(module);
                    }
                }
                ItemKind::Instance { info, methods } => {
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
                    if let Some((_, Some(ctors))) = &info.derived {
                        for c in ctors {
                            f(&c.module);
                        }
                    }
                    if let Some(generic) = &info.generic {
                        for (c, _) in &generic.cases {
                            f(&c.module);
                        }
                        f(&generic.inl.module);
                        f(&generic.inr.module);
                        f(&generic.con.module);
                        f(&generic.field.module);
                    }
                    for (_, body) in methods {
                        expr_referenced(body, f);
                    }
                }
            }
        }
        let mut seen_types: HashSet<usize> = HashSet::new();
        let mut type_stack: Vec<&IrType> = Vec::new();
        self.each_type_ref(&mut |ty| {
            type_stack.push(ty);
            while let Some(cur) = type_stack.pop() {
                if !seen_types.insert(ptr::from_ref(cur) as usize) {
                    continue;
                }
                match cur {
                    IrType::Named { module, .. } => f(module),
                    IrType::Forall { constraints, .. } => {
                        for constraint in constraints {
                            constraint_referenced(constraint, f);
                        }
                    }
                    _ => {}
                }
                cur.each_child(&mut |child| type_stack.push(child));
            }
        });
    }
}

fn constraint_referenced(constraint: &Constraint, f: &mut dyn FnMut(&str)) {
    f(&constraint.module);
    if let Some(quantified) = &constraint.quantified {
        for premise in &quantified.premises {
            constraint_referenced(premise, f);
        }
    }
}

fn expr_referenced(root: &Expr, f: &mut dyn FnMut(&str)) {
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
            ExprKind::Con(c) => f(&c.module),
            ExprKind::Perform { effect: key, .. } | ExprKind::ServiceTag(key) => {
                if let Some((module, _)) = key.rsplit_once('.') {
                    f(module);
                }
            }
            ExprKind::Handle(handler) => {
                for handled in &handler.effects {
                    if let Some((module, _)) = handled.effect.rsplit_once('.') {
                        f(module);
                    }
                }
                for arm in &handler.errors {
                    pat_referenced(&arm.pat, f);
                }
            }
            ExprKind::Match(_, arms) => {
                for arm in arms {
                    pat_referenced(&arm.pat, f);
                }
            }
            ExprKind::Lambda { params, .. } => {
                for param in params {
                    pat_referenced(&param.pat, f);
                }
            }
            ExprKind::Each { pat, .. } => pat_referenced(pat, f),
            ExprKind::Block(stmts, _) => {
                for stmt in stmts {
                    match stmt {
                        Stmt::Let { pat, .. } => pat_referenced(pat, f),
                        Stmt::Fun {
                            dict_constraints, ..
                        } => {
                            for constraint in dict_constraints {
                                constraint_referenced(constraint, f);
                            }
                        }
                        Stmt::Var { .. } | Stmt::Assign(..) | Stmt::Expr(_) => {}
                    }
                }
            }
            _ => {}
        }
        e.each_child(&mut |c| stack.push(c));
    }
}

fn pat_referenced(pat: &Pat, f: &mut dyn FnMut(&str)) {
    match pat {
        Pat::Con(c, items) => {
            f(&c.module);
            for item in items {
                pat_referenced(item, f);
            }
        }
        Pat::Tuple(items) | Pat::Or(items) => {
            for item in items {
                pat_referenced(item, f);
            }
        }
        Pat::List(items, rest) => {
            for item in items {
                pat_referenced(item, f);
            }
            if let Some(rest) = rest {
                pat_referenced(rest, f);
            }
        }
        Pat::Record(fields) => {
            for (_, item) in fields {
                pat_referenced(item, f);
            }
        }
        Pat::As(inner, _) => pat_referenced(inner, f),
        Pat::Wild | Pat::Bind(_) | Pat::Lit(_) => {}
    }
}

/// Each module `module` names in a global, a dictionary or a re-export.
pub(super) fn referred(module: &Module, f: &mut dyn FnMut(&str)) {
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
                optimize: None,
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
