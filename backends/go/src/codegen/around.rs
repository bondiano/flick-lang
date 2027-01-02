//! The program around a module: what its optimization and specialization ask
//! of the other modules, one name at a time.

use std::cell::OnceCell;
use std::collections::{BTreeSet, HashMap, HashSet};

use flick_backend_support::reach;
use flick_backend_support::specialize::{Definitions, growing};
use flick_ir::{Expr, ExprKind, Item, ItemKind, Module, Param, TypeDecl};

use super::go_type::TypeDeclInfo;

pub(crate) trait Around: Definitions {
    /// Whether `module` is one of the program's, not a built-in one.
    fn is_own(&self, module: &str) -> bool;
    fn type_info(&self, module: &str, name: &str) -> Option<TypeDeclInfo<'_>>;
    /// The labels of the record the constructor `name` is declared over.
    fn record_labels(&self, module: &str, name: &str) -> Option<&[String]>;
    /// The parameters and the code of a function, which its item may lack.
    fn function(&self, module: &str, name: &str) -> Option<(&[Param], &Expr)> {
        lambda(self.item(module, name)?)
    }
}

/// The parameters and the body of the function `item`.
pub(crate) fn lambda(item: &Item) -> Option<(&[Param], &Expr)> {
    let ItemKind::Value { body, .. } = &item.kind else {
        return None;
    };
    match &body.kind {
        ExprKind::Lambda { params, body } => Some((params, body)),
        _ => None,
    }
}

/// The types of `module` whose constructors are not among its items.
pub(crate) fn native_types(module: &Module) -> HashSet<&str> {
    let constructed: HashSet<&str> = (module.items.iter())
        .filter_map(|item| match &item.kind {
            ItemKind::Constructor(c) => Some(&*c.ty),
            _ => None,
        })
        .collect();
    (module.types.iter())
        .filter(|decl| !decl.constructors.is_empty() && !constructed.contains(&*decl.name))
        .map(|decl| &*decl.name)
        .collect()
}

/// The modules of a program that is there as a whole.
pub(crate) struct Whole<'a> {
    modules: HashMap<&'a str, OfModule<'a>>,
}

struct OfModule<'a> {
    module: &'a Module,
    own: bool,
    items: HashMap<String, &'a Item>,
    types: HashMap<&'a str, TypeDeclInfo<'a>>,
    growing: OnceCell<BTreeSet<String>>,
}

impl<'a> Whole<'a> {
    pub(crate) fn new(own: &[&'a Module], builtins: &[&'a Module]) -> Self {
        let own = own.iter().map(|module| (*module, true));
        let mut modules = HashMap::new();
        for (module, own) in own.chain(builtins.iter().map(|module| (*module, false))) {
            modules
                .entry(&*module.name)
                .or_insert_with(|| OfModule::new(module, own));
        }
        Self { modules }
    }
}

impl<'a> OfModule<'a> {
    fn new(module: &'a Module, own: bool) -> Self {
        let named = |item| {
            reach::defined(item)
                .into_iter()
                .map(move |name| (name, item))
        };
        let native = native_types(module);
        let info = |decl: &'a TypeDecl| TypeDeclInfo {
            decl,
            own,
            package: module.package.as_deref(),
            native_repr: native.contains(&*decl.name),
        };
        Self {
            module,
            own,
            items: module.items.iter().flat_map(named).collect(),
            types: (module.types.iter())
                .map(|decl| (&*decl.name, info(decl)))
                .collect(),
            growing: OnceCell::new(),
        }
    }
}

impl Definitions for Whole<'_> {
    fn item(&self, module: &str, name: &str) -> Option<&Item> {
        self.modules.get(module)?.items.get(name).copied()
    }

    fn type_decl(&self, module: &str, name: &str) -> Option<&TypeDecl> {
        Some(self.type_info(module, name)?.decl)
    }

    fn grows(&self, module: &str, name: &str) -> bool {
        self.modules.get(module).is_some_and(|of| {
            let growing = of.growing.get_or_init(|| growing(of.module));
            growing.contains(name)
        })
    }
}

impl Around for Whole<'_> {
    fn is_own(&self, module: &str) -> bool {
        self.modules.get(module).is_some_and(|of| of.own)
    }

    fn type_info(&self, module: &str, name: &str) -> Option<TypeDeclInfo<'_>> {
        self.modules.get(module)?.types.get(name).copied()
    }

    fn record_labels(&self, module: &str, name: &str) -> Option<&[String]> {
        (self.modules.get(module)?.module.records)
            .get(name)
            .map(Vec::as_slice)
    }
}
