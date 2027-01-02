//! Whether a name means the same in two analyses: its checked definition is
//! equal up to where it stands and the names of what it binds, and so is
//! everything it reaches. What cannot be compared counts as different.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::iter::once;
use std::ptr;
use std::rc::Rc;

use flick_backend_support::reach::{self, Key};
use flick_ir::{
    Exports, ExprKind, FileId, Initialization, IrType, Item, ItemKind, Module, Param, Pat, Span,
    Stage, TypeRef,
};

use super::super::load::HostFiles;
use super::super::{Compiled, Definitions};
use super::captures::without_hidden_row;
use crate::api_diff::canonical;
use crate::iface::{Decl, Export, Interface, Namespace};
use crate::ir::NativeAlternative;
use crate::ir::identity::canonical_body;
use crate::ir::{Expr, LoweredContract};
use crate::types::{Form, Type};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Name {
    /// A value, a function of the host or an instance.
    Value(Key),
    /// A type, an effect or a class.
    Type(Key),
}

struct Side<'a> {
    definitions: &'a Definitions,
    modules: Vec<&'a Module>,
    /// Where each value is in `modules`.
    items: HashMap<Key, (usize, usize)>,
    /// A canonical body asks for the package of each module it names. The
    /// module says enough here, so each has the same one.
    origins: BTreeMap<String, String>,
}

/// What two analyses say of the same names.
pub(super) struct Identity<'a> {
    old: Side<'a>,
    new: Side<'a>,
    /// What each name reads directly, `None` when its definitions differ.
    compared: HashMap<Name, Option<Rc<HashSet<Name>>>>,
}

impl<'a> Identity<'a> {
    pub(super) fn new(old: &'a Definitions, new: &'a Definitions) -> Self {
        Self {
            old: Side::new(old),
            new: Side::new(new),
            compared: HashMap::new(),
        }
    }

    /// Whether the value `key` and everything it reaches are identical.
    pub(super) fn same_value(&mut self, key: &Key) -> bool {
        self.same(Name::Value(key.clone()))
    }

    fn same(&mut self, name: Name) -> bool {
        let mut pending = vec![name];
        let mut seen: HashSet<Name> = pending.iter().cloned().collect();
        while let Some(name) = pending.pop() {
            if !self.compared.contains_key(&name) {
                let reads = self.compare(&name).map(Rc::new);
                self.compared.insert(name.clone(), reads);
            }
            let Some(reads) = &self.compared[&name] else {
                return false;
            };
            pending.extend(reads.iter().filter(|r| seen.insert((*r).clone())).cloned());
        }
        true
    }

    /// Whether `old` and `new` have one type up to the names of its
    /// parameters, and the data types in it have the same constructors.
    pub(super) fn same_signature(&self, old: &Key, new: &Key) -> bool {
        let (Some(old), Some(new)) = (self.old.value(old), self.new.value(new)) else {
            return false;
        };
        if old.scheme != new.scheme {
            return false;
        }
        let mut seen = HashSet::new();
        let mut pending = vec![old];
        while let Some(export) = pending.pop() {
            for key in named(&export) {
                if self.shared(&key.0) || !seen.insert(key.clone()) {
                    continue;
                }
                let (old, new) = (self.old.type_of(&key), self.new.type_of(&key));
                if let (Some(old), Some(_)) = (&old, &new)
                    && matches!(old[0].decl, Decl::Service | Decl::Class)
                {
                    continue;
                }
                if old.clone().map(unordered) != new.map(unordered) {
                    return false;
                }
                pending.extend(old.into_iter().flatten());
            }
        }
        true
    }

    /// Whether two functions have one contract over the same types, and
    /// everything it reaches is identical. Their bodies are read only where a
    /// clause names the function itself.
    pub(super) fn same_contract(&mut self, old: &Key, new: &Key) -> bool {
        let (Some(from), Some(to)) = (self.old.contract(old), self.new.contract(new)) else {
            return false;
        };
        self.same_signature(old, new)
            && self.same_code(&from, &to)
            && code_reads(&[to]).into_iter().all(|name| self.same(name))
    }

    /// Whether two modules with parameters are identical with all they import,
    /// or `None` when they are none. Such a module has no definition in the IR,
    /// only where it is applied.
    // shortcut: a comment in it makes it another, until templates have an IR
    pub(super) fn same_template(&mut self, old: &str, new: &str) -> Option<bool> {
        let (from, to) = (self.old.compiled(old), self.new.compiled(new));
        let template = |module: Option<&'a Compiled>| module?.interface.template.as_ref();
        if let (None, None) = (template(from), template(to)) {
            return None;
        }
        let (files, others) = self.host_files();
        let same = old == new
            && template(from) == template(to)
            && template(to).is_none_or(|to| files.same_in(others, new, &to.source));
        let imports = from.into_iter().flat_map(|module| &module.imports);
        Some(same && imports.clone().all(|import| self.same_module(import)))
    }

    fn same_module(&mut self, module: &str) -> bool {
        if self.shared(module) {
            return true;
        }
        if let Some(same) = self.same_template(module, module) {
            return same;
        }
        let names = self.old.names(module);
        names == self.new.names(module) && names.into_iter().all(|name| self.same(name))
    }

    /// Whether `old` or `new`, each in its own revision, reaches code of a
    /// package that the target's package manager installs.
    pub(super) fn reaches_installed(&self, old: &Key, new: &Key) -> bool {
        self.old.reaches_installed(old) || self.new.reaches_installed(new)
    }

    /// Whether both revisions have `module` from the one library of this
    /// compiler. Such a module refers to none of a project.
    fn shared(&self, module: &str) -> bool {
        let (old, new) = (self.old.definitions, self.new.definitions);
        ptr::eq(old.builtins, new.builtins) && self.old.builtin(module).is_some()
    }

    fn compare(&self, name: &Name) -> Option<HashSet<Name>> {
        let (Name::Value(key) | Name::Type(key)) = name;
        if self.shared(&key.0) {
            return Some(HashSet::new());
        }
        match name {
            Name::Value(_) => {
                let (old, new) = (self.old.code(key)?, self.new.code(key)?);
                let targets = |side: &Side<'a>| side.natives(key).map(|native| &native.conditions);
                let same = old.len() == new.len()
                    && targets(&self.old) == targets(&self.new)
                    && (old.iter().zip(&new)).all(|(old, new)| self.same_code(old, new));
                (same && self.same_host_file(&new)).then(|| code_reads(&new))
            }
            Name::Type(_) => {
                let (old, new) = (self.old.type_of(key), self.new.type_of(key));
                (old == new).then(|| type_reads(new.as_deref()))
            }
        }
    }

    /// Whether both revisions have the same file for the binding in `code`,
    /// which is that of both.
    fn same_host_file(&self, code: &[Module]) -> bool {
        let (files, others) = self.host_files();
        code.iter().all(|module| match &module.items[0].kind {
            ItemKind::Foreign(foreign) => {
                (foreign.binding.from()).is_none_or(|path| files.same(others, &module.name, path))
            }
            _ => true,
        })
    }

    fn host_files(&self) -> (&'a HostFiles, &'a HostFiles) {
        (
            &self.old.definitions.host_files,
            &self.new.definitions.host_files,
        )
    }

    /// Equal as they are, or in the form that forgets the names of locals.
    fn same_code(&self, old: &Module, new: &Module) -> bool {
        let canonical =
            |side: &Side, module: &Module| canonical_body(&module.items[0], &side.origins);
        old == new
            || (canonical(&self.old, old).zip(canonical(&self.new, new)))
                .is_some_and(|(old, new)| old.bytes() == new.bytes())
    }
}

impl<'a> Side<'a> {
    fn new(definitions: &'a Definitions) -> Self {
        let own = definitions.compilation.modules.iter().map(|m| &*m.ir);
        let modules: Vec<&Module> = own.chain(&definitions.builtins.modules).collect();
        Self {
            definitions,
            items: reach::index(&modules),
            origins: (modules.iter())
                .map(|m| (m.name.clone(), String::new()))
                .collect(),
            modules,
        }
    }

    fn builtin(&self, module: &str) -> Option<usize> {
        (self.definitions.builtins.modules.iter()).position(|m| m.name == module)
    }

    /// The definition of a value, then its contract if it has one, each as a
    /// module of its own that does not say where they stand.
    fn code(&self, key: &Key) -> Option<Vec<Module>> {
        let &(module, item) = self.items.get(key)?;
        let module = self.modules[module];
        let mut code = vec![alone(module.items[item].clone(), module)];
        if self.definitions.has_contract(&key.0, &key.1) {
            code.push(self.contract(key)?);
        }
        let natives = self.natives(key).into_iter();
        let every = natives.flat_map(|n| n.clauses.iter().chain([&n.fallback]).flatten());
        code.extend(every.map(|item| alone(item.clone(), module)));
        Some(code)
    }

    /// The contract of a value, as [`Self::code`] has it.
    fn contract(&self, key: &Key) -> Option<Module> {
        let (module, _) = self.items.get(key)?;
        let checked = self.definitions.contract(&key.0, &key.1)?;
        Some(alone(clauses(&checked.contract), self.modules[*module]))
    }

    /// The clauses of a built-in value for the host, and its body. The IR has
    /// only what the default target takes of them.
    fn natives(&self, (module, name): &Key) -> Option<&'a NativeAlternative> {
        let alternatives = (self.definitions.builtins.alternatives).get(self.builtin(module)?)?;
        alternatives.iter().find(|native| native.replaces(name))
    }

    fn compiled(&self, module: &str) -> Option<&'a Compiled> {
        let mut modules = self.definitions.compilation.modules.iter();
        modules.find(|m| m.name == module)
    }

    /// Everything `module` defines.
    fn names(&self, module: &str) -> HashSet<Name> {
        let values = self.items.keys().filter(|key| key.0 == module).cloned();
        let types = self
            .declarations(module)
            .into_iter()
            .flat_map(|d| &d.exports);
        let types = types.filter(|e| e.entity.namespace == Namespace::Type);
        (values.map(Name::Value))
            .chain(types.map(|e| Name::Type((module.to_owned(), e.entity.name.clone()))))
            .collect()
    }

    fn declarations(&self, module: &str) -> Option<&'a Interface> {
        match self.compiled(module) {
            Some(own) => Some(&own.declarations),
            None => Some(&self.definitions.builtins.declarations[self.builtin(module)?]),
        }
    }

    fn value(&self, (module, name): &Key) -> Option<Export> {
        let found = self.declarations(module)?.find(Namespace::Value, name)?;
        Some(canonical(found))
    }

    /// A type, then its constructors or the methods of its class.
    fn type_of(&self, (module, name): &Key) -> Option<Vec<Export>> {
        let declarations = self.declarations(module)?;
        let found = declarations.find(Namespace::Type, name)?;
        let all = once(found).chain(declarations.members(name)).cloned();
        let compared = all.map(|mut export| {
            if export.entity.namespace == Namespace::Constructor {
                export.scheme = export.scheme.as_ref().map(without_hidden_row);
            }
            canonical(&export)
        });
        Some(compared.collect())
    }

    fn reads(&self, name: &Name) -> HashSet<Name> {
        match name {
            Name::Value(key) => code_reads(&self.code(key).unwrap_or_default()),
            Name::Type(key) => type_reads(self.type_of(key).as_deref()),
        }
    }

    fn reaches_installed(&self, key: &Key) -> bool {
        let mut pending = vec![Name::Value(key.clone())];
        let mut seen: HashSet<Name> = pending.iter().cloned().collect();
        while let Some(name) = pending.pop() {
            let (Name::Value((module, _)) | Name::Type((module, _))) = &name;
            if self.installed(module) {
                return true;
            }
            // the standard library reaches nothing but itself
            if self.builtin(module).is_none() {
                let reads = self.reads(&name).into_iter();
                pending.extend(reads.filter(|read| seen.insert(read.clone())));
            }
        }
        false
    }

    /// Every package has its modules under its name, and only a library of
    /// Flick is among the libraries.
    fn installed(&self, module: &str) -> bool {
        let package = self.compiled(module).and_then(|m| m.package.as_ref());
        let mut libraries = self.definitions.compilation.libraries.iter();
        package.is_some_and(|package| libraries.all(|(name, _)| name != package))
    }
}

/// `item` of `module` as a whole module that has no place in a source.
fn alone(item: Item, module: &Module) -> Module {
    let foreign = matches!(item.kind, ItemKind::Foreign(_));
    let mut alone = Module {
        name: module.name.clone(),
        items: vec![item],
        types: Vec::new(),
        preambles: if foreign {
            module.preambles.clone()
        } else {
            Vec::new()
        },
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
        builtin: false,
    };
    alone.each_span_mut(&mut |span| *span = Span::new(FileId::default(), 0, 0));
    if let ItemKind::Instance { info, .. } = &mut alone.items[0].kind {
        info.span = (0, 0);
    }
    alone
}

/// The clauses of a contract as a function of the parameters.
fn clauses(contract: &LoweredContract) -> Item {
    let at = |kind| Expr::new(kind, contract.contract_span);
    let all = |clauses: &[(Expr, Span)]| {
        at(ExprKind::Tuple(
            clauses.iter().map(|(clause, _)| clause.clone()).collect(),
        ))
    };
    let params = (contract.params.iter())
        .map(|name| Param {
            pat: Pat::Bind(name.clone()),
            stage: Stage::Pure,
            ty: None,
            binder_types: Vec::new(),
        })
        .collect();
    let both = ExprKind::Tuple(vec![all(&contract.requires), all(&contract.ensures)]);
    Item {
        kind: ItemKind::Value {
            name: String::new(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: None,
            inline: None,
            optimize: None,
            body: at(ExprKind::Lambda {
                params,
                body: Box::new(at(both)),
            }),
        },
        span: contract.decl_span,
    }
}

/// Every top-level name in `code`.
fn code_reads(code: &[Module]) -> HashSet<Name> {
    let mut values = Vec::new();
    let mut types = Vec::new();
    for module in code {
        let item = &module.items[0];
        reach::uses(item, &mut values);
        module.each_type_ref(&mut |ty| types_in(ty, &mut types));
        match &item.kind {
            ItemKind::Value {
                dict_constraints, ..
            } => {
                types
                    .extend((dict_constraints.iter()).map(|c| (c.module.clone(), c.class.clone())));
            }
            ItemKind::Instance { info, .. } => types.push(info.class.clone()),
            _ => {}
        }
        let effect = |key: &str| {
            key.rsplit_once('.')
                .map(|(m, e)| (m.to_owned(), e.to_owned()))
        };
        item.each_body(&mut |body| {
            body.walk_preorder(&mut |expr| match &expr.kind {
                ExprKind::Con(c) => types.push((c.module.clone(), c.ty.clone())),
                ExprKind::Perform { effect: key, .. } | ExprKind::ServiceTag(key) => {
                    types.extend(effect(key));
                }
                ExprKind::Handle(handler) => {
                    types.extend(handler.effects.iter().filter_map(|h| effect(&h.effect)));
                }
                _ => {}
            });
        });
    }
    (values.into_iter().map(Name::Value))
        .chain(types.into_iter().map(Name::Type))
        .collect()
}

fn types_in(ty: &TypeRef, out: &mut Vec<Key>) {
    if let IrType::Named { module, name, .. } = &**ty {
        out.push((module.clone(), name.clone()));
    }
    ty.each_child(&mut |child| types_in(child, out));
}

fn type_reads(declared: Option<&[Export]>) -> HashSet<Name> {
    (declared.into_iter().flatten().flat_map(named))
        .map(Name::Type)
        .collect()
}

/// The types a declaration names.
fn named(export: &Export) -> Vec<Key> {
    let mut out = Vec::new();
    let mut each = |ty: &Type| {
        ty.visit(&mut |part| {
            if let Type::Con { module, name } = part {
                out.push((module.to_string(), name.to_string()));
            }
        });
    };
    export.scheme.iter().for_each(&mut each);
    match export.definition.as_ref().map(|d| &d.form) {
        Some(Form::Alias { body, .. }) => each(body),
        Some(Form::Service { operations, .. }) => operations.iter().for_each(|o| each(&o.ty)),
        Some(Form::Class {
            supers,
            default_sigs,
            ..
        }) => (supers.iter())
            .chain(default_sigs.iter().map(|(_, ty)| ty))
            .for_each(each),
        _ => {}
    }
    out
}

/// The same type whatever the order in which it lists its constructors.
fn unordered(mut declared: Vec<Export>) -> Vec<Export> {
    for export in &mut declared {
        if let Some(Form::Adt { constructors, .. }) =
            export.definition.as_mut().map(|d| &mut d.form)
        {
            constructors.sort();
        }
    }
    declared
}
