//! Type declaration index and well-formedness / declaration checks.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use super::Validator;
use crate::storage::malformed_storage_type;
use crate::{
    BUFFER_POOL_MODULE, Constraint, Constructor, ConstructorDecl, IrType, Item, ItemKind, Lang,
    Module, ModuleRef, ProgramView, TypeDecl, TypeRef, cmp_utf16,
};

/// Declared type parameters and body type of a top-level value or foreign.
type GlobalScheme<'p> = (&'p [String], Option<&'p TypeRef>);

/// Declaration index across all modules of a `Program`. What a module
/// declares is read when something names the module.
pub(super) struct TypeIndex<'p> {
    modules: BTreeMap<&'p str, (ModuleRef<'p>, OnceLock<Declared>)>,
    pub lang: BTreeMap<Lang, (&'p str, &'p str)>,
    /// Whether the built-in `BufferPool` module is in the program or, as
    /// an external module, beside it.
    pub buffer_pool: bool,
}

/// The places of what one module declares, by name; of two that share a name
/// the later one counts.
struct Declared {
    types: Vec<usize>,
    /// Of a type and a constructor in it.
    constructors: Vec<(usize, usize)>,
    /// Of the items that are values, foreign ones too.
    globals: Vec<usize>,
}

impl Declared {
    fn of(module: &Module) -> Self {
        let mut types: Vec<usize> = (0..module.types.len()).collect();
        types.sort_by_key(|&at| &module.types[at].name);
        let mut constructors: Vec<_> = (module.types.iter().enumerate())
            .flat_map(|(at, decl)| (0..decl.constructors.len()).map(move |ctor| (at, ctor)))
            .collect();
        constructors.sort_by_key(|&at| constructor_name(module, at));
        let mut globals: Vec<usize> = (0..module.items.len())
            .filter(|&at| global_name(&module.items[at]).is_some())
            .collect();
        globals.sort_by_key(|&at| global_name(&module.items[at]));
        Self {
            types,
            constructors,
            globals,
        }
    }
}

fn constructor_name(module: &Module, (ty, ctor): (usize, usize)) -> (&str, &str) {
    let decl = &module.types[ty];
    (&decl.name, &decl.constructors[ctor].name)
}

fn global_name(item: &Item) -> Option<&str> {
    match &item.kind {
        ItemKind::Value { name, .. } => Some(name),
        ItemKind::Foreign(f) => Some(&f.name),
        _ => None,
    }
}

/// The last of the `sorted` places whose name is `name`.
fn last_of<T: Copy, N: Ord>(sorted: &[T], name: &N, name_of: impl Fn(T) -> N) -> Option<T> {
    let after = sorted.partition_point(|&at| name_of(at) <= *name);
    let at = *sorted.get(after.checked_sub(1)?)?;
    (name_of(at) == *name).then_some(at)
}

impl<'p> TypeIndex<'p> {
    fn declared(&self, module: &str) -> Option<(&'p Module, &Declared)> {
        let (module, declared) = self.modules.get(module)?;
        let module = module.read();
        Some((module, declared.get_or_init(|| Declared::of(module))))
    }

    pub(super) fn type_decl(&self, module: &str, name: &str) -> Option<&'p TypeDecl> {
        let (module, declared) = self.declared(module)?;
        let at = last_of(&declared.types, &name, |at| module.types[at].name.as_str())?;
        Some(&module.types[at])
    }

    /// The declaration of a constructor and of its type.
    pub(super) fn constructor(
        &self,
        c: &Constructor,
    ) -> Option<(&'p TypeDecl, &'p ConstructorDecl)> {
        let (module, declared) = self.declared(&c.module)?;
        let name = (c.ty.as_str(), c.name.as_str());
        let (ty, ctor) = last_of(&declared.constructors, &name, |at| {
            constructor_name(module, at)
        })?;
        let decl = &module.types[ty];
        Some((decl, &decl.constructors[ctor]))
    }

    pub(super) fn global(&self, module: &str, name: &str) -> Option<GlobalScheme<'p>> {
        let (module, declared) = self.declared(module)?;
        let at = last_of(&declared.globals, &Some(name), |at| {
            global_name(&module.items[at])
        })?;
        match &module.items[at].kind {
            ItemKind::Value {
                type_params, ty, ..
            } => Some((type_params, ty.as_ref())),
            ItemKind::Foreign(f) => Some((&f.type_params, f.ty.as_ref())),
            _ => None,
        }
    }

    pub(super) fn build_view(program: &'p ProgramView<'p>) -> TypeIndex<'p> {
        let modules = (program.modules.iter())
            .map(|view| (view.module.name(), (view.module, OnceLock::new())))
            .collect();
        let mut lang = BTreeMap::new();
        for item in &program.lang {
            if let Some(role) = Lang::from_name(&item.lang) {
                lang.insert(role, (item.module.as_str(), item.name.as_str()));
            }
        }
        let buffer_pool = (program.modules.iter())
            .any(|view| view.builtin && view.module.name() == BUFFER_POOL_MODULE);
        TypeIndex {
            modules,
            lang,
            buffer_pool,
        }
    }

    pub(super) fn lang_con(&self, role: Lang) -> (&str, &str) {
        if let Some(&pair) = self.lang.get(&role) {
            return pair;
        }
        match role {
            Lang::Int => ("Prelude", "Int"),
            Lang::Int8 => ("Prelude", "Int8"),
            Lang::Int16 => ("Prelude", "Int16"),
            Lang::Int64 => ("Prelude", "Int64"),
            Lang::UInt8 => ("Prelude", "UInt8"),
            Lang::UInt16 => ("Prelude", "UInt16"),
            Lang::UInt32 => ("Prelude", "UInt32"),
            Lang::UInt64 => ("Prelude", "UInt64"),
            Lang::Float => ("Prelude", "Float"),
            Lang::Float32 => ("Prelude", "Float32"),
            Lang::BigInt => ("Prelude", "BigInt"),
            Lang::String => ("Prelude", "String"),
            Lang::Bool => ("Prelude", "Bool"),
            Lang::Unit => ("Prelude", "Unit"),
            Lang::Never => ("Prelude", "Never"),
            Lang::Errors => ("Prelude", "Errors"),
            Lang::ServiceImpl => ("Prelude", "ServiceImpl"),
            Lang::List => ("Prelude", "List"),
            _ => ("Prelude", ""),
        }
    }

    pub(super) fn is_lang_con(&self, ty: &IrType, role: Lang) -> bool {
        let (module, name) = self.lang_con(role);
        !name.is_empty() && ty.as_bare_con() == Some((module, name))
    }

    /// The arguments of `ty` when it is the type `name` of the built-in
    /// `BufferPool` module.
    pub(super) fn pool_type<'a>(&self, ty: &'a IrType, name: &str) -> Option<&'a [TypeRef]> {
        match ty {
            IrType::Named {
                module,
                name: n,
                args,
            } if self.buffer_pool && module == BUFFER_POOL_MODULE && n == name => Some(args),
            _ => None,
        }
    }

    pub(super) fn is_lang_named<'a>(&self, ty: &'a IrType, role: Lang) -> Option<&'a [TypeRef]> {
        let (module, name) = self.lang_con(role);
        match ty {
            IrType::Named {
                module: m,
                name: n,
                args,
            } if !name.is_empty() && m == module && n == name => Some(args),
            _ => None,
        }
    }
}

pub(super) fn has_dups(names: &[String]) -> bool {
    let mut seen = BTreeSet::new();
    names.iter().any(|n| !seen.insert(n.as_str()))
}

impl Validator<'_> {
    pub(super) fn check_module_decls(&mut self, module: &Module) {
        for preamble in &module.preambles {
            self.span(preamble.span);
        }
        for export in &module.exports.host {
            self.span(export.span);
            let exists = module.items.iter().any(|item| match &item.kind {
                ItemKind::Value { name, .. } => name == &export.name,
                ItemKind::Foreign(f) => f.name == export.name,
                _ => false,
            });
            if !exists {
                self.problems.push(format!(
                    "`{}` host export `{}` names missing value `{}`",
                    module.name, export.export_name, export.name
                ));
            }
        }
        for demand in &module.exports.no_alloc {
            self.span(demand.span);
            let exists = module.items.iter().any(|item| match &item.kind {
                ItemKind::Value { name, .. } => *name == demand.item,
                ItemKind::Foreign(f) => f.name == demand.item,
                _ => false,
            });
            if !exists {
                self.problems.push(format!(
                    "`{}` demands no allocation of missing value `{}`",
                    module.name, demand.item
                ));
            }
        }
        let mut seen = BTreeSet::new();
        for decl in &module.types {
            if !seen.insert(decl.name.as_str()) {
                self.problems.push(format!(
                    "`{}` declares type `{}` twice",
                    module.name, decl.name
                ));
            }
            if has_dups(&decl.params) {
                self.problems.push(format!(
                    "`{}` type `{}` has duplicate type parameters",
                    module.name, decl.name
                ));
            }
            if let Some(alias) = &decl.alias {
                let bound: BTreeSet<&str> = decl.params.iter().map(String::as_str).collect();
                self.check_type_wf(alias, Some(&bound));
            }
            for ctor in &decl.constructors {
                self.check_ctor_decl(decl, ctor);
            }
        }
    }

    fn check_ctor_decl(&mut self, decl: &TypeDecl, ctor: &ConstructorDecl) {
        let module = self.module;
        if has_dups(&ctor.type_params) {
            self.problems.push(format!(
                "`{module}` constructor `{}` has duplicate type parameters",
                ctor.name
            ));
        }
        let bound: BTreeSet<&str> = ctor.type_params.iter().map(String::as_str).collect();
        for ex in &ctor.existentials {
            if !bound.contains(ex.as_str()) {
                self.problems.push(format!(
                    "`{module}` constructor `{}` lists existential `{ex}` not in `type_params`",
                    ctor.name
                ));
            }
        }
        for c in &ctor.constraints {
            self.check_constraint_wf(c, Some(&bound));
        }
        for f in &ctor.fields {
            self.check_type_wf(f, Some(&bound));
        }
        if let Some(res) = &ctor.result_args {
            if res.len() != decl.params.len() {
                self.problems.push(format!(
                    "`{module}` constructor `{}` has {} result type arguments, expected {} for `{}`",
                    ctor.name,
                    res.len(),
                    decl.params.len(),
                    decl.name
                ));
            }
            for a in res {
                self.check_type_wf_inner(a, Some(&bound), true);
            }
        }
        if let Some(labels) = &ctor.record {
            let valid = ctor.fields.len() == 1
                && matches!(
                    &*ctor.fields[0],
                    IrType::Record { fields, tail: None }
                        if fields.len() == labels.len()
                            && fields.iter().zip(labels).all(|((f, _), l)| f == l)
                );
            if !valid {
                self.problems.push(format!(
                    "`{module}` constructor `{}` record labels do not match its single closed-record field type",
                    ctor.name
                ));
            }
        }
    }

    pub(super) fn check_type_wf(&mut self, ty: &IrType, bound: Option<&BTreeSet<&str>>) {
        self.check_type_wf_inner(ty, bound, false);
    }

    pub(super) fn check_type_wf_arg(&mut self, ty: &IrType, bound: Option<&BTreeSet<&str>>) {
        self.check_type_wf_inner(ty, bound, true);
    }

    /// Checks the type arguments of `c`, under its own binders when it is
    /// quantified, and those of its premises.
    fn check_constraint_wf(&mut self, c: &Constraint, bound: Option<&BTreeSet<&str>>) {
        let Some(q) = &c.quantified else {
            for a in &c.args {
                self.check_type_wf_inner(a, bound, true);
            }
            return;
        };
        if has_dups(&q.vars) {
            let module = self.module;
            self.problems.push(format!(
                "`{module}` quantified constraint `{c}` repeats a type variable"
            ));
        }
        let extended = bound.map(|b| {
            let mut next = b.clone();
            next.extend(q.vars.iter().map(String::as_str));
            next
        });
        for p in &q.premises {
            self.check_constraint_wf(p, extended.as_ref());
        }
        for a in &c.args {
            self.check_type_wf_inner(a, extended.as_ref(), true);
        }
    }

    #[allow(clippy::too_many_lines)]
    fn check_type_wf_inner(
        &mut self,
        ty: &IrType,
        bound: Option<&BTreeSet<&str>>,
        allow_partial: bool,
    ) {
        let module = self.module;
        match ty {
            IrType::Named {
                module: m,
                name,
                args,
            } => {
                if malformed_storage_type(ty) {
                    self.problems
                        .push(format!("`{module}` malformed storage type evidence `{ty}`"));
                }
                if let Some(decl) = self.types.type_decl(m, name) {
                    let bad = if allow_partial {
                        args.len() > decl.params.len()
                    } else {
                        args.len() != decl.params.len()
                    };
                    if bad {
                        self.problems.push(format!(
                            "`{module}` applies type `{m}.{name}` to {} type argument(s), expected {}",
                            args.len(),
                            decl.params.len()
                        ));
                    }
                }
                for a in args {
                    self.check_type_wf_inner(a, bound, true);
                }
            }
            IrType::Var(v) => {
                if v.is_empty() {
                    self.problems
                        .push(format!("`{module}` has an empty type variable name"));
                } else if let Some(bound) = bound
                    && !bound.contains(v.as_str())
                {
                    self.problems.push(format!(
                        "`{module}` type declaration uses unbound type variable `{v}`"
                    ));
                }
            }
            IrType::App { head, args } => {
                if args.is_empty() {
                    self.problems.push(format!(
                        "`{module}` has a type application with no arguments"
                    ));
                }
                self.check_type_wf_inner(head, bound, true);
                for a in args {
                    self.check_type_wf_inner(a, bound, true);
                }
            }
            IrType::Fun { param, result, .. } => {
                self.check_type_wf_inner(param, bound, false);
                self.check_type_wf_inner(result, bound, false);
            }
            IrType::Tuple(items) => {
                for a in items {
                    self.check_type_wf_inner(a, bound, false);
                }
            }
            IrType::Record { fields, tail } => {
                for pair in fields.windows(2) {
                    let ord = cmp_utf16(&pair[0].0, &pair[1].0);
                    if ord.is_eq() {
                        self.problems.push(format!(
                            "`{module}` record type repeats field `{}`",
                            pair[0].0
                        ));
                    } else if ord.is_gt() {
                        self.problems.push(format!(
                            "`{module}` record type fields are not in canonical UTF-16 order (`{}` before `{}`)",
                            pair[0].0, pair[1].0
                        ));
                    }
                }
                for (_, t) in fields {
                    self.check_type_wf_inner(t, bound, false);
                }
                if let Some(t) = tail
                    && let Some(bound) = bound
                    && !bound.contains(t.as_str())
                {
                    self.problems.push(format!(
                        "`{module}` record type uses unbound tail variable `{t}`"
                    ));
                }
            }
            IrType::Forall {
                vars,
                constraints,
                body,
            } => {
                if has_dups(vars) {
                    self.problems
                        .push(format!("`{module}` forall repeats a type variable"));
                }
                let extended = bound.map(|b| {
                    let mut next = b.clone();
                    next.extend(vars.iter().map(String::as_str));
                    next
                });
                let inner = extended.as_ref();
                for c in constraints {
                    self.check_constraint_wf(c, inner);
                }
                self.check_type_wf_inner(body, inner, false);
            }
            IrType::Exists {
                binder,
                contract,
                body,
            } => {
                if binder.is_empty() {
                    self.problems
                        .push(format!("`{module}` existential type has empty binder"));
                }
                self.check_type_wf_inner(contract, bound, true);
                self.check_type_wf_inner(body, bound, false);
            }
        }
    }
}
