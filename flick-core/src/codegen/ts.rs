//! The TypeScript projection of Flick types: what generated TypeScript and
//! `.d.ts` files say about the exports of a module. The projection is
//! checked and limited: a type TypeScript cannot state faithfully (a
//! higher-kinded variable, a region, an open record) is refused with the
//! reason, never written as `any`.

use crate::effects::bindings;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};

use super::names;
use crate::iface::{Interface, Namespace};
use crate::syntax::ts_mark::{Form as TsForm, Import, Origin, Piece};
use crate::types::lang::{self, Lang};
use crate::types::{
    Elem, Form, Kind, ModuleRequirement, NativeOverrideEnv, Type, TypeDef, passes_dictionary,
};
use projections::Forms;

/// The runtime package generated code imports.
const EFFECT_RUNTIME: &str = bindings::ADAPTER_PREFIX;
const FLICK_RUNTIME: &str = "@flick-lang/runtime/rt/types";

/// The exports of the runtime the backend imports for what it writes
/// itself, under `$` and these names.
const OWN: [&str; 2] = ["Effect", "Result"];

/// The specifier a module writes for a file beside it, when nothing moves
/// the file: its own.
fn as_written(_: &str, spec: &str) -> String {
    spec.to_owned()
}

pub struct Projection<'a> {
    pub module: &'a str,
    /// The interface of a module, this one included.
    pub lookup: &'a dyn Fn(&str) -> Option<Interface>,
    /// The package of a module, for constructor ids and brands.
    pub package: &'a dyn Fn(&str) -> Option<String>,
    /// Other modules whose types are referenced.
    pub used: RefCell<BTreeSet<String>>,
    /// The exports the forms referenced name, each of a module's own
    /// with that module; in order, each once.
    imported: RefCell<Vec<(Import, String)>>,
    /// The forms of the modules asked about so far.
    forms: RefCell<Vec<(String, Forms)>>,
    /// The specifier `module` itself writes for a file `spec` names beside
    /// its source: a build may ship the file elsewhere.
    foreign: &'a dyn Fn(&str, &str) -> String,
    /// The projection of values compiled for Flick's own runtime.
    rt: bool,
    /// The environment the build selected `@native` clauses in; without one,
    /// the JS backend's default.
    natives: Option<&'a NativeOverrideEnv>,
}

impl<'a> Projection<'a> {
    /// With `natives` the environment the build selected `@native` clauses
    /// in, which says which types are the backend's own.
    #[must_use]
    pub fn selecting(self, natives: Option<&'a NativeOverrideEnv>) -> Self {
        Projection { natives, ..self }
    }

    /// With `foreign(module, spec)` the specifier `module` writes for a
    /// file its source names beside it.
    #[must_use]
    pub fn shipping(self, foreign: &'a dyn Fn(&str, &str) -> String) -> Self {
        Projection { foreign, ..self }
    }
}

/// Type parameters in scope: Flick name to TypeScript name; regions have
/// `None`, and capture rows specialize to the empty row (`never`).
type Vars = HashMap<String, Option<String>>;

impl Projection<'_> {
    pub fn new<'a>(
        module: &'a str,
        lookup: &'a dyn Fn(&str) -> Option<Interface>,
        package: &'a dyn Fn(&str) -> Option<String>,
    ) -> Projection<'a> {
        Self::for_runtime(module, lookup, package, false)
    }

    pub fn for_runtime<'a>(
        module: &'a str,
        lookup: &'a dyn Fn(&str) -> Option<Interface>,
        package: &'a dyn Fn(&str) -> Option<String>,
        rt: bool,
    ) -> Projection<'a> {
        Projection {
            module,
            lookup,
            package,
            used: RefCell::new(BTreeSet::new()),
            imported: RefCell::new(Vec::new()),
            forms: RefCell::new(Vec::new()),
            foreign: &as_written,
            rt,
            natives: None,
        }
    }

    /// The namespace alias a module's types are imported under.
    pub fn alias(module: &str) -> String {
        names::module_alias(module, 't')
    }

    /// JS supplies undefined when the caller omits its Unit argument.
    pub(super) fn parameter(
        &self,
        name: Option<&str>,
        t: &Type,
        vars: &Vars,
    ) -> Result<String, String> {
        let ty = self.ty(t, vars)?;
        let ident = name.map_or_else(|| "arg".to_owned(), names::ident);
        Ok(if ty == "undefined" {
            format!("{ident}?: undefined")
        } else {
            format!("{ident}: {ty}")
        })
    }

    /// The type of a value of type `scheme`.
    pub fn value(&self, scheme: &Type) -> Result<String, String> {
        self.value_in(&stages::exported(scheme), &Vars::new())
    }

    fn value_in(&self, scheme: &Type, outer: &Vars) -> Result<String, String> {
        let (vars, constraints, body) = match scheme {
            Type::Forall {
                vars,
                constraints,
                body,
            } => (vars.as_slice(), constraints.as_slice(), &**body),
            other => (&[][..], &[][..], other),
        };
        let mut scope = outer.clone();
        let mut generics: Vec<(String, String)> = Vec::new();
        for binder in vars {
            let erased = matches!(
                binder.kind,
                Kind::CaptureRow | Kind::Named { .. } | Kind::Symbol | Kind::Nat
            );
            let ts = match binder.kind {
                Kind::Type | Kind::ErrorRow | Kind::ServiceRow => Some(generic(&binder.name)),
                Kind::Region => None,
                _ if erased => Some("never".to_owned()),
                _ => {
                    return Err(format!(
                        "type variable `{}` of kind `{}` has no TypeScript form; export a concrete façade",
                        binder.name, binder.kind
                    ));
                }
            };
            if let Some(ts) = &ts
                && !erased
            {
                generics.push((binder.name.clone(), ts.clone()));
            }
            scope.insert(binder.name.clone(), ts);
        }
        self.overlay_variables(constraints, &mut scope, &mut generics)?;
        let body = uncaptured(body, &scope)?;
        let function = matches!(body, Type::Fun { .. }) || !constraints.is_empty();
        if !function {
            // a polymorphic constant: `forall a. List a` is `ReadonlyArray<never>`
            for binder in vars {
                if let Some(Some(ts)) = scope.get_mut(&binder.name) {
                    "never".clone_into(ts);
                }
            }
            generics.clear();
        }
        if constraints.iter().all(|c| !passes_dictionary(c)) && !generics.is_empty() {
            return self.staged(body, &scope, &generics);
        }
        let mut ty = self.ty(body, &scope)?;
        // all dictionaries come at once, before the first parameter, with every type parameter
        let mut dicts = Vec::new();
        for constraint in constraints {
            if passes_dictionary(constraint) {
                dicts.push(self.ty(constraint, &scope)?);
            }
        }
        if !dicts.is_empty() {
            let params: Vec<String> = dicts
                .iter()
                .enumerate()
                .map(|(i, d)| format!("dictionary{i}: {d}"))
                .collect();
            ty = format!("({}) => {ty}", params.join(", "));
        }
        if generics.is_empty() {
            Ok(ty)
        } else {
            let names: Vec<&str> = generics.iter().map(|(_, ts)| ts.as_str()).collect();
            Ok(format!("<{}>{ty}", names.join(", ")))
        }
    }

    pub fn ty(&self, t: &Type, vars: &Vars) -> Result<String, String> {
        match t {
            Type::Var(name) => match vars.get(name) {
                Some(Some(ts)) => Ok(ts.clone()),
                Some(None) => Err(format!(
                    "`{name}` is a region: scoped values have no bare TypeScript export"
                )),
                None => Ok(generic(name)),
            },
            Type::Con { .. } | Type::App { .. } => self.applied(t, vars),
            Type::Fun {
                param_name,
                param,
                effects,
                stage,
                result,
            } => {
                if effects.is_none() && stage.is_pure() && matches!(param.as_ref(), Type::Erased(_))
                {
                    return self.ty(result, vars);
                }
                let param = self.parameter(param_name.as_deref(), param, vars)?;
                let result = match (effects, stage) {
                    // a Sync function returns its value, read in the context the runtime set
                    (None, s) if s.is_pure() => self.ty(result, vars)?,
                    (None, _) => {
                        let a = self.ty(result, vars)?;
                        effect(&a, "never", "never", self.rt)
                    }
                    (Some(e), _) if e.sync => self.ty(result, vars)?,
                    (Some(e), _) => {
                        let a = self.ty(result, vars)?;
                        let e_row = self.row(&e.errors, vars)?;
                        let r_row = self.row(&e.services, vars)?;
                        effect(&a, &e_row, &r_row, self.rt)
                    }
                };
                Ok(format!("({param}) => {result}"))
            }
            Type::Tuple(items) => {
                let items: Result<Vec<String>, String> =
                    items.iter().map(|i| self.ty(i, vars)).collect();
                Ok(format!("readonly [{}]", items?.join(", ")))
            }
            Type::Record(row) => {
                if row.tail.is_some() {
                    return Err("an open record has no TypeScript form".to_owned());
                }
                let fields: Result<Vec<String>, String> = row
                    .entries
                    .iter()
                    .map(|(label, ty)| {
                        Ok(format!(
                            "readonly {}: {}",
                            key(&label.to_string()),
                            self.ty(ty, vars)?
                        ))
                    })
                    .collect();
                let fields = fields?;
                Ok(if fields.is_empty() {
                    "{}".to_owned()
                } else {
                    format!("{{ {} }}", fields.join("; "))
                })
            }
            Type::Captured { .. } | Type::Bounded { .. } => self.ty(uncaptured(t, vars)?, vars),
            Type::Forall { .. } => {
                let inner = self.value_in(t, vars)?;
                Ok(format!("({inner})"))
            }
            // TypeScript has no existential opener that preserves a fresh
            // abstract module identity. `unknown` keeps the exported value
            // present without claiming that its witness may be inspected.
            Type::Exists { .. } => Ok("unknown".to_owned()),
            Type::Row(_) | Type::Union(..) | Type::Without { .. } => self.row(t, vars),
            Type::Symbol(s) => Ok(names::string(s)),
            Type::Index(_) => Err("a type-level index has no TypeScript form".to_owned()),
            Type::Erased(_) => Err("an erased witness has no TypeScript form".to_owned()),
            Type::Meta(_) | Type::Skolem(_) | Type::Error => {
                Err("the type is not fully known".to_owned())
            }
        }
    }

    /// A service or error row as a union; the empty row is `never`.
    fn row(&self, t: &Type, vars: &Vars) -> Result<String, String> {
        let mut parts = Vec::new();
        self.row_parts(t, vars, &mut parts)?;
        Ok(if parts.is_empty() {
            "never".to_owned()
        } else {
            parts.join(" | ")
        })
    }

    fn row_parts(&self, t: &Type, vars: &Vars, out: &mut Vec<String>) -> Result<(), String> {
        match t {
            Type::Row(row) => {
                // TypeScript has no `Async`, `Alloc`, `State`, or `IO`: built-in
                // capability markers are erased from the Effect service union `R`.
                let keep = |(l, _): &&(Elem, Type)| {
                    !matches!(l, Elem::Live)
                        && lang::label(Lang::Async) != l.name()
                        && lang::label(Lang::AllocEffect) != l.name()
                        && lang::label(Lang::StateEffect) != l.name()
                        && lang::label(Lang::IoEffect) != l.name()
                };
                for (_, entry) in row.entries.iter().filter(keep) {
                    out.push(self.ty(entry, vars)?);
                }
                if let Some(tail) = &row.tail {
                    self.row_parts(tail, vars, out)?;
                }
                Ok(())
            }
            Type::Union(a, b) => {
                self.row_parts(a, vars, out)?;
                self.row_parts(b, vars, out)
            }
            // what a caller no longer owes is no part of what the value is
            Type::Without { row, .. } => self.row_parts(row, vars, out),
            other => {
                out.push(self.ty(other, vars)?);
                Ok(())
            }
        }
    }

    /// A named type applied to its arguments.
    fn applied(&self, t: &Type, vars: &Vars) -> Result<String, String> {
        let (head, args) = t.spine();
        let Type::Con { module, name } = head else {
            let shown = match head {
                Type::Var(v) => v.as_str(),
                _ => "a type",
            };
            return Err(format!(
                "`{shown}` is applied to a type: a higher-kinded type has no TypeScript form; export a concrete façade"
            ));
        };
        if let Some(shown) = self.module_or_dictionary(module, name, &args, vars)? {
            return Ok(shown);
        }
        if let Some(form) = self.form(module, name)?
            && let Some(projected) = self.native_applied(&form, module, &args, vars, name)?
        {
            return Ok(projected);
        }
        let def = self.definition(module, name)?;
        let params = params(&def.kind);
        let mut shown = Vec::new();
        let opaque_non_type = params
            .iter()
            .any(|k| !matches!(k, Kind::Type | Kind::ErrorRow | Kind::ServiceRow));
        for (kind, a) in params.iter().zip(&args) {
            match kind {
                Kind::Region | Kind::CaptureRow => {
                    return Err(format!(
                        "`{name}` holds a region: scoped values have no bare TypeScript export"
                    ));
                }
                Kind::ErrorRow | Kind::ServiceRow => shown.push(self.row(a, vars)?),
                Kind::Type => shown.push(self.ty(a, vars)?),
                // Data-kind and higher-kind arguments are erased because
                // `declare.rs` projects such types as non-generic brands.
                _ => {}
            }
        }
        if args.len() != params.len() {
            return Err(format!("`{name}` is not fully applied"));
        }
        if opaque_non_type {
            return Ok(self.qualified(module, name));
        }
        if let Form::Alias {
            params: names,
            body,
            opaque: false,
        } = &def.form
        {
            // declared as `export type`, once its body has a form
            let mut inner = vars.clone();
            for (n, a) in names.iter().zip(&shown) {
                inner.insert(n.clone(), Some(a.clone()));
            }
            self.ty(body, &inner)?;
        }
        Ok(format!(
            "{}{}",
            self.qualified(module, name),
            type_args(&shown)
        ))
    }

    fn module_or_dictionary(
        &self,
        module: &str,
        name: &str,
        args: &[&Type],
        vars: &Vars,
    ) -> Result<Option<String>, String> {
        if module == "Prelude" && name == "Module" {
            return match args {
                [signature] => self.module_value(signature).map(Some),
                _ => Err("`Module` needs one module contract".to_owned()),
            };
        }
        if let Some(class) = name.strip_suffix("$Dict") {
            let def = self.definition(module, class)?;
            if matches!(def.form, Form::Class { .. }) {
                let shown: Result<Vec<_>, _> = args.iter().map(|arg| self.ty(arg, vars)).collect();
                return Ok(Some(format!(
                    "{}{}",
                    self.qualified(module, class),
                    type_args(&shown?)
                )));
            }
        }
        Ok(None)
    }

    fn module_value(&self, signature: &Type) -> Result<String, String> {
        let Type::Con { module, name } = signature else {
            return Err("a module contract alias has no TypeScript projection".to_owned());
        };
        let def = self.definition(module, name)?;
        let Form::ModuleContract { requirements } = def.form else {
            return Err("`Module` argument is not a module contract".to_owned());
        };
        let mut subst = Vec::new();
        for requirement in &requirements {
            match requirement {
                ModuleRequirement::Type {
                    name,
                    manifest: Some(ty),
                    ..
                } => {
                    subst.push((name.clone(), ty.substitute(&subst)));
                }
                ModuleRequirement::Type {
                    name,
                    manifest: None,
                    ..
                } => {
                    return Err(format!(
                        "abstract type `{name}` in a module value has no faithful TypeScript projection"
                    ));
                }
                ModuleRequirement::Nominal {
                    name,
                    identity: Some(identity),
                    ..
                } => {
                    subst.push((name.clone(), Type::con(&identity.module, &identity.name)));
                }
                ModuleRequirement::Nominal {
                    name,
                    identity: None,
                    ..
                } => {
                    return Err(format!(
                        "abstract class or service `{name}` has no TypeScript projection"
                    ));
                }
                _ => {}
            }
        }
        let mut fields = Vec::new();
        for requirement in &requirements {
            if let ModuleRequirement::Value { name, ty } = requirement {
                fields.push(format!(
                    "readonly {}: {}",
                    key(name),
                    self.value(&ty.substitute(&subst))?
                ));
            }
        }
        Ok(if fields.is_empty() {
            "{}".to_owned()
        } else {
            format!("{{ {} }}", fields.join("; "))
        })
    }

    /// `T` of this module, `$t_A$B.T` of another.
    fn qualified(&self, module: &str, name: &str) -> String {
        if module == self.module {
            name.to_owned()
        } else {
            self.used.borrow_mut().insert(module.to_owned());
            format!("{}.{name}", Self::alias(module))
        }
    }

    fn definition(&self, module: &str, name: &str) -> Result<TypeDef, String> {
        let interface =
            (self.lookup)(module).ok_or_else(|| format!("module `{module}` is not known"))?;
        interface
            .find(Namespace::Type, name)
            .and_then(|e| e.definition.as_deref().cloned())
            .ok_or_else(|| format!("type `{name}` of `{module}` is not exported"))
    }
}

include!("ts/helpers.rs");
mod imports;
mod lang_forms;
mod native;
mod overlay;
mod projections;
mod typed;
pub use typed::{Typed, Typing};
#[cfg(all(test, feature = "native-js"))]
mod named_param_tests;
#[cfg(all(test, feature = "native-js"))]
mod native_tests;
#[cfg(all(test, feature = "native-js"))]
mod tests;
