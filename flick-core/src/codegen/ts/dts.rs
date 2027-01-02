//! `.d.ts` files of the public TypeScript interface (`--emit-dts`), and the
//! opt-in Promise façade of a module's runtime functions.

use std::collections::HashSet;
use std::fmt::Write;

use super::{Projection, Vars, generic, key};
use crate::codegen::exports::reexports;
use crate::codegen::names;
use crate::doc::format_for_display;
use crate::effects::bindings;
use crate::iface::{Decl, Export, Interface, Namespace};
use crate::types::{Form, Kind, Type, builtin_sources};
use flick_ir::Namespace as IrNamespace;

/// The declaration file of the module `projection` is for: its types and
/// each exported value, and the exports refused with the reason.
/// Whether `export` is a value of the module the file declares: not a
/// method, and not a constructor of a type the JS backend has its own of,
/// which is not in the backend's output.
fn declared_value(projection: &Projection, interface: &Interface, export: &Export) -> bool {
    let entity = &export.entity;
    let parent = (export.parent.as_deref())
        .and_then(|ty| interface.find(Namespace::Type, ty))
        .and_then(|ty| ty.definition.as_ref());
    matches!(entity.namespace, Namespace::Value | Namespace::Constructor)
        && entity.module == projection.module
        && export.decl != Decl::Method
        && !(entity.namespace == Namespace::Constructor
            && parent.is_some_and(|d| projection.native_on_js(d)))
}

pub fn declaration_file(
    projection: &Projection,
    interface: &Interface,
    path: &dyn Fn(&str) -> String,
) -> (String, Vec<(String, String)>) {
    let (types, mut refused) = projection.declarations(interface);
    let mut values = declared_values(projection, interface, &mut refused);
    // the key of each service, which TypeScript provides an implementation by
    for export in &interface.exports {
        if export.entity.namespace != Namespace::Type || export.entity.module != projection.module {
            continue;
        }
        // an effect has no Effect.ts service: only a service bridges
        let Some(Form::Service {
            params,
            operations,
            effect: false,
        }) = export.definition.as_ref().map(|d| &d.form)
        else {
            continue;
        };
        if !params.is_empty() {
            continue;
        }
        let name = &export.entity.name;
        let ops: Result<Vec<String>, String> = operations
            .iter()
            .map(|op| {
                Ok(format!(
                    "readonly {}: {}",
                    key(&op.name),
                    projection.value(&op.ty)?
                ))
            })
            .collect();
        match ops {
            Ok(ops) => {
                let service = if projection.rt {
                    "$Service"
                } else {
                    "$Context.Service"
                };
                values.push(format!(
                    "export declare const {}: {service}<{name}, {{ {} }}>;",
                    names::service(name),
                    ops.join("; ")
                ));
            }
            Err(reason) => refused.push((names::service(name), reason)),
        }
    }
    // dictionaries of instances without a context, for constrained functions
    for instance in &interface.instances {
        if instance.module != projection.module || !instance.vars.is_empty() {
            continue;
        }
        if let Ok(ty) = projection.ty(&instance.head, &Vars::new()) {
            let name = names::instance(&instance.name);
            values.push(format!("export declare const {name}: {ty};"));
        }
    }
    // a re-export names what the defining module's own file declares
    let value = |export: &Export| {
        let scheme = export.scheme.as_ref();
        scheme.is_some_and(|scheme| {
            Projection::for_runtime(
                &export.entity.module,
                projection.lookup,
                projection.package,
                projection.rt,
            )
            .value(scheme)
            .is_ok()
        })
    };
    let ty = |export: &Export| {
        (projection.lookup)(&export.entity.module).is_some_and(|interface| {
            Projection::for_runtime(
                &export.entity.module,
                projection.lookup,
                projection.package,
                projection.rt,
            )
            .declares(&interface, export)
        })
    };
    let (barrel, _) = reexports(&reexported(projection.module, interface, &value, &ty), path);
    let mut out = projection.imports(path);
    out.push('\n');
    for line in types.iter().chain(&values) {
        out.push_str(line);
        out.push('\n');
    }
    out.push_str(&barrel);
    (out, refused)
}

fn declared_values(
    projection: &Projection,
    interface: &Interface,
    refused: &mut Vec<(String, String)>,
) -> Vec<String> {
    let mut values = Vec::new();
    for export in &interface.exports {
        let entity = &export.entity;
        if !declared_value(projection, interface, export) {
            continue;
        }
        let Some(scheme) = &export.scheme else {
            continue;
        };
        match projection.value(scheme) {
            Ok(ty) => values.push(format!(
                "{}export declare const {}: {ty};",
                jsdoc(interface, &entity.name),
                names::ident(&entity.name)
            )),
            Err(reason) => refused.push((entity.name.clone(), reason)),
        }
    }
    values
}

/// The `///` comment of `name` as a `/** … */` above its declaration, with `*/`
/// escaped and its Markdown as written; empty without a comment.
pub fn jsdoc(interface: &Interface, name: &str) -> String {
    let Some(doc) = interface.docs.get(name) else {
        return String::new();
    };
    let doc = format_for_display(doc).replace("*/", "*\\/");
    if doc.trim().is_empty() {
        return String::new();
    }
    if !doc.contains('\n') {
        return format!("/** {doc} */\n");
    }
    let mut out = "/**\n".to_owned();
    for line in doc.lines() {
        out.push_str(if line.is_empty() { " *" } else { " * " });
        out.push_str(line);
        out.push('\n');
    }
    out + " */\n"
}

/// One function of the Promise façade: the export, how many arguments it
/// takes before it runs, and its TypeScript type.
pub struct Facade {
    pub name: String,
    pub arity: usize,
    pub ty: String,
}

impl Projection<'_> {
    /// The façade of `scheme`, a function whose first runtime arrow needs no
    /// service and comes after `closures` stages that only make closures:
    /// `(a, b, options?) => Promise<Result<A, E>>`.
    pub fn facade(&self, scheme: &Type, closures: usize) -> Result<(usize, String), String> {
        let (vars, constraints, mut ty) = match scheme {
            Type::Forall {
                vars,
                constraints,
                body,
            } => (vars.clone(), constraints.clone(), (**body).clone()),
            other => (Vec::new(), Vec::new(), other.clone()),
        };
        if constraints
            .iter()
            .any(|constraint| !constraint.spine().0.is_lang(super::Lang::Overlay))
        {
            return Err("a constrained function takes dictionaries".to_owned());
        }
        let mut scope = Vars::new();
        let mut generics = Vec::new();
        for b in &vars {
            match b.kind {
                Kind::Type | Kind::ErrorRow | Kind::ServiceRow => {
                    scope.insert(b.name.clone(), Some(generic(&b.name)));
                    generics.push((b.name.clone(), generic(&b.name)));
                }
                _ => return Err(format!("`{}` is a region or a capture row", b.name)),
            }
        }
        self.overlay_variables(&constraints, &mut scope, &mut generics)?;
        let mut params = Vec::new();
        loop {
            let Type::Fun {
                param_name,
                param,
                effects,
                stage,
                result,
            } = ty
            else {
                return Err("not a runtime function".to_owned());
            };
            params.push((param_name.0.map(String::from), self.ty(&param, &scope)?));
            if effects.is_some() || !stage.is_pure() {
                if params.len() > closures {
                    return Err("an earlier stage may do more than make a closure".to_owned());
                }
                let (services_row, error) = match effects {
                    Some(effects) => (
                        self.row(&effects.services, &scope)?,
                        self.row(&effects.errors, &scope)?,
                    ),
                    None => ("never".to_owned(), "never".to_owned()),
                };
                if services_row != "never" {
                    return Err(
                        "it needs services: provide them in a Flick function first".to_owned()
                    );
                }
                let value = self.ty(&result, &scope)?;
                let mut used = HashSet::from(["options".to_owned()]);
                let args: Vec<String> = params
                    .iter()
                    .enumerate()
                    .map(|(i, (name, p))| {
                        let base = name
                            .as_deref()
                            .map_or_else(|| format!("arg{i}"), names::ident);
                        let mut ident = base.clone();
                        let mut suffix = 1u32;
                        while !used.insert(ident.clone()) {
                            ident = format!("{base}{suffix}");
                            suffix += 1;
                        }
                        format!("{ident}: {p}")
                    })
                    .collect();
                let generics = if generics.is_empty() {
                    String::new()
                } else {
                    format!(
                        "<{}>",
                        generics
                            .iter()
                            .map(|(_, name)| name.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                };
                let ty = format!(
                    "{generics}({}, options?: {{ readonly signal?: AbortSignal }}) => Promise<$Result.Result<{value}, {error}>>",
                    args.join(", ")
                );
                return Ok((params.len(), ty));
            }
            ty = *result;
        }
    }
}

/// The JS and `.d.ts` of the Promise façade over `module_js` (the module's
/// import specifier from the façade), for `facades`.
pub fn facade_files(
    projection: &Projection,
    module_js: &str,
    facades: &[Facade],
    path: &dyn Fn(&str) -> String,
) -> (String, String) {
    let runtime = if projection.rt {
        bindings::NATIVE_ENTRY
    } else {
        super::EFFECT_RUNTIME
    };
    let mut js = format!(
        "import {{ promiseFacade }} from \"{runtime}\";\nimport * as $m from {};\n\n",
        names::string(module_js)
    );
    let mut dts = projection.imports(path);
    dts.push('\n');
    for f in facades {
        let name = names::ident(&f.name);
        let _ = writeln!(
            js,
            "export const {name} = promiseFacade($m.{name}, {});",
            f.arity
        );
        let _ = writeln!(dts, "export declare const {name}: {};", f.ty);
    }
    (js, dts)
}

/// What the module `module` exports of other modules and declares in
/// TypeScript: a value or constructor `value` lets through, a type `ty` does.
fn reexported<'i>(
    module: &str,
    interface: &'i Interface,
    value: &dyn Fn(&Export) -> bool,
    ty: &dyn Fn(&Export) -> bool,
) -> Vec<(&'i str, IrNamespace, &'i str)> {
    if builtin_sources().iter().any(|(name, _)| *name == module) {
        return Vec::new();
    }
    (interface.exports.iter())
        .filter(|e| e.entity.module != module)
        .filter_map(|e| {
            let namespace = match e.entity.namespace {
                Namespace::Value | Namespace::Constructor
                    if matches!(e.decl, Decl::Method | Decl::Blocked) || !value(e) =>
                {
                    return None;
                }
                Namespace::Value => IrNamespace::Value,
                Namespace::Constructor => IrNamespace::Constructor,
                Namespace::Type if ty(e) => IrNamespace::Type,
                Namespace::Type => return None,
            };
            Some((e.entity.module.as_str(), namespace, e.entity.name.as_str()))
        })
        .collect()
}
