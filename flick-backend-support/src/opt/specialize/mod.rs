//! Specialization over the closed numeric classes. A function called with
//! instances of `Numeric`, `Integer` or `Floating` gets a copy in the calling
//! module for them, whether it is of this module or another of the build,
//! and a method of a known numeric instance becomes the operator of its
//! type: the copy is then as plain as code written for that type, and small
//! enough to inline. The classes are closed, so the copies are finitely many.

pub(super) mod normalize;
mod operators;
pub(super) mod pure_effects;
pub(super) mod quantified;

use std::collections::{HashMap, HashSet};

#[cfg(feature = "typed-ir")]
use flick_ir::IrType;
use flick_ir::{Constraint, Dict, InlineHint, NoAlloc, Projection, Span, TypeRef};
use serde::{Deserialize, Serialize};

#[cfg(feature = "typed-ir")]
use operators::PRIMITIVE_TYPES;
use operators::known_with;
pub use operators::operator;
pub(super) use operators::{binary, instantiate, instantiate_with_instances, numeric_method};

use super::Generics;
use super::types::subst_types;
use super::walk::respan;
use crate::Known;
use crate::dict_norm::InstanceLookup;
#[cfg(all(test, feature = "typed-ir"))]
use crate::dict_norm::NoInstanceLookup;
use crate::ir::{Expr, ExprKind, Item, ItemKind, Lit, Module};

/// A generic function or method offered across modules: its quantified type
/// parameters, dictionary parameters, dictionary constraints, and body.
#[derive(Clone, Serialize, Deserialize)]
pub struct Generic {
    pub type_params: Vec<String>,
    pub dicts: Vec<String>,
    pub dict_constraints: Vec<Constraint>,
    pub body: Expr,
    /// The projection summary its module exports for it, in a version
    /// this crate reads.
    pub projection: Option<Projection>,
    /// Which parameters a function without a hint takes apart, when a call that
    /// names the case of one may take its code.
    pub cases: Vec<bool>,
    /// Its `@inline` hint, which a copy of it keeps; none when unannotated.
    pub inline: Option<InlineHint>,
    pub optimize: Option<flick_ir::OptimizeMode>,
    /// Where it is marked `@no_alloc`. A copy of it is marked too, as nothing
    /// may be left that calls the function itself.
    pub no_alloc: Option<Span>,
}

/// Where the function `name` of `module` is marked `@no_alloc`.
fn no_alloc(module: &Module, name: &str) -> Option<Span> {
    let mut marks = module.exports.no_alloc.iter();
    marks.find(|mark| mark.item == name).map(|mark| mark.span)
}

/// Marks the function `item` of `module` as `@no_alloc` at `span`, if there is one.
fn mark_no_alloc(module: &mut Module, item: &str, span: Option<Span>) {
    let item = item.to_owned();
    (module.exports.no_alloc).extend(span.map(|span| NoAlloc { item, span }));
}

/// A copy still to make, for `dicts`, named `copy`; one of another module
/// takes the place of its first call, `at`, as the source of its code.
struct Pending {
    generic: Generic,
    dicts: Vec<Dict>,
    subst: Vec<(String, TypeRef)>,
    remaining_params: Vec<String>,
    copy: String,
    at: Option<Span>,
}

/// Copies the generic functions `module` calls with numeric instances, its
/// own and those `generics` offers, until no call is left to copy for.
#[cfg(all(test, feature = "typed-ir"))]
pub(super) fn specialize(module: &mut Module, generics: Generics, lang: &Known<'_>) {
    let instances = normalize::CombinedInstanceLookup::new(module, &NoInstanceLookup);
    specialize_with_types(module, generics, lang, &instances, true, true);
}

fn collect_own_generics(module: &Module) -> HashMap<String, Generic> {
    module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Value {
                name,
                type_params,
                dicts,
                dict_constraints,
                inline,
                optimize,
                body,
                ..
            } if item.allows_optimization() && !dicts.is_empty() => Some((
                name.clone(),
                Generic {
                    type_params: type_params.clone(),
                    dicts: dicts.clone(),
                    dict_constraints: dict_constraints.clone(),
                    body: body.clone(),
                    projection: None,
                    cases: Vec::new(),
                    inline: *inline,
                    optimize: *optimize,
                    no_alloc: no_alloc(module, name),
                },
            )),
            _ => None,
        })
        .collect()
}

pub(super) fn specialize_with_types(
    module: &mut Module,
    generics: Generics,
    lang: &Known<'_>,
    instances: &dyn InstanceLookup,
    preserve_types: bool,
    prim_classes: bool,
) {
    let own = collect_own_generics(module);
    let this = module.name.clone();
    let mut found: HashMap<(String, String), Option<Generic>> = HashMap::new();
    let mut find = |m: &str, name: &str| -> Option<Generic> {
        if m == this {
            return own.get(name).cloned();
        }
        found
            .entry((m.to_owned(), name.to_owned()))
            .or_insert_with(|| {
                let head = generics.head(m, name)?;
                let wanted =
                    head.optimize != Some(flick_ir::OptimizeMode::None) && !head.dicts.is_empty();
                if wanted { generics.body(m, name) } else { None }
            })
            .clone()
    };
    let mut made: HashSet<String> = HashSet::new();
    let mut pending: Vec<Pending> = Vec::new();
    for item in &mut module.items {
        for body in super::bodies(item) {
            calls(
                body,
                &this,
                &mut find,
                &mut made,
                &mut pending,
                lang,
                preserve_types,
                prim_classes,
            );
        }
    }
    // a copy may call another generic function, or itself, with instances
    while let Some(Pending {
        generic,
        dicts,
        subst,
        remaining_params,
        copy,
        at,
    }) = pending.pop()
    {
        let given: Vec<(&str, &Dict)> = generic
            .dicts
            .iter()
            .map(String::as_str)
            .zip(&dicts)
            .collect();
        let mut body = generic.body;
        if let Some(span) = at {
            respan(&mut body, span);
        }
        if !subst.is_empty() {
            let pairs: Vec<(&str, &TypeRef)> = subst.iter().map(|(k, v)| (k.as_str(), v)).collect();
            subst_types(&mut body, &pairs);
        }
        instantiate_with_instances(&mut body, &given, lang, instances, preserve_types);
        calls(
            &mut body,
            &this,
            &mut find,
            &mut made,
            &mut pending,
            lang,
            preserve_types,
            prim_classes,
        );
        let span = body.span;
        let ty = preserve_types.then(|| body.ty.clone()).flatten();
        mark_no_alloc(
            module,
            &copy,
            generic.no_alloc.map(|mark| at.unwrap_or(mark)),
        );
        module.items.push(Item {
            kind: ItemKind::Value {
                name: copy,
                type_params: remaining_params,
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty,
                inline: generic.inline,
                optimize: generic.optimize,
                body,
            },
            span,
        });
    }
    if prim_classes {
        quantified::specialize_quantified(module, &mut find, lang, instances, preserve_types);
    }
}

/// The type and dictionary parameters and body of the value `name` of
/// `module`, or of the method `<instance>#<method>` or superclass dictionary
/// `<instance>^<super_class>` over its instance's context, when its body names
/// only what `exported` allows of `module` or what the module's IR exports
/// anyway, such as its `@pure_impl` helpers, so a copy in another module can
/// reach all it uses.
pub fn names_only(module: &Module, name: &str, exported: &dyn Fn(&str) -> bool) -> Option<Generic> {
    // `<instance>^<super_class>`: a unique superclass dictionary of an instance
    if let Some((instance, super_class)) = name.split_once('^') {
        let (context, super_dict, span) = module.items.iter().find_map(|item| {
            let ItemKind::Instance { info, .. } = &item.kind else {
                return None;
            };
            if info.name != instance {
                return None;
            }
            let mut matches = info.supers.iter().filter(|(c, _)| c == super_class);
            let (_, dict) = matches.next()?;
            if matches.next().is_some() {
                return None;
            }
            Some((info.context.as_slice(), dict, item.span))
        })?;
        let body = Expr::new(
            ExprKind::Dicts(
                Box::new(Expr::new(ExprKind::Lit(Lit::Unit), span)),
                vec![super_dict.clone()],
            ),
            span,
        );
        return Some(Generic {
            type_params: Vec::new(),
            dicts: context.to_vec(),
            dict_constraints: Vec::new(),
            body,
            projection: None,
            cases: Vec::new(),
            inline: None,
            optimize: None,
            no_alloc: None,
        });
    }
    // `<instance>#<method>`: a method of an instance, over its context
    let method = name.split_once('#');
    let (type_params, dicts, dict_constraints, inline, optimize, body) = module
        .items
        .iter()
        .find_map(|item| match (&item.kind, method) {
            (
                ItemKind::Value {
                    name: n,
                    type_params,
                    dicts,
                    dict_constraints,
                    inline,
                    optimize,
                    body,
                    ..
                },
                None,
            ) if n == name => Some((
                type_params.as_slice(),
                dicts.as_slice(),
                dict_constraints.as_slice(),
                *inline,
                *optimize,
                body,
            )),
            (ItemKind::Instance { info, methods }, Some((instance, method)))
                if info.name == instance =>
            {
                let (_, body) = methods.iter().find(|(m, _)| m == method)?;
                Some((&[][..], info.context.as_slice(), &[][..], None, None, body))
            }
            _ => None,
        })?;
    let projection = (module.exports.values.iter())
        .find(|e| e.name == name)
        .and_then(|e| e.projection.clone())
        .filter(Projection::readable);
    let plain = method.is_none() && dicts.is_empty() && inline.is_none() && optimize.is_none();
    let cases = match &body.kind {
        ExprKind::Lambda { params, body } if plain && projection.is_none() => {
            super::cost::cases(&module.name, name, params, body)
        }
        _ => Vec::new(),
    };
    names_only_linkable(module, body, exported).then(|| Generic {
        cases,
        type_params: type_params.to_vec(),
        dicts: dicts.to_vec(),
        dict_constraints: dict_constraints.to_vec(),
        body: body.clone(),
        projection,
        inline,
        optimize,
        no_alloc: no_alloc(module, name),
    })
}

/// Whether every name of `module` that `body` uses is one a copy in another
/// module can reach: one `exported` allows, or a value the module's IR exports
/// anyway, such as a `@pure_impl` helper its dispatched call sites name.
pub(super) fn names_only_linkable(
    module: &Module,
    body: &Expr,
    exported: &dyn Fn(&str) -> bool,
) -> bool {
    let sensitive: Vec<&str> = module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Foreign(f) if super::inline::is_sensitive_foreign(f) => Some(f.name.as_str()),
            _ => None,
        })
        .collect();
    let linkable = |n: &str| {
        !sensitive.contains(&n)
            && (exported(n) || module.exports.values.iter().any(|v| v.name == n))
    };
    let mut reachable = true;
    visit(body, &mut |e| match &e.kind {
        ExprKind::Global {
            module: m, name, ..
        } => {
            reachable &= *m != module.name || linkable(name);
        }
        ExprKind::Method { dict, .. } => {
            dict.each_global(&mut |is_inst, m, n| {
                if !is_inst && m == module.name {
                    reachable &= exported(n);
                }
            });
        }
        ExprKind::Dicts(_, dicts) => {
            for dict in dicts {
                dict.each_global(&mut |is_inst, m, n| {
                    if !is_inst && m == module.name {
                        reachable &= exported(n);
                    }
                });
            }
        }
        _ => {}
    });
    reachable
}

fn visit<'a>(e: &'a Expr, f: &mut dyn FnMut(&'a Expr)) {
    e.walk_preorder(f);
}

/// Points each call of a generic function with numeric instances at its
/// copy for them in `module`, recording a copy still to make.
#[allow(clippy::too_many_arguments)]
fn calls(
    e: &mut Expr,
    module: &str,
    find: &mut dyn FnMut(&str, &str) -> Option<Generic>,
    made: &mut HashSet<String>,
    pending: &mut Vec<Pending>,
    lang: &Known<'_>,
    preserve_types: bool,
    prim_classes: bool,
) {
    if !e.any_node(&mut |n| matches!(n.kind, ExprKind::Dicts(..))) {
        return;
    }
    e.walk_postorder_mut(&mut |node| {
        calls_here(
            node,
            module,
            find,
            made,
            pending,
            lang,
            preserve_types,
            prim_classes,
        );
    });
}

#[allow(clippy::too_many_arguments)]
fn calls_here(
    e: &mut Expr,
    module: &str,
    find: &mut dyn FnMut(&str, &str) -> Option<Generic>,
    made: &mut HashSet<String>,
    pending: &mut Vec<Pending>,
    lang: &Known<'_>,
    preserve_types: bool,
    prim_classes: bool,
) {
    let ExprKind::Dicts(inner, dicts) = &e.kind else {
        return;
    };
    let ExprKind::Global {
        module: m,
        name,
        type_args,
    } = &inner.kind
    else {
        return;
    };
    let Some(dicts) = dicts
        .iter()
        .map(|d| known_with(d, lang, prim_classes))
        .collect::<Option<Vec<Dict>>>()
    else {
        return;
    };
    let Some(generic) = find(m, name) else {
        return;
    };
    let suffix: Vec<String> = dicts.iter().map(instance_suffix).collect();
    let owner = if m == module {
        String::new()
    } else {
        format!("{}$", m.replace('.', "$"))
    };
    let copy = format!("{owner}{name}${}", suffix.join("$"));
    let span = inner.span;
    let (subst, remaining_params, remaining_args) = if preserve_types {
        let subst = dict_subst(&generic.dict_constraints, &dicts, lang);
        let subst_vars: HashSet<&str> = subst.iter().map(|(v, _)| v.as_str()).collect();
        let remaining_params: Vec<String> = generic
            .type_params
            .iter()
            .filter(|tp| !subst_vars.contains(tp.as_str()))
            .cloned()
            .collect();
        let remaining_args = if type_args.len() == generic.type_params.len() {
            generic
                .type_params
                .iter()
                .zip(type_args)
                .filter(|(tp, _)| !subst_vars.contains(tp.as_str()))
                .map(|(_, ta)| ta.clone())
                .collect()
        } else {
            Vec::new()
        };
        (subst, remaining_params, remaining_args)
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };
    if made.insert(copy.clone()) {
        let at = (m != module).then_some(span);
        pending.push(Pending {
            generic,
            dicts,
            subst,
            remaining_params,
            copy: copy.clone(),
            at,
        });
    }
    let ty = preserve_types.then(|| e.ty.clone()).flatten();
    *e = Expr::with_ty(
        ExprKind::Global {
            module: module.to_owned(),
            name: copy,
            type_args: remaining_args,
        },
        span,
        ty,
    );
}

fn instance_suffix(d: &Dict) -> String {
    match d {
        Dict::Instance { name, .. } => name.replace(' ', "_"),
        _ => String::new(),
    }
}

/// Type-variable substitutions implied by specializing `constraints` to
/// concrete numeric instances `dicts`. Derived deterministically from
/// `constraints` and `dicts` alone so mixed typed/erased call sites always
/// agree on the specialized copy's remaining type parameters.
#[cfg(not(feature = "typed-ir"))]
fn dict_subst(
    _constraints: &[Constraint],
    _dicts: &[Dict],
    _lang: &Known<'_>,
) -> Vec<(String, TypeRef)> {
    Vec::new()
}

/// Type-variable substitutions implied by specializing `constraints` to
/// concrete numeric instances `dicts`. Derived deterministically from
/// `constraints` and `dicts` alone so mixed typed/erased call sites always
/// agree on the specialized copy's remaining type parameters.
#[cfg(feature = "typed-ir")]
fn dict_subst(
    constraints: &[Constraint],
    dicts: &[Dict],
    lang: &Known<'_>,
) -> Vec<(String, TypeRef)> {
    let mut subst = Vec::new();
    let mut seen = HashSet::new();
    for (constraint, dict) in constraints.iter().zip(dicts) {
        if let [arg] = constraint.args.as_slice()
            && let IrType::Var(var) = &**arg
            && let Some(ty) = dict_numeric_type(dict, lang)
            && seen.insert(var.clone())
        {
            subst.push((var.clone(), ty));
        }
    }
    subst
}

#[cfg(feature = "typed-ir")]
fn dict_numeric_type(dict: &Dict, lang: &Known<'_>) -> Option<TypeRef> {
    let Dict::Instance { name, .. } = dict else {
        return None;
    };
    let suffix = name.rsplit(' ').next()?;
    for prim in PRIMITIVE_TYPES {
        if let Some((module, ty_name)) = lang.get(prim)
            && ty_name == suffix
        {
            return Some(TypeRef::new(IrType::Named {
                module: module.to_owned(),
                name: ty_name.to_owned(),
                args: Vec::new(),
            }));
        }
    }
    None
}
