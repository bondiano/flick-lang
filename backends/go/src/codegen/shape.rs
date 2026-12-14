//! How a top-level name is held in Go, and which instances build the same
//! dictionary whoever builds it.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::Input;
use super::go_type::{GoType, TypeDecls};
use flick_backend_support::reach::Key;
use flick_ir::{Dict, InstanceInfo, default_method};
use flick_ir::{Expr, ExprKind, Item, ItemKind, Param, Pat, Stage};

/// How a top-level name is held in Go.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Shape {
    /// A variable assigned at initialization, holding a typed Go value when concrete.
    Var(Option<GoType>),
    /// A Go function of the fiber, dictionaries, then parameters; `effects`
    /// has bit `i` set when parameter `i`'s language stage runs effects
    /// (Sync or Runtime), independently of the hidden execution context.
    Func {
        dicts: usize,
        params: usize,
        effects: u64,
        types: Types,
        /// When `Some((target_mod, target_name))`, this item is an acyclic
        /// top-level alias whose callers invoke `names::func(target_mod, target_name)`
        /// directly and whose first-class uses wrap that target on demand.
        alias_of: Option<Key>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct TypedSig {
    result: Option<GoType>,
    params: Vec<Option<GoType>>,
}

/// The parameters and the result of a function that are of Go's own typed
/// representations (scalars or allocation-free `Option` layouts): a value
/// passed to or returned by the function is not boxed into `flickrt.Value`
/// for the call.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Types {
    signature: Option<Arc<TypedSig>>,
    /// The one Flick stage is written `()`. Its direct Go entry takes only
    /// context and dictionaries, while higher-order callers still apply Unit.
    pub(super) nullary: bool,
}

impl Types {
    pub(super) fn closure(params: &[Param]) -> Self {
        Self {
            nullary: unit_parameter(params),
            ..Self::default()
        }
    }

    pub(super) fn of(result: Option<GoType>, params: &[Option<GoType>]) -> Types {
        if result.is_none() && params.iter().all(Option::is_none) {
            return Types::default();
        }
        Types {
            signature: Some(Arc::new(TypedSig {
                result,
                params: params.to_vec(),
            })),
            nullary: false,
        }
    }

    pub(super) fn result(&self) -> Option<&GoType> {
        self.signature.as_ref()?.result.as_ref()
    }

    pub(super) fn param(&self, i: usize) -> Option<&GoType> {
        self.signature.as_ref()?.params.get(i)?.as_ref()
    }

    pub(super) fn param_len(&self) -> usize {
        self.signature.as_ref().map_or(0, |s| s.params.len())
    }

    /// Whether the function has a parameter or a result of a typed Go
    /// representation, so that it is not itself a function of values.
    pub(super) fn any(&self) -> bool {
        self.signature.is_some()
    }
}

impl Shape {
    /// The same function taking and giving values only.
    pub(super) fn of_values(self) -> Shape {
        match self {
            Shape::Func {
                dicts,
                params,
                effects,
                types,
                alias_of,
            } => Shape::Func {
                dicts,
                params,
                effects,
                types: Types {
                    nullary: types.nullary,
                    ..Types::default()
                },
                alias_of,
            },
            Shape::Var(_) => Shape::Var(None),
        }
    }

    /// Whether the function's last language stage runs effects.
    pub(super) fn effectful(&self) -> bool {
        matches!(self, Shape::Func { params, effects, .. } if *params > 0 && effects >> (*params - 1) & 1 == 1)
    }
}

/// The effects mask of stages, by whether each runs effects.
fn effects(stages: impl IntoIterator<Item = bool>) -> u64 {
    stages
        .into_iter()
        .enumerate()
        .fold(0, |mask, (i, effectful)| mask | u64::from(effectful) << i)
}

pub(super) fn unit_parameter(params: &[Param]) -> bool {
    matches!(params, [p] if matches!(p.pat, Pat::Lit(flick_ir::Lit::Unit)))
}

/// The shape of a Go function taking `dicts` dictionaries, then `params`,
/// and computing `body`.
pub(super) fn function(
    input: &Input,
    decls: &TypeDecls,
    dicts: usize,
    params: &[Param],
    body: &Expr,
) -> Shape {
    function_with_fun(input, decls, dicts, params, body, false)
}

/// Like [`function`], optionally giving concrete function-typed parameters and
/// results typed Go function signatures (`GoType::Fun`) in `specialized` mode.
pub(super) fn function_with_fun(
    input: &Input,
    decls: &TypeDecls,
    dicts: usize,
    params: &[Param],
    body: &Expr,
    specialized: bool,
) -> Shape {
    let type_of = |ty: Option<&flick_ir::IrType>| {
        if specialized {
            GoType::of_specialized(input.lang, decls, ty)
        } else {
            GoType::of(input.lang, decls, ty)
        }
    };
    let param_types: Vec<Option<GoType>> = params
        .iter()
        .map(|p| match p.pat {
            Pat::Bind(_)
            | Pat::Wild
            | Pat::Record(_)
            | Pat::Con(_, _)
            | Pat::Tuple(_)
            | Pat::List(_, _) => type_of(p.ty.as_deref()),
            _ => None,
        })
        .collect();
    Shape::Func {
        dicts,
        params: params.len(),
        effects: effects(params.iter().map(|p| p.stage != Stage::Pure)),
        types: Types {
            nullary: unit_parameter(params),
            ..Types::of(type_of(body.ty.as_deref()), &param_types)
        },
        alias_of: None,
    }
}

pub(super) fn shape(input: &Input, decls: &TypeDecls, module: &str, kind: &ItemKind) -> Shape {
    shape_with_fun(input, decls, module, kind, false)
}

pub(super) fn shape_with_fun(
    input: &Input,
    decls: &TypeDecls,
    module: &str,
    kind: &ItemKind,
    specialized: bool,
) -> Shape {
    match kind {
        ItemKind::Value {
            name,
            type_params,
            dicts,
            body,
            ..
        } => match &body.kind {
            ExprKind::Lambda { params, body } => {
                function_with_fun(input, decls, dicts.len(), params, body, specialized)
            }
            _ if dicts.is_empty() => {
                let ty = if type_params.is_empty()
                    && !module.starts_with("Repl.")
                    && !(input.test && name == "tests")
                {
                    if specialized {
                        GoType::of_specialized(input.lang, decls, body.ty.as_deref())
                    } else {
                        GoType::of(input.lang, decls, body.ty.as_deref())
                    }
                } else {
                    None
                };
                Shape::Var(ty)
            }
            _ => Shape::Func {
                dicts: dicts.len(),
                params: 0,
                effects: 0,
                types: Types::default(),
                alias_of: None,
            },
        },
        ItemKind::Foreign(f) => {
            let params = input.bindings.parameters(module, f);
            if f.dicts == 0 && params == 0 {
                Shape::Var(None)
            } else {
                Shape::Func {
                    dicts: f.dicts,
                    params,
                    effects: effects(
                        (0..params).map(|i| f.stages.get(i).copied().unwrap_or(false)),
                    ),
                    // those the table of bindings gives its Go function, or inferred
                    // native scalar types for qualified Go package globals
                    types: {
                        let from_table = input.bindings.types(module, f);
                        if from_table.any() {
                            from_table
                        } else {
                            super::foreign_pkg::direct_go_types(input.lang, decls, f, params)
                        }
                    },
                    alias_of: None,
                }
            }
        }
        ItemKind::Instance { info, .. } if !info.context.is_empty() => Shape::Func {
            dicts: info.context.len(),
            params: 0,
            effects: 0,
            types: Types::default(),
            alias_of: None,
        },
        _ => Shape::Var(None),
    }
}

/// If a top-level `ItemKind::Value` is a direct alias of another top-level
/// global (forwarding the exact same dictionaries in order, or zero dicts),
/// returns `Some(((target_module, target_name), dicts.len()))`.
pub(super) fn alias_target(
    module: &str,
    name: &str,
    dicts: &[String],
    body: &Expr,
    is_test: bool,
) -> Option<(Key, usize)> {
    if module.starts_with("Repl.") || (is_test && name == "tests") {
        return None;
    }
    let mut cur = body;
    while let ExprKind::Block(stmts, tail) = &cur.kind
        && stmts.is_empty()
    {
        cur = tail;
    }
    match &cur.kind {
        ExprKind::Global {
            module: tm,
            name: tn,
            ..
        } if dicts.is_empty() => Some(((tm.clone(), tn.clone()), 0)),
        ExprKind::Dicts(inner, given) if given.len() == dicts.len() => {
            let ExprKind::Global {
                module: tm,
                name: tn,
                ..
            } = &inner.kind
            else {
                return None;
            };
            let forwarded = given
                .iter()
                .zip(dicts)
                .all(|(d, expected)| matches!(d, Dict::Given(g) if g == expected));
            forwarded.then(|| ((tm.clone(), tn.clone()), dicts.len()))
        }
        _ => None,
    }
}

/// Whether naming the top-level value `name` of `module` runs none of its
/// code: a variable is read and a function is made a value, but a value
/// that takes dictionaries is computed where it is named.
fn named_quietly(shapes: &HashMap<Key, Shape>, module: &str, name: &str) -> bool {
    let shape = shapes.get(&(module.to_owned(), name.to_owned()));
    !matches!(shape, Some(Shape::Func { params: 0, .. }))
}

/// Whether every dictionary `dict` builds on the way is one of `settled`.
pub(super) fn builds_settled(
    dict: &Dict,
    settled: &HashSet<Key>,
    shapes: &HashMap<Key, Shape>,
) -> bool {
    let all = |dicts: &[Dict]| dicts.iter().all(|d| builds_settled(d, settled, shapes));
    match dict {
        Dict::Instance { module, name, args } => {
            (args.is_empty() || settled.contains(&(module.clone(), name.clone()))) && all(args)
        }
        Dict::Structural { fields, .. } => all(fields),
        Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => {
            builds_settled(dict, settled, shapes)
        }
        Dict::Apply { func, args } => builds_settled(func, settled, shapes) && all(args),
        Dict::Value { module, name } => named_quietly(shapes, module, name),
        _ => true,
    }
}

/// The instances with a context that build one dictionary whatever fiber
/// builds it and whenever: building it, and what it computes when first
/// read, runs no code of the program, it only makes functions and other
/// such dictionaries. Code the language calls pure may read what a fiber
/// carries, so an instance whose method is computed, not written as a
/// function, is not one of these; neither is one that builds one that is
/// not. A dictionary made of these alone can be built once.
pub(super) fn settled<'m>(
    items: impl Iterator<Item = (&'m str, &'m Item)>,
    shapes: &HashMap<Key, Shape>,
) -> HashSet<Key> {
    let quiet = |info: &InstanceInfo, methods: &[(String, Expr)]| {
        let (module, class) = &info.class;
        methods.iter().all(|(_, method)| match &method.kind {
            ExprKind::Lambda { .. } => true,
            ExprKind::Global { module, name, .. } => named_quietly(shapes, module, name),
            _ => false,
        }) && info.defaults.iter().all(|(name, own, _)| {
            *own > 0 || named_quietly(shapes, module, &default_method(class, name))
        })
    };
    let instances: Vec<(Key, &InstanceInfo)> = items
        .filter_map(|(module, item)| match &item.kind {
            ItemKind::Instance { info, methods }
                if !info.context.is_empty() && quiet(info, methods) =>
            {
                Some(((module.to_owned(), info.name.clone()), &**info))
            }
            _ => None,
        })
        .collect();
    let mut settled: HashSet<Key> = instances.iter().map(|(key, _)| key.clone()).collect();
    // one that builds an instance that is not settled is not either
    loop {
        let builds = |info: &InstanceInfo| {
            let supers = info.supers.iter().map(|(_, d)| d);
            let fields = info.derived.iter().flat_map(|(fields, _)| fields);
            let defaults = info.defaults.iter().flat_map(|(_, _, extra)| extra);
            supers
                .chain(fields)
                .chain(defaults)
                .all(|d| builds_settled(d, &settled, shapes))
        };
        let kept: HashSet<Key> = instances
            .iter()
            .filter(|(key, info)| settled.contains(key) && builds(info))
            .map(|(key, _)| key.clone())
            .collect();
        if kept.len() == settled.len() {
            return settled;
        }
        settled = kept;
    }
}
