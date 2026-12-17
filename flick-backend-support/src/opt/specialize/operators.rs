//! Numeric and primitive-class dictionary recognition, instantiation, and
//! operator lowering.

use std::collections::BTreeMap;

use flick_ir::{Dict, Lang};

use crate::Known;
use crate::dict_norm::{
    InstanceLookup, NoInstanceLookup, NormLimits, normalize_dict, subst_dict_hygienic,
};
use crate::ir::{BinOp, Expr, ExprKind, Lit};
use crate::numeric::{Arith, Num};

/// The methods of the numeric classes the specializer turns into operators.
const METHODS: [Lang; 13] = [
    Lang::Add,
    Lang::Sub,
    Lang::Mul,
    Lang::Div,
    Lang::Rem,
    Lang::Pow,
    Lang::Lt,
    Lang::Le,
    Lang::Gt,
    Lang::Ge,
    Lang::Negate,
    Lang::FromInt,
    Lang::FromFloat,
];

pub(super) const PRIMITIVE_TYPES: [Lang; 13] = [
    Lang::Int,
    Lang::Int8,
    Lang::Int16,
    Lang::Int64,
    Lang::UInt8,
    Lang::UInt16,
    Lang::UInt32,
    Lang::UInt64,
    Lang::Float,
    Lang::Float32,
    Lang::BigInt,
    Lang::String,
    Lang::Bool,
];

/// `d` as a numeric instance or canonical primitive `Eq`/`Ord`/`Hash` instance
/// without context, a superclass of one included (#1071).
fn known(d: &Dict, lang: &Known<'_>) -> Option<Dict> {
    known_with(d, lang, true)
}

pub(super) fn known_with(d: &Dict, lang: &Known<'_>, prim_classes: bool) -> Option<Dict> {
    match d {
        Dict::Instance { module, args, .. }
            if lang.get(Lang::Numeric).is_some_and(|(m, _)| m == module) && args.is_empty() =>
        {
            Some(d.clone())
        }
        Dict::Instance { module, name, args }
            if prim_classes
                && args.is_empty()
                && primitive_class_instance(module, name, lang).is_some() =>
        {
            Some(d.clone())
        }
        Dict::Super { dict, class } => {
            let Dict::Instance { module, name, .. } = known_with(dict, lang, prim_classes)? else {
                return None;
            };
            let suffix = name.rsplit(' ').next()?;
            let class = class.rsplit('.').next().unwrap_or(class);
            if lang.get(Lang::Numeric).is_some_and(|(m, _)| m == module) {
                return Some(Dict::Instance {
                    module,
                    name: format!("{class} {suffix}"),
                    args: Vec::new(),
                });
            }
            if prim_classes
                && lang.get(Lang::Instances).is_some_and(|(m, _)| m == module)
                && lang.get(Lang::Eq).is_some_and(|(_, eq)| eq == class)
            {
                return Some(Dict::Instance {
                    module,
                    name: format!("{class} {suffix}"),
                    args: Vec::new(),
                });
            }
            None
        }
        _ => None,
    }
}

/// Canonical primitive `Eq`, `Ord`, or `Hash` instance in `Instances` (#1071).
fn primitive_class_instance(
    module: &str,
    instance: &str,
    lang: &Known<'_>,
) -> Option<(Lang, Lang)> {
    if lang.get(Lang::Instances).is_none_or(|(m, _)| m != module) {
        return None;
    }
    let (class_name, type_name) = instance.split_once(' ')?;
    let class = [Lang::Eq, Lang::Ord, Lang::Hash]
        .into_iter()
        .find(|&c| lang.get(c).is_some_and(|(_, n)| n == class_name))?;
    let prim = PRIMITIVE_TYPES
        .into_iter()
        .find(|&p| lang.get(p).is_some_and(|(_, n)| n == type_name))?;
    Some((class, prim))
}

/// `e` with each dictionary parameter in `given` replaced by its instance,
/// and each method of a numeric instance by the operator of its type.
pub(in crate::opt) fn instantiate(
    e: &mut Expr,
    given: &[(&str, &Dict)],
    lang: &Known<'_>,
    preserve_types: bool,
) {
    instantiate_with_instances(e, given, lang, &NoInstanceLookup, preserve_types);
}

/// [`instantiate`] with an [`InstanceLookup`] for bounded quantified
/// `Dict::Lambda`/`Dict::Apply` and superclass projection normalization,
/// respecting lexical shadowing at [`Dict::Lambda`], [`ExprKind::Abstract`],
/// and constrained local [`flick_ir::Stmt::Fun`].
pub(in crate::opt) fn instantiate_with_instances(
    e: &mut Expr,
    given: &[(&str, &Dict)],
    lang: &Known<'_>,
    instances: &dyn InstanceLookup,
    preserve_types: bool,
) {
    let env: BTreeMap<String, Dict> = given
        .iter()
        .map(|(k, v)| ((*k).to_owned(), (*v).clone()))
        .collect();
    instantiate_env(e, &env, lang, instances, preserve_types);
}

fn instantiate_env(
    e: &mut Expr,
    env: &BTreeMap<String, Dict>,
    lang: &Known<'_>,
    instances: &dyn InstanceLookup,
    preserve_types: bool,
) {
    match &mut e.kind {
        ExprKind::Abstract(names, inner) => {
            let mut inner_env = env.clone();
            for name in names.iter() {
                inner_env.remove(name);
            }
            instantiate_env(inner, &inner_env, lang, instances, preserve_types);
            return;
        }
        ExprKind::Block(stmts, result) => {
            for stmt in stmts {
                match stmt {
                    flick_ir::Stmt::Fun { dicts, value, .. } if !dicts.is_empty() => {
                        let mut inner_env = env.clone();
                        for name in dicts.iter() {
                            inner_env.remove(name);
                        }
                        instantiate_env(value, &inner_env, lang, instances, preserve_types);
                    }
                    flick_ir::Stmt::Let { value, .. }
                    | flick_ir::Stmt::Var { value, .. }
                    | flick_ir::Stmt::Assign(_, value)
                    | flick_ir::Stmt::Expr(value)
                    | flick_ir::Stmt::Fun { value, .. } => {
                        instantiate_env(value, env, lang, instances, preserve_types);
                    }
                }
            }
            instantiate_env(result, env, lang, instances, preserve_types);
            operator(e, lang, preserve_types);
            return;
        }
        _ => e.each_child_mut(&mut |c| instantiate_env(c, env, lang, instances, preserve_types)),
    }
    match &mut e.kind {
        ExprKind::Method { dict, .. } => *dict = resolve(dict, env, lang, instances),
        ExprKind::Dicts(_, dicts) => {
            for d in dicts.iter_mut() {
                *d = resolve(d, env, lang, instances);
            }
        }
        _ => {}
    }
    operator(e, lang, preserve_types);
}

fn resolve(
    d: &Dict,
    env: &BTreeMap<String, Dict>,
    lang: &Known<'_>,
    instances: &dyn InstanceLookup,
) -> Dict {
    let substituted = subst_dict_hygienic(d, env);
    let normalized = normalize_dict(&substituted, instances, NormLimits::default()).dict;
    simplify_known_numeric(&normalized, lang)
}

fn simplify_known_numeric(d: &Dict, lang: &Known<'_>) -> Dict {
    let rebuilt = match d {
        Dict::Super { dict, class } => Dict::Super {
            dict: Box::new(simplify_known_numeric(dict, lang)),
            class: class.clone(),
        },
        Dict::Instance { module, name, args } => Dict::Instance {
            module: module.clone(),
            name: name.clone(),
            args: args
                .iter()
                .map(|a| simplify_known_numeric(a, lang))
                .collect(),
        },
        Dict::Lambda { params, body } => Dict::Lambda {
            params: params.clone(),
            body: Box::new(simplify_known_numeric(body, lang)),
        },
        Dict::Apply { func, args } => Dict::Apply {
            func: Box::new(simplify_known_numeric(func, lang)),
            args: args
                .iter()
                .map(|a| simplify_known_numeric(a, lang))
                .collect(),
        },
        Dict::Structural { class, fields } => Dict::Structural {
            class: class.clone(),
            fields: fields
                .iter()
                .map(|f| simplify_known_numeric(f, lang))
                .collect(),
        },
        _ => d.clone(),
    };
    known(&rebuilt, lang).unwrap_or(rebuilt)
}

/// A full application of a method of a numeric or canonical primitive `Eq`
/// instance as the operator of its type; whether it was one.
pub fn operator(e: &mut Expr, lang: &Known<'_>, preserve_types: bool) -> bool {
    let span = e.span;
    let replaced = match &e.kind {
        ExprKind::App { func, arg, .. } => match &func.kind {
            ExprKind::App {
                func: method,
                arg: lhs,
                ..
            } => match method_of(method, lang) {
                Some((num, name)) => {
                    binary(name, num).map(|op| ExprKind::Binary(op, lhs.clone(), arg.clone()))
                }
                None => eq_method_of(method, lang)
                    .map(|op| ExprKind::Binary(op, lhs.clone(), arg.clone())),
            },
            _ => match method_of(func, lang) {
                Some((num, Lang::Negate)) => Some(ExprKind::Neg(num, arg.clone())),
                Some((num, Lang::FromInt | Lang::FromFloat)) => literal(num, arg),
                _ => None,
            },
        },
        _ => None,
    };
    let changed = replaced.is_some();
    if let Some(kind) = replaced {
        let ty = preserve_types.then(|| e.ty.clone()).flatten();
        *e = Expr::with_ty(kind, span, ty);
    }
    changed
}

/// Binary operator for a canonical primitive `Eq` method (`eq` or `neq`).
fn eq_method_of(e: &Expr, lang: &Known<'_>) -> Option<BinOp> {
    let ExprKind::Method {
        dict:
            Dict::Instance {
                module,
                name: instance,
                args,
            },
        name,
        ..
    } = &e.kind
    else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    let (Lang::Eq, prim) = primitive_class_instance(module, instance, lang)? else {
        return None;
    };
    let is_float = matches!(prim, Lang::Float | Lang::Float32);
    match name.as_str() {
        "eq" => Some(if is_float { BinOp::Eq } else { BinOp::Same }),
        "neq" => Some(if is_float {
            BinOp::NotEq
        } else {
            BinOp::NotSame
        }),
        _ => None,
    }
}

/// The numeric type and method name of a method of a numeric instance.
pub(in crate::opt) fn numeric_method(
    module: &str,
    instance: &str,
    args_empty: bool,
    name: &str,
    lang: &Known<'_>,
) -> Option<(Num, Lang)> {
    if lang.get(Lang::Numeric).is_none_or(|(m, _)| m != module) || !args_empty {
        return None;
    }
    let method = METHODS
        .into_iter()
        .find(|&m| lang.get(m).is_some_and(|(_, n)| n == name))?;
    let suffix = instance.rsplit(' ').next()?;
    let number = Num::ALL
        .into_iter()
        .find(|num| lang.get(num.lang()).is_some_and(|(_, n)| n == suffix))?;
    Some((number, method))
}

/// The numeric type and method name of a method of a numeric instance.
fn method_of(e: &Expr, lang: &Known<'_>) -> Option<(Num, Lang)> {
    let ExprKind::Method {
        dict:
            Dict::Instance {
                module,
                name: instance,
                args,
            },
        name,
        ..
    } = &e.kind
    else {
        return None;
    };
    numeric_method(module, instance, args.is_empty(), name, lang)
}

/// The operator a binary method of `Numeric` is on `num`.
pub(in crate::opt) fn binary(method: Lang, num: Num) -> Option<BinOp> {
    let arith = |a| BinOp::Arith(a, num);
    Some(match method {
        Lang::Add => arith(Arith::Add),
        Lang::Sub => arith(Arith::Sub),
        Lang::Mul => arith(Arith::Mul),
        Lang::Div => arith(Arith::Div),
        Lang::Rem => arith(Arith::Rem),
        Lang::Pow => arith(Arith::Pow),
        Lang::Lt => BinOp::Lt,
        Lang::Le => BinOp::Le,
        Lang::Gt => BinOp::Gt,
        Lang::Ge => BinOp::Ge,
        _ => return None,
    })
}

/// `from_int` or `from_float` of a literal, as a literal of the type.
#[allow(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_precision_loss,
    reason = "from_int wraps for fixed-width integers and rounds once for Float32"
)]
fn literal(num: Num, arg: &Expr) -> Option<ExprKind> {
    let ExprKind::Lit(lit) = &arg.kind else {
        return None;
    };
    Some(ExprKind::Lit(match (num, lit) {
        (Num::Int, Lit::Int(n)) => Lit::Int(*n),
        (Num::Int8, Lit::Int(n)) => Lit::Int8(*n as i8),
        (Num::Int16, Lit::Int(n)) => Lit::Int16(*n as i16),
        (Num::Int64, Lit::Int(n)) => Lit::Int64(i64::from(*n)),
        (Num::UInt8, Lit::Int(n)) => Lit::UInt8(*n as u8),
        (Num::UInt16, Lit::Int(n)) => Lit::UInt16(*n as u16),
        (Num::UInt32, Lit::Int(n)) => Lit::UInt32(*n as u32),
        (Num::UInt64, Lit::Int(n)) => Lit::UInt64(i64::from(*n) as u64),
        (Num::Float, Lit::Int(n)) => Lit::Float((*n).into()),
        (Num::Float32, Lit::Int(n)) => Lit::Float32(*n as f32),
        (Num::BigInt, Lit::Int(n)) => Lit::BigInt(n.to_string()),
        (Num::Float, Lit::Float(x)) => Lit::Float(*x),
        (Num::Float32, Lit::Float(x)) => Lit::Float32(*x as f32),
        _ => return None,
    }))
}
