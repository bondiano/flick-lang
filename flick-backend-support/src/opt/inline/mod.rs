//! Inlining and beta reduction. A known full application of a small pure
//! function, of the module or of a built-in one whose body names only what
//! that one exports, becomes its body with the arguments bound in order, and
//! `(fun x -> body) arg` becomes `let x = arg` before `body`: the function
//! value is made without effects, so binding the arguments first keeps the
//! order of evaluation.

mod shaped;

use std::cell::RefCell;
use std::collections::HashMap;

use super::Generics;
use super::project::path;
use super::specialize::Generic;
use super::types::subst_types;
use super::walk::{rename, respan, size};
use crate::ir::{
    Expr, ExprKind, Foreign as IrForeign, Item, ItemKind, Lit, Param, Pat, Stage, Stmt,
};
use flick_ir::{FileId, Projection, Span, TypeRef};

pub use shaped::shaped;

/// The size budget of a body inlined at every use, in IR nodes: no bigger
/// than the call it replaces, give or take.
const SMALL: usize = 8;

/// The size budget of a private function used once, which inlining removes.
const ONCE: usize = 320;

/// The size budget of a body inlined where that spares an object: a
/// `match` of an option and what its arms do.
const SHAPED: usize = 24;

/// The type parameters, parameters and body of a function that may be inlined.
type Inlined = (Vec<String>, Vec<Param>, Expr);

/// A full application to inline: the function, its type arguments, its
/// arguments in the order of its parameters, whether it is of another
/// module, and whether the last argument was written first.
struct Applied {
    function: Inlined,
    type_args: Vec<TypeRef>,
    args: Vec<Expr>,
    theirs: bool,
    piped: bool,
}

/// Functions of a module that may be inlined: name → parameters and body.
pub type Candidates = HashMap<String, Inlined>;

/// The small functions of the built-in modules, as `generics` gives them,
/// each asked for once. Those of the program's other modules stay calls:
/// a body there may be written to be shared, as a `match` that is longer
/// than its call. A projection, of any module of the build, is a path of
/// field reads no longer than [`DEPTH`](super::project::DEPTH), which is
/// inlined as a small body is.
pub struct Foreign<'a> {
    generics: Generics<'a>,
    builtin: &'a dyn Fn(&str) -> bool,
    found: RefCell<HashMap<(String, String), Option<Inlined>>>,
    /// Those that choose, by a `match` or an `if`, what they give.
    shaped: RefCell<HashMap<(String, String), Option<Inlined>>>,
}

impl<'a> Foreign<'a> {
    pub fn new(generics: Generics<'a>, builtin: &'a dyn Fn(&str) -> bool) -> Self {
        Foreign {
            generics,
            builtin,
            found: RefCell::default(),
            shaped: RefCell::default(),
        }
    }

    /// The parameters and body of `name` of a built-in `module` when it is
    /// plain pure code no bigger than `budget`, with a `match` only when
    /// `choosing`: small, it is inlined at every call, as that makes the
    /// module no bigger; one that chooses what it gives is bigger than its
    /// call, and inlined only where that spares an object. Not `choosing`,
    /// a projection: of a built-in module by its body, of another module of
    /// the program by the summary its module exports, never by its body.
    pub(super) fn body(&self, module: &str, name: &str, choosing: bool) -> Option<Inlined> {
        let cache = if choosing { &self.shaped } else { &self.found };
        let key = (module.to_owned(), name.to_owned());
        if let Some(found) = cache.borrow().get(&key) {
            return found.clone();
        }
        let budget = if choosing { SHAPED } else { SMALL };
        let builtin = (self.builtin)(module);
        let found = match (self.generics)(module, name) {
            Some(Generic {
                type_params,
                dicts,
                body,
                ..
            }) if builtin => match body.kind {
                ExprKind::Lambda { params, body }
                    if dicts.is_empty()
                        && (params.iter()).all(|p| p.stage == Stage::Pure && simple(&p.pat))
                        && ((size(&body) <= budget
                            && plain(&body, choosing)
                            && !calls(&body, module, name))
                            || (!choosing && path(&params, &body).is_some())) =>
                {
                    Some((type_params, params, *body))
                }
                _ => None,
            },
            Some(Generic {
                projection: Some(summary),
                ..
            }) if !choosing => Some(summarized(&summary)),
            _ => None,
        };
        cache.borrow_mut().insert(key, found.clone());
        found
    }
}

/// The function a projection summary describes: `fun $read -> $read.l₁.…`,
/// typed as the summary says.
fn summarized(summary: &Projection) -> Inlined {
    let span = Span::new(FileId::new(0), 0, 0);
    let x = "$read".to_owned();
    let mut body = Expr::new(ExprKind::Local(x.clone()), span);
    body.ty.clone_from(&summary.param);
    for label in &summary.path {
        body = body.read_field(label.clone(), span);
    }
    body.ty.clone_from(&summary.result);
    let binder_types = (summary.param.clone()).map_or_default(|t| vec![(x.clone(), t)]);
    let param = Param {
        pat: Pat::Bind(x),
        stage: Stage::Pure,
        ty: summary.param.clone(),
        binder_types,
    };
    (summary.type_params.clone(), vec![param], body)
}

/// Small functions, projections, and private ones used once: inlining them
/// makes the module no bigger. Functions that reference host-sensitive
/// foreign bindings (`caller`, `combat`, `requires`, observable metamethods,
/// or dynamic lookup) are declined so calling context and barriers survive.
pub fn candidates(module: &str, items: &[Item], exported: &dyn Fn(&str) -> bool) -> Candidates {
    let mut refs = HashMap::new();
    for item in items {
        item_refs(item, module, &mut refs);
    }
    let sensitive: Vec<&str> = items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Foreign(f) if is_sensitive_foreign(f) => Some(f.name.as_str()),
            _ => None,
        })
        .collect();
    items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Value {
                name,
                type_params,
                dicts,
                body,
                ..
            } if dicts.is_empty() => match &body.kind {
                ExprKind::Lambda { params, body }
                    if params
                        .iter()
                        .all(|p| p.stage == Stage::Pure && simple(&p.pat))
                        && {
                            let once = size(body) <= ONCE
                                && !exported(name)
                                && refs.get(name.as_str()) == Some(&1);
                            (size(body) <= SMALL || path(params, body).is_some() || once)
                                && plain(body, once && has_con_match(body))
                        }
                        && !calls(body, module, name)
                        && !sensitive.iter().any(|s| calls(body, module, s)) =>
                {
                    Some((
                        name.clone(),
                        (type_params.clone(), params.clone(), (**body).clone()),
                    ))
                }
                _ => None,
            },
            _ => None,
        })
        .collect()
}

/// Same-module private pure functions up to [`SHAPED`] nodes that either return
/// data at every branch end or match a parameter directly, eligible for shaped
/// inlining when their result is immediately taken apart or given a known data
/// argument.
pub fn shaped_candidates(
    module: &str,
    items: &[Item],
    exported: &dyn Fn(&str) -> bool,
    foreign: &Foreign<'_>,
) -> Candidates {
    let is_builtin = (foreign.builtin)(module);
    let sensitive: Vec<&str> = items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Foreign(f) if is_sensitive_foreign(f) => Some(f.name.as_str()),
            _ => None,
        })
        .collect();
    items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Value {
                name,
                type_params,
                dicts,
                body,
                ..
            } if dicts.is_empty() && (is_builtin || !exported(name)) => match &body.kind {
                ExprKind::Lambda { params, body }
                    if !params.is_empty()
                        && params
                            .iter()
                            .all(|p| p.stage == Stage::Pure && simple(&p.pat))
                        && size(body) <= SHAPED
                        && plain(body, true)
                        && (super::known::ends_in_data(body)
                            || params.iter().any(
                                |p| matches!(&p.pat, Pat::Bind(x) if shaped::takes_apart(body, x)),
                            ))
                        && !calls(body, module, name)
                        && !sensitive.iter().any(|s| calls(body, module, s)) =>
                {
                    Some((
                        name.clone(),
                        (type_params.clone(), params.clone(), (**body).clone()),
                    ))
                }
                _ => None,
            },
            _ => None,
        })
        .collect()
}

pub(super) fn is_sensitive_foreign(foreign: &IrForeign) -> bool {
    let a = &foreign.adapter;
    a.has_word("caller")
        || a.has_word("combat")
        || a.has_word("requires")
        || a.has_word("secret_result")
        || a.has_word("secret_sink")
        || a.has_word("secret_arg")
        || a.has_word_arg("metamethod", "observable")
        || a.has_word_arg("lookup", "dynamic")
}

/// How often each top-level value of `module` is named in `item`.
fn item_refs<'a>(item: &'a Item, module: &str, out: &mut HashMap<&'a str, usize>) {
    match &item.kind {
        ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => {
            refs(body, module, out);
        }
        ItemKind::Instance { methods, .. } => {
            for (_, m) in methods {
                refs(m, module, out);
            }
        }
        _ => {}
    }
}

fn refs<'a>(e: &'a Expr, module: &str, out: &mut HashMap<&'a str, usize>) {
    if let ExprKind::Global {
        module: m, name, ..
    } = &e.kind
        && m == module
    {
        *out.entry(name.as_str()).or_default() += 1;
    }
    e.each_child(&mut |c| refs(c, module, out));
}

pub(super) fn simple(p: &Pat) -> bool {
    matches!(p, Pat::Bind(_) | Pat::Wild | Pat::Lit(Lit::Unit))
}

/// Whether `e` has an `o?` of its own function, outside nested ones.
pub(super) fn exits(e: &Expr) -> bool {
    if matches!(e.kind, ExprKind::Unwrap(_)) {
        return true;
    }
    let mut found = false;
    if !matches!(e.kind, ExprKind::Lambda { .. }) {
        e.each_child(&mut |c| found |= exits(c));
    }
    found
}

/// Whether `e` contains a `match` whose patterns inspect a variant constructor
/// (`Pat::Con`), so inlining a single-use private function can expose it to
/// variant SROA or `List (Option Prim)` unboxing.
fn has_con_match(e: &Expr) -> bool {
    if let ExprKind::Match(_, arms) = &e.kind
        && arms.iter().any(|a| matches!(a.pat, Pat::Con(..)))
    {
        return true;
    }
    let mut found = false;
    e.each_child(&mut |c| found |= has_con_match(c));
    found
}

/// Whether a body is plain pure code: nothing that depends on where it
/// runs (owners, handlers, services, dictionaries of its definition). When
/// `choosing` is false, a `match` stays a call too: inlined at multiple sites
/// it becomes statements, which cost more than the call; single-use private
/// functions (`once`) and shaped combinators pass `choosing = true`.
fn plain(e: &Expr, choosing: bool) -> bool {
    let here = !matches!(
        &e.kind,
        ExprKind::ControlLoop { .. }
            | ExprKind::LoopExit { .. }
            | ExprKind::Loop { .. }
            | ExprKind::Generate { .. }
            | ExprKind::Each { .. }
            | ExprKind::Yield(_)
            | ExprKind::Within(..)
            | ExprKind::ReadOwnerEvidence
            | ExprKind::WithOwnerEvidence(..)
            | ExprKind::Handle(_)
            | ExprKind::Task(_)
            | ExprKind::Await(_)
            | ExprKind::Abstract(..)
            | ExprKind::Dicts(..)
            | ExprKind::Method { .. }
            | ExprKind::Lift(..)
            | ExprKind::Perform { .. }
            | ExprKind::Unwrap(_)
            | ExprKind::Storage(_)
            | ExprKind::App {
                stage: Stage::Sync | Stage::Runtime,
                ..
            }
    );
    let here = here && (choosing || !matches!(e.kind, ExprKind::Match(..)));
    let mut children = true;
    e.each_child(&mut |c| children &= plain(c, choosing));
    here && children
}

pub(super) fn calls(e: &Expr, module: &str, name: &str) -> bool {
    if matches!(&e.kind, ExprKind::Global { module: m, name: n, .. } if m == module && n == name) {
        return true;
    }
    let mut found = false;
    e.each_child(&mut |c| found |= calls(c, module, name));
    found
}

/// Inlines known full applications of `candidates` and of the small
/// functions of other modules in `e`; `fresh` numbers the copies. Whether
/// anything changed.
pub fn inline(
    e: &mut Expr,
    module: &str,
    candidates: &Candidates,
    foreign: &Foreign,
    fresh: &mut usize,
    preserve_types: bool,
) -> bool {
    inline_depth(e, module, candidates, foreign, fresh, preserve_types, 0)
}

fn inline_depth(
    e: &mut Expr,
    module: &str,
    candidates: &Candidates,
    foreign: &Foreign,
    fresh: &mut usize,
    preserve_types: bool,
    depth: usize,
) -> bool {
    let mut changed = false;
    e.each_child_mut(&mut |c| {
        changed |= inline_depth(c, module, candidates, foreign, fresh, preserve_types, depth);
    });
    let Some(Applied {
        function: (type_params, params, mut body),
        type_args,
        args,
        theirs,
        piped,
    }) = full_application(e, module, candidates, foreign)
    else {
        return changed;
    };
    // the spans of another module are of its file
    if theirs {
        respan(&mut body, e.span);
    }
    let (params, body) = prepare_lambda(&type_params, params, body, &type_args, e.span, fresh);
    let mut stmts: Vec<Stmt> = params.iter().zip(args).map(|(p, a)| bind(p, a)).collect();
    // the argument written first, of `a |> f`, is evaluated first
    if piped {
        stmts.rotate_right(1);
    }
    let ty = preserve_types
        .then(|| e.ty.clone().or_else(|| body.ty.clone()))
        .flatten();
    *e = Expr::with_ty(ExprKind::Block(stmts, body), e.span, ty);
    // Unwind short chains of small built-in forwarding wrappers (`Option.as_void`
    // -> `Option.as_` -> `Option.map`) in the same round so shaped inlining and
    // scalarization see the underlying combinator immediately.
    if theirs && depth < 3 {
        inline_depth(
            e,
            module,
            candidates,
            foreign,
            fresh,
            preserve_types,
            depth + 1,
        );
    }
    true
}

pub(super) fn prepare_lambda(
    type_params: &[String],
    params: Vec<Param>,
    body: Expr,
    type_args: &[TypeRef],
    span: flick_ir::Span,
    fresh: &mut usize,
) -> (Vec<Param>, Box<Expr>) {
    *fresh += 1;
    let suffix = format!("$i{fresh}");
    let mut lambda = Expr::new(
        ExprKind::Lambda {
            params,
            body: Box::new(body),
        },
        span,
    );
    if !type_params.is_empty() && type_params.len() == type_args.len() {
        let subst: Vec<(&str, &TypeRef)> = type_params
            .iter()
            .map(String::as_str)
            .zip(type_args)
            .collect();
        subst_types(&mut lambda, &subst);
    }
    rename(&mut lambda, &suffix);
    let ExprKind::Lambda { params, body } = lambda.kind else {
        unreachable!("a lambda stays one when renamed")
    };
    (params, body)
}

/// `f a b` or `b |> f a` of a candidate `f`, of the module or a small one
/// of another, taking exactly the stages applied, all pure.
fn full_application(
    e: &Expr,
    module: &str,
    candidates: &Candidates,
    foreign: &Foreign,
) -> Option<Applied> {
    let (m, name, type_args, args, piped) = applied_global(e)?;
    let function = if m == module {
        candidates.get(name).cloned()?
    } else {
        foreign.body(m, name, false)?
    };
    (args.len() == function.1.len()).then(|| Applied {
        function,
        type_args: type_args.to_vec(),
        args: args.into_iter().cloned().collect(),
        theirs: m != module,
        piped,
    })
}

/// `let pat = value`; a `()` or `_` parameter only evaluates its argument.
pub(super) fn bind(param: &Param, value: Expr) -> Stmt {
    match &param.pat {
        Pat::Bind(name) => {
            let bt = param
                .binder_type(name)
                .cloned()
                .or_else(|| value.ty.clone())
                .map_or_default(|t| vec![(name.clone(), t)]);
            Stmt::let_typed(param.pat.clone(), bt, value)
        }
        _ => Stmt::Expr(value),
    }
}

type AppliedGlobal<'a> = (&'a str, &'a str, &'a [TypeRef], Vec<&'a Expr>, bool);

/// `f a b` or `b |> f a` of a top-level function, every stage pure: the
/// function, its type arguments, and its arguments in the order of its
/// parameters; whether the last one was written first, and so is evaluated
/// first.
fn applied_global(e: &Expr) -> Option<AppliedGlobal<'_>> {
    let (mut head, mut piped) = (e, None);
    if let ExprKind::App {
        func,
        arg,
        stage: Stage::Pure,
        arg_first: true,
    } = &e.kind
    {
        (head, piped) = (func, Some(&**arg));
    }
    let (head, mut args) = head.pure_spine();
    let ExprKind::Global {
        module,
        name,
        type_args,
    } = &head.kind
    else {
        return None;
    };
    args.extend(piped);
    Some((module, name, type_args, args, piped.is_some()))
}
