//! Projections: a pure function of one parameter that reads a path of its
//! fields, as `.address.city` and `fun r -> r.address.city` both are, since
//! they lower to the same lambda. A projection known where it is used is
//! its reads there:
//!
//! - a local bound to one and applied is the reads of its argument;
//! - `List.map` of one, the `list_map` lang item of the build and not a
//!   function that has its name, is a strict `for` over the list whose
//!   element is the reads of each element, without a call per element.
//!
//! A projection of the module, or of a built-in module, is known by its
//! body. One of another module of the program is known only by the
//! projection summary that module exports for it (`flick_ir::Projection`),
//! in a version this crate reads; without one, the use stays a call, and a
//! body is never taken for a projection by its shape or name. The code of a
//! module then depends on those summaries: a build that keeps generated
//! code keys it on every source of the program and on the backend that
//! optimized it, never on interfaces alone, as the build cache of `flick`
//! does. The argument is
//! evaluated once and first, and each field is read once per use, as the
//! call would: a field of a foreign value may be a getter, so reads are
//! neither repeated nor dropped.

use std::collections::HashMap;
use std::mem;

use crate::Known;
use crate::ir::{Expr, ExprKind, Lit, Param, Pat, Stage, Stmt};
use flick_ir::{IrType, Lang, Span, TypeRef};

/// The classifier and its bound are those of the IR's projection
/// summaries, so a module and its summary agree on what a projection is.
pub(super) use flick_ir::projection_path as path;

/// [`path`] of a lambda.
fn lambda_path(f: &Expr) -> Option<Vec<String>> {
    match &f.kind {
        ExprKind::Lambda { params, body } => path(params, body),
        _ => None,
    }
}

/// Rewrites the uses of projections known in `e` and below; `lookup` returns
/// the field path for any top-level projection of the module, a built-in, or an
/// exported cross-module summary; `fresh` numbers the names it binds. Whether
/// anything changed.
pub fn projections(
    e: &mut Expr,
    lookup: &dyn Fn(&str, &str) -> Option<Vec<String>>,
    lang: &Known<'_>,
    fresh: &mut usize,
) -> bool {
    let mut locals = HashMap::new();
    bound(e, &mut locals);
    let known = Projections {
        lookup,
        lang,
        locals,
    };
    known.rewrite(e, fresh)
}

/// The projections a body knows: locals are unique in a definition, so a
/// local bound once to one is that one wherever it is read.
struct Projections<'a> {
    lookup: &'a dyn Fn(&str, &str) -> Option<Vec<String>>,
    lang: &'a Known<'a>,
    locals: HashMap<String, Vec<String>>,
}

/// The locals `e` binds with `let` to a projection, with its labels.
fn bound(e: &Expr, out: &mut HashMap<String, Vec<String>>) {
    e.walk_preorder(&mut |node| {
        if let ExprKind::Block(stmts, _) = &node.kind {
            for stmt in stmts {
                if let Stmt::Let {
                    pat: Pat::Bind(name),
                    value,
                    ..
                } = stmt
                    && let Some(labels) = lambda_path(value)
                {
                    out.insert(name.clone(), labels);
                }
            }
        }
    });
}

impl Projections<'_> {
    /// The labels of the projection `f` is: written there, a local bound to
    /// one, or a top-level one of the build whose body is given.
    fn of(&self, f: &Expr) -> Option<Vec<String>> {
        match &f.kind {
            ExprKind::Lambda { params, body } => path(params, body),
            ExprKind::Local(name) => self.locals.get(name).cloned(),
            ExprKind::Global { module, name, .. } => (self.lookup)(module, name),
            _ => None,
        }
    }

    fn rewrite(&self, e: &mut Expr, fresh: &mut usize) -> bool {
        if !e.any_node(&mut |n| {
            matches!(
                n.kind,
                ExprKind::App {
                    stage: Stage::Pure,
                    ..
                }
            )
        }) {
            return false;
        }
        let mut changed = false;
        e.walk_postorder_mut(&mut |node| {
            changed |= self.applied(node) | self.mapped(node, fresh);
        });
        changed
    }

    /// `get a` of a local projection `get`: the reads of `a`. Reading the
    /// local shows nothing, so `a |> get` is the same.
    fn applied(&self, e: &mut Expr) -> bool {
        let ExprKind::App {
            func,
            arg,
            stage: Stage::Pure,
            ..
        } = &mut e.kind
        else {
            return false;
        };
        let ExprKind::Local(name) = &func.kind else {
            return false;
        };
        let Some(labels) = self.locals.get(name) else {
            return false;
        };
        let arg = mem::replace(&mut **arg, unit(e.span));
        *e = reads(arg, labels, e.ty.clone());
        true
    }

    /// `List.map f xs` of a projection `f`, or `xs |> List.map f`: a strict
    /// `for` over `xs` whose element is the reads of each element. `f` shows
    /// nothing when evaluated, so `xs` is still evaluated once, where the
    /// call is. Over a strict `for`, `f` becomes a lambda fusion then runs
    /// in its loop.
    fn mapped(&self, e: &mut Expr, fresh: &mut usize) -> bool {
        let span = e.span;
        let out_ty = e.ty.clone();
        let ExprKind::App {
            func,
            arg: xs,
            stage: Stage::Pure,
            ..
        } = &mut e.kind
        else {
            return false;
        };
        let ExprKind::App {
            func: head,
            arg: f,
            stage: Stage::Pure,
            arg_first: false,
        } = &mut func.kind
        else {
            return false;
        };
        let ExprKind::Global {
            module,
            name,
            type_args,
        } = &head.kind
        else {
            return false;
        };
        if !self.lang.is(Lang::ListMap, module, name) {
            return false;
        }
        // fusion applies a lambda written there in the loop of the `for`
        let over_for = strict_for(xs);
        if over_for && matches!(f.kind, ExprKind::Lambda { .. }) {
            return false;
        }
        let Some(labels) = self.of(f) else {
            return false;
        };
        let (elem_ty, res_ty) = match &type_args[..] {
            [a, b] => (Some(a.clone()), Some(b.clone())),
            _ => (element(xs.ty.as_ref()), element(out_ty.as_ref())),
        };
        *fresh += 1;
        let v = format!("$elem{fresh}");
        let local = Expr::with_ty(ExprKind::Local(v.clone()), span, elem_ty.clone());
        let read = reads(local, &labels, res_ty);
        let binder_types: Vec<(String, TypeRef)> =
            (elem_ty.clone()).map_or_default(|t| vec![(v.clone(), t)]);
        if over_for {
            let param = Param {
                pat: Pat::Bind(v),
                stage: Stage::Pure,
                ty: elem_ty,
                binder_types,
            };
            let lambda = ExprKind::Lambda {
                params: vec![param],
                body: Box::new(read),
            };
            **f = Expr::with_ty(lambda, f.span, f.ty.clone());
            return true;
        }
        let source = mem::replace(&mut **xs, unit(span));
        let each = ExprKind::Each {
            stop: None,
            pat: Pat::Bind(v),
            binder_types,
            source: Box::new(source),
            body: Box::new(Expr::new(ExprKind::Yield(Box::new(read)), span)),
        };
        let generate = ExprKind::Generate {
            body: Box::new(Expr::new(each, span)),
            strict: true,
            sync: false,
            limit: None,
        };
        *e = Expr::with_ty(generate, span, out_ty);
        true
    }
}

/// Whether `e` is a `for` that fusion takes a `List.map` into.
fn strict_for(e: &Expr) -> bool {
    matches!(
        &e.kind,
        ExprKind::Generate {
            strict: true,
            sync: false,
            limit: None,
            ..
        }
    )
}

/// `root.l1.….ln`: `root` evaluated once, then each field read once; the
/// last read has the type `ty`, the others that of their field in the type
/// of what they read, when it is a record.
fn reads(root: Expr, labels: &[String], ty: Option<TypeRef>) -> Expr {
    let span = root.span;
    let (last, path) = labels.split_last().expect("a projection reads a field");
    let mut value = root;
    for label in path {
        value = value.read_field(label.clone(), span);
    }
    Expr::with_ty(
        ExprKind::Field(Box::new(value), last.clone().into()),
        span,
        ty,
    )
}

/// The element type of the list type `ty`.
fn element(ty: Option<&TypeRef>) -> Option<TypeRef> {
    match ty.map(|t| &**t) {
        Some(IrType::Named { args, .. }) if args.len() == 1 => Some(args[0].clone()),
        _ => None,
    }
}

fn unit(span: Span) -> Expr {
    Expr::new(ExprKind::Lit(Lit::Unit), span)
}
