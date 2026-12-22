//! Scalar replacement of local variants and hoisting of constant constructors.
//!
//! 1. [`split_expr`]: a local bound to a saturated tagged constructor (with no
//!    dictionary fields), or to a choice (`if`, `match`, block) whose branches
//!    all end in such constructors of one type, and whose every use is the
//!    scrutinee of a `match` (never escaping to a call, return, closure, `==`,
//!    or top-level pattern binder), is replaced by a tag local (when more than
//!    one constructor is reachable) and locals for only the fields that arms
//!    read. Pure unread arguments are dropped; impure unread arguments keep
//!    their evaluation order.
//! 2. [`hoist_constants`]: a saturated tagged constructor with `arity >= 1`,
//!    `dicts == 0`, no free type variables, and recursively constant arguments
//!    occurring inside a repeatable body (lambda, loop, task, handler, local
//!    function, or constrained definition) is lifted to a deduplicated private
//!    module-level constant `$c_<n>`.

mod analysis;
mod hoist;
mod init;
mod rewrite_match;

pub use hoist::hoist_constants;

use analysis::{UseAnalysis, summarize_branches};
use init::build_init_stmts;
use rewrite_match::{rewrite_expr_matches, rewrite_stmt_matches};

use super::walk::applied;
use crate::Known;
use crate::ir::{Expr, ExprKind, Lit, Pat, Stmt};
use flick_ir::{Constructor, IrType, Lang, Rep, Span, TypeRef};

/// Splits non-escaping local variants across all blocks in `e`; returns
/// whether anything changed.
pub fn split_expr(e: &mut Expr, lang: &Known<'_>, preserve_types: bool) -> bool {
    if !e.any_node(&mut |n| matches!(n.kind, ExprKind::Block(..))) {
        return false;
    }
    let mut changed = false;
    e.walk_postorder_mut(&mut |node| {
        if let ExprKind::Block(stmts, result) = &mut node.kind {
            changed |= split_block(stmts, result, lang, preserve_types);
        }
    });
    changed
}

fn split_block(
    stmts: &mut Vec<Stmt>,
    result: &mut Expr,
    lang: &Known<'_>,
    preserve_types: bool,
) -> bool {
    let mut changed = false;
    let mut i = 0;
    while i < stmts.len() {
        let block_ctors = collect_block_ctors(&stmts[..i]);
        let Some(plan) = plan_split(stmts, i, result, &block_ctors, lang, preserve_types) else {
            i += 1;
            continue;
        };
        let Stmt::Let {
            pat: Pat::Bind(name),
            value,
            ..
        } = stmts.remove(i)
        else {
            unreachable!("plan_split requires Stmt::Let with Pat::Bind");
        };
        let replacement = build_init_stmts(value, &plan, &block_ctors, lang, preserve_types);
        let added = replacement.len();
        stmts.splice(i..i, replacement);
        let mut copy_counter = 0usize;
        for later in &mut stmts[i + added..] {
            rewrite_stmt_matches(later, &name, &plan, lang, preserve_types, &mut copy_counter);
        }
        rewrite_expr_matches(
            result,
            &name,
            &plan,
            lang,
            preserve_types,
            &mut copy_counter,
        );
        i += added;
        changed = true;
    }
    changed
}

struct CtorInfo {
    con: Constructor,
    field_tys: Vec<Option<TypeRef>>,
    /// A closed zero-allocation expression (literal or nullary constructor)
    /// observed in a branch for each field, if any.
    zero_samples: Vec<Option<Expr>>,
}

struct BranchSummary {
    ty_module: String,
    ty_name: String,
    ctors: Vec<CtorInfo>,
    is_branching: bool,
}

#[derive(Clone)]
enum FieldStorage {
    /// Immutable `Stmt::Let` local (used for direct single-ctor or single-ctor 1-field).
    Local(String),
    /// Mutable `Stmt::Var` initialized with `init`.
    Var { name: String, init: Box<Expr> },
}

enum InitStrategy {
    /// `let x = C a0 a1 ...` (possibly wrapped in blocks, no branching).
    DirectSingle,
    /// Branching, single constructor, zero read fields.
    SingleCtorZeroFields,
    /// Branching, single constructor, exactly one read field `fi` (uses `Stmt::Let`).
    SingleCtorOneField { field_index: usize },
    /// General case: `Stmt::Var` for tag (if `ctors.len() >= 2`) and each read field.
    VarSplit { tag_var: Option<String> },
}

struct SplitPlan {
    name: String,
    span: Span,
    ty_module: String,
    ty_name: String,
    ctors: Vec<CtorInfo>,
    read_fields: Vec<Vec<bool>>,
    /// Storage for `(ci, fi)` when `read_fields[ci][fi]` is true.
    storage: Vec<Vec<Option<FieldStorage>>>,
    strategy: InitStrategy,
}

impl SplitPlan {
    fn field_read_expr(&self, ci: usize, fi: usize, span: Span, preserve_types: bool) -> Expr {
        let ty = preserve_types
            .then(|| self.ctors[ci].field_tys[fi].clone())
            .flatten();
        match self.storage[ci][fi]
            .as_ref()
            .expect("read field has storage")
        {
            FieldStorage::Local(n) => Expr::with_ty(ExprKind::Local(n.clone()), span, ty),
            FieldStorage::Var { name, .. } => Expr::with_ty(ExprKind::Var(name.clone()), span, ty),
        }
    }
}

fn collect_block_ctors(prior: &[Stmt]) -> Vec<(String, Expr)> {
    let mut out = Vec::new();
    for stmt in prior {
        let Stmt::Let {
            pat: Pat::Bind(name),
            value,
            ..
        } = stmt
        else {
            continue;
        };
        if let Some((con, args)) = applied(value)
            && con.dicts == 0
            && con.rep == Rep::Tagged
            && args.len() == con.arity
            && args.iter().all(|a| {
                matches!(
                    a.kind,
                    ExprKind::Lit(_) | ExprKind::Local(_) | ExprKind::Con(_)
                )
            })
        {
            out.push((name.clone(), value.clone()));
        }
    }
    out
}

#[allow(clippy::too_many_lines)]
fn plan_split(
    stmts: &[Stmt],
    i: usize,
    result: &Expr,
    block_ctors: &[(String, Expr)],
    lang: &Known<'_>,
    preserve_types: bool,
) -> Option<SplitPlan> {
    let Stmt::Let {
        pat: Pat::Bind(name),
        value,
        ..
    } = &stmts[i]
    else {
        return None;
    };
    if value.uses(name) > 0 {
        return None;
    }
    let summary = summarize_branches(value, block_ctors)?;
    if summary.ctors.is_empty() || summary.ctors.iter().all(|c| c.con.arity == 0) {
        return None;
    }

    let mut uses = UseAnalysis::new(name, &summary);
    for stmt in &stmts[i + 1..] {
        uses.visit_stmt(stmt);
        if !uses.is_ok() {
            return None;
        }
    }
    uses.visit_expr(result);
    let read_fields = uses.into_read_fields()?;
    let span = value.span;

    if !summary.is_branching {
        debug_assert_eq!(summary.ctors.len(), 1);
        let mut storage_row = Vec::with_capacity(summary.ctors[0].con.arity);
        for (fi, &is_read) in read_fields[0].iter().enumerate() {
            if is_read {
                storage_row.push(Some(FieldStorage::Local(format!("{name}$f{fi}"))));
            } else {
                storage_row.push(None);
            }
        }
        return Some(SplitPlan {
            name: name.clone(),
            span,
            ty_module: summary.ty_module,
            ty_name: summary.ty_name,
            ctors: summary.ctors,
            read_fields,
            storage: vec![storage_row],
            strategy: InitStrategy::DirectSingle,
        });
    }

    if summary.ctors.len() == 1 {
        let read_indices: Vec<usize> = read_fields[0]
            .iter()
            .enumerate()
            .filter_map(|(fi, &r)| r.then_some(fi))
            .collect();
        if read_indices.is_empty() {
            let arity0 = summary.ctors[0].con.arity;
            return Some(SplitPlan {
                name: name.clone(),
                span,
                ty_module: summary.ty_module,
                ty_name: summary.ty_name,
                ctors: summary.ctors,
                read_fields,
                storage: vec![vec![None; arity0]],
                strategy: InitStrategy::SingleCtorZeroFields,
            });
        }
        if read_indices.len() == 1 {
            let fi = read_indices[0];
            let mut storage_row = vec![None; summary.ctors[0].con.arity];
            storage_row[fi] = Some(FieldStorage::Local(format!("{name}$f{fi}")));
            return Some(SplitPlan {
                name: name.clone(),
                span,
                ty_module: summary.ty_module,
                ty_name: summary.ty_name,
                ctors: summary.ctors,
                read_fields,
                storage: vec![storage_row],
                strategy: InitStrategy::SingleCtorOneField { field_index: fi },
            });
        }
    }

    // General VarSplit case: require a valid zero-allocation initializer for
    // every read field so `Stmt::Var` stays typed and allocation-free.
    let none_con = summary
        .ctors
        .iter()
        .find(|c| {
            c.con.arity == 0 && c.con.dicts == 0 && lang.is(Lang::None, &c.con.module, &c.con.name)
        })
        .map(|c| &c.con);

    let mut storage = Vec::with_capacity(summary.ctors.len());
    for (ci, ctor) in summary.ctors.iter().enumerate() {
        let mut row = Vec::with_capacity(ctor.con.arity);
        for fi in 0..ctor.con.arity {
            if read_fields[ci][fi] {
                let init = zero_init_expr(
                    ctor.field_tys[fi].as_ref(),
                    ctor.zero_samples[fi].as_ref(),
                    none_con,
                    lang,
                    span,
                    preserve_types,
                )?;
                let var_name = if summary.ctors.len() == 1 {
                    format!("{name}$f{fi}")
                } else {
                    format!("{name}$c{ci}f{fi}")
                };
                row.push(Some(FieldStorage::Var {
                    name: var_name,
                    init: Box::new(init),
                }));
            } else {
                row.push(None);
            }
        }
        storage.push(row);
    }

    let tag_var = (summary.ctors.len() >= 2).then(|| format!("{name}$t"));
    Some(SplitPlan {
        name: name.clone(),
        span,
        ty_module: summary.ty_module,
        ty_name: summary.ty_name,
        ctors: summary.ctors,
        read_fields,
        storage,
        strategy: InitStrategy::VarSplit { tag_var },
    })
}

fn named_lang_type(lang: &Known<'_>, role: Lang) -> Option<TypeRef> {
    let (m, n) = lang.get(role)?;
    Some(TypeRef::new(IrType::Named {
        module: m.to_owned(),
        name: n.to_owned(),
        args: Vec::new(),
    }))
}

fn zero_init_expr(
    field_ty: Option<&TypeRef>,
    sample: Option<&Expr>,
    none_con: Option<&Constructor>,
    lang: &Known<'_>,
    span: Span,
    preserve_types: bool,
) -> Option<Expr> {
    // Prefer a zero literal derived from the field's declared primitive type.
    if let Some(ty) = field_ty {
        if let Some((m, n)) = ty.as_bare_con() {
            let lit = if lang.is(Lang::Int, m, n) {
                Some(Lit::Int(0))
            } else if lang.is(Lang::Int8, m, n) {
                Some(Lit::Int8(0))
            } else if lang.is(Lang::Int16, m, n) {
                Some(Lit::Int16(0))
            } else if lang.is(Lang::Int64, m, n) {
                Some(Lit::Int64(0))
            } else if lang.is(Lang::UInt8, m, n) {
                Some(Lit::UInt8(0))
            } else if lang.is(Lang::UInt16, m, n) {
                Some(Lit::UInt16(0))
            } else if lang.is(Lang::UInt32, m, n) {
                Some(Lit::UInt32(0))
            } else if lang.is(Lang::UInt64, m, n) {
                Some(Lit::UInt64(0))
            } else if lang.is(Lang::Float, m, n) {
                Some(Lit::Float(0.0))
            } else if lang.is(Lang::Float32, m, n) {
                Some(Lit::Float32(0.0))
            } else if lang.is(Lang::Bool, m, n) {
                Some(Lit::Bool(false))
            } else if lang.is(Lang::String, m, n) {
                Some(Lit::String(String::new()))
            } else if lang.is(Lang::Unit, m, n) {
                Some(Lit::Unit)
            } else if lang.is(Lang::BigInt, m, n) {
                Some(Lit::BigInt("0".to_owned()))
            } else {
                None
            };
            if let Some(lit) = lit {
                return Some(Expr::with_ty(
                    ExprKind::Lit(lit),
                    span,
                    preserve_types.then(|| ty.clone()),
                ));
            }
        }
        // For `Option T`, reuse a zero-allocation `None` singleton instantiated at `T`.
        if let IrType::Named { module, name, args } = &**ty
            && lang.is(Lang::Option, module, name)
            && let Some(none) = none_con
        {
            let mut con = none.clone();
            con.type_args.clone_from(args);
            return Some(Expr::with_ty(
                ExprKind::Con(con),
                span,
                preserve_types.then(|| ty.clone()),
            ));
        }
    }
    // Fall back to a closed zero-allocation sample observed directly in a branch
    // (such as `None` in `Some None`, or a literal in untyped IR tests).
    if let Some(sample) = sample {
        let mut init = sample.clone();
        init.span = span;
        if preserve_types && init.ty.is_none() {
            init.ty = field_ty.cloned();
        }
        return Some(init);
    }
    None
}
