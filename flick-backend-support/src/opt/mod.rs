//! The release optimizer: typed IR passes that keep every observable
//! contract of the debug lowering. Rules: `docs/src/content/docs/reference/codegen.md`.
//!
//! - [`devirt`]: a default an instance takes as its own method, the code of
//!   methods of known instances, and a `match` of a known constructor;
//! - [`specialize`]: a copy of a function of the module for the numeric
//!   instances it is called with, whose methods become operators;
//! - [`inline`]: known full applications of small pure functions of the
//!   module, and beta reduction;
//! - [`project`]: a known projection, a path of field reads, applied or
//!   mapped over a list by `List.map`, is its reads;
//! - [`known`]: a function that chooses what it gives is inlined where that
//!   spares an object, and a `match` goes to where its data is known, so a
//!   value built only to be taken apart is not built;
//! - [`fold`]: literal expressions with exact JS semantics, constant branches;
//! - [`shape`]: `List.length`, `List.get` and field reads of literals;
//! - alias and constant propagation, and moving a pure value that cannot
//!   throw to its one use;
//! - [`fuse`]: `Seq` and `List` combinators of a `for` run in its loop;
//! - [`lazy`]: lazy cells a program need not make: one nothing reads, one of
//!   a value, made done, and one forced where it is made; a force of a cell an
//!   earlier force left done; a pure, loop-invariant lazy hoisted out of a
//!   loop; and no state for a `let lazy` read once;
//! - [`sroa`]: temporary records and tuples split into their parts;
//! - dead code: unused pure bindings and private top-level values.
//!
//! Code generation adds the rest in release: worker functions for known
//! full applications (`add$2`) and direct methods of canonical instances.
//! Nothing here reassociates arithmetic, folds `x * 0`, runs or memoizes a
//! task, merges layers, moves a service lookup across `provide` or drops a
//! runtime call: only pure code is rewritten, and the lazy cells of [`lazy`],
//! each a contextual equivalence of the core.

mod beta;
pub mod cost;
pub mod devirt;
mod eta;
pub mod eval;
mod fold;
mod fuse;
mod inline;
mod js_math;
mod known;
mod lazy;
#[cfg(feature = "native-project")]
mod legacy_bare;
mod project;
mod shape;
mod specialize;
mod sroa;
pub mod tuple_match;
mod types;
mod walk;
pub use cost::{
    CostScope, InlineBudget, InlineCost, LocalBinding, ModuleInlineStats, NoInlineCost,
    OptimizeContext, OptimizeReport, ResultContext, module_ir_nodes,
};
#[cfg(feature = "native-project")]
pub use legacy_bare::{strip_legacy_bare_generic, strip_legacy_bare_types};
pub use walk::{Arity, arity, rename};

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::{mem, ptr};

use crate::ir::{Expr, ExprKind, IrType, Item, ItemKind, Lit, Module, Pat, Stmt};
pub use fold::{js_number, json_string};
pub use js_math::js_log;
pub use specialize::{Generic, names_only};
use walk::{droppable, each_strict_use, each_use, inert, partial};

/// Rounds of inlining: a body inlined in the first may inline again.
const ROUNDS: usize = 2;

/// How many functions in a row are inlined into each other where that
/// spares an object, as a chain of combinators is.
const STEPS: usize = 8;

/// The arity known of a value of another module that is no function.
const NO_ARITY: usize = usize::MAX;

/// The values of the other modules of the build, by module and name: their
/// type and dictionary parameters and body, when the body names only what
/// its module exports.
pub type Generics<'a> = &'a dyn Fn(&str, &str) -> Option<Generic>;

/// Optimizes `module` in place; `exported` tells the values importers see,
/// `generics` what [`specialize`] may copy, [`inline`] may inline and the
/// evaluator may run from other modules, `arity` how many arguments a
/// function of another module takes before its body runs.
pub fn optimize(
    module: &mut Module,
    exported: &dyn Fn(&str) -> bool,
    generics: Generics,
    arity: Arity,
    lang: &crate::Known<'_>,
    builtin: &dyn Fn(&str) -> bool,
) {
    let config = eval::EvalConfig::default();
    let _ = optimize_with_eval(
        module,
        exported,
        generics,
        arity,
        lang,
        builtin,
        &config,
        &eval::NoPrimitives,
    );
}

/// [`optimize_with_eval`] in legacy bare-constructor mode (for backends that
/// have not migrated to full IR 0.14 layout types yet).
#[cfg(feature = "native-project")]
#[allow(
    clippy::too_many_arguments,
    reason = "explicit optimizer configuration boundary"
)]
pub fn optimize_legacy_bare(
    module: &mut Module,
    exported: &dyn Fn(&str) -> bool,
    generics: Generics,
    arity: Arity,
    lang: &crate::Known<'_>,
    builtin: &dyn Fn(&str) -> bool,
    eval_config: &eval::EvalConfig,
    primitives: &dyn eval::PrimitiveEval,
) -> eval::EvalCounters {
    let ctx = OptimizeContext {
        exported,
        generics,
        definitions: generics,
        arity,
        lang,
        builtin,
        eval_config,
        primitives,
        inline_cost: &NoInlineCost,
    };
    optimize_inner(module, &ctx, false).eval
}

/// [`optimize`], with explicit evaluator budgets and a target [`eval::PrimitiveEval`]
/// hook, returning stable internal outcome counters.
#[allow(
    clippy::too_many_arguments,
    reason = "explicit optimizer configuration boundary"
)]
pub fn optimize_with_eval(
    module: &mut Module,
    exported: &dyn Fn(&str) -> bool,
    generics: Generics,
    arity: Arity,
    lang: &crate::Known<'_>,
    builtin: &dyn Fn(&str) -> bool,
    eval_config: &eval::EvalConfig,
    primitives: &dyn eval::PrimitiveEval,
) -> eval::EvalCounters {
    let ctx = OptimizeContext {
        exported,
        generics,
        definitions: generics,
        arity,
        lang,
        builtin,
        eval_config,
        primitives,
        inline_cost: &NoInlineCost,
    };
    optimize_inner(module, &ctx, true).eval
}

/// Optimizes `module` in place with both [`eval::PrimitiveEval`] and a target
/// [`InlineCost`] model, returning evaluator and per-module inlining statistics;
/// the evaluator runs the `definitions` of other modules, not only `generics`.
pub fn optimize_with_cost(module: &mut Module, ctx: &OptimizeContext<'_>) -> OptimizeReport {
    optimize_inner(module, ctx, true)
}

fn optimize_inner(
    module: &mut Module,
    ctx: &OptimizeContext<'_>,
    preserve_types: bool,
) -> OptimizeReport {
    let ir_nodes_before = module_ir_nodes(module);
    tuple_match::fold_tuple_matches(module);
    let preserve_types = cfg!(feature = "typed-ir") && preserve_types;
    let mut fresh = 0;
    let foreign = inline::Foreign::new(ctx.generics, ctx.builtin);
    let found: RefCell<HashMap<String, usize>> = RefCell::default();
    let elsewhere = |m: &str, name: &str| {
        let key = format!("{m}.{name}");
        let known = found.borrow().get(&key).copied();
        let taken = known.unwrap_or_else(|| {
            let taken = (ctx.arity)(m, name).unwrap_or(NO_ARITY);
            found.borrow_mut().insert(key, taken);
            taken
        });
        (taken != NO_ARITY).then_some(taken)
    };
    devirt::defaults(
        module,
        &devirt::Lookup::new(module, ctx.generics, ctx.lang),
        &mut fresh,
    );
    specialize::specialize_with_types(module, ctx.generics, ctx.lang, preserve_types);
    let budget = ctx.inline_cost.budget();
    let mut state = RoundState {
        fresh,
        module_steps: ctx.eval_config.max_module_steps,
        retries: eval::RetryTracker::default(),
        counters: eval::EvalCounters::default(),
        inline_stats: ModuleInlineStats {
            ir_nodes_before,
            max_module_growth: budget.max_module_growth,
            ..ModuleInlineStats::default()
        },
        preserve_types,
    };
    for _ in 0..ROUNDS {
        run_round(module, ctx, &foreign, &elsewhere, &mut state);
    }
    for item in &mut module.items {
        for body in bodies(item) {
            lazy::localize(body, ctx.lang);
        }
    }
    unused_items(module, ctx.exported);
    state.inline_stats.ir_nodes_after = module_ir_nodes(module);
    OptimizeReport {
        eval: state.counters,
        inline: state.inline_stats,
    }
}

struct RoundState {
    fresh: usize,
    module_steps: u32,
    retries: eval::RetryTracker,
    counters: eval::EvalCounters,
    inline_stats: ModuleInlineStats,
    preserve_types: bool,
}

fn run_round(
    module: &mut Module,
    ctx: &OptimizeContext<'_>,
    foreign: &inline::Foreign<'_>,
    elsewhere: &dyn Fn(&str, &str) -> Option<usize>,
    st: &mut RoundState,
) {
    eta::module(module, elsewhere);
    constants(module, ctx.lang, st.preserve_types);
    let lookup = devirt::Lookup::new(module, ctx.generics, ctx.lang);
    let candidates = inline::candidates(&module.name, &module.items, ctx.exported);
    let own: HashMap<String, usize> = module
        .items
        .iter()
        .filter_map(walk::arity)
        .map(|(n, a)| (n.to_owned(), a))
        .collect();
    let mod_name = module.name.clone();
    let cost_round = cost::CostRound::new(&mod_name, &module.items, ctx);
    let arities = |m: &str, n: &str| {
        if m == mod_name {
            own.get(n).copied()
        } else {
            elsewhere(m, n)
        }
    };
    for item in &mut module.items {
        let mode = cost::CostRound::mode_of(item);
        for body in bodies(item) {
            devirt::methods(body, &lookup, &mut st.fresh, 0);
            inline::inline(
                body,
                &mod_name,
                &candidates,
                foreign,
                &mut st.fresh,
                st.preserve_types,
            );
            project::projections(
                body,
                &mod_name,
                &candidates,
                foreign,
                ctx.lang,
                &mut st.fresh,
            );
            fuse::fuse(body, &mut st.fresh, ctx.lang);
            lazy::hoist(body, &mut st.fresh, ctx.lang);
            simplify_with(body, &arities, ctx.lang, st.preserve_types);
            for _ in 0..STEPS {
                let mut inlined = inline::shaped(
                    body,
                    foreign,
                    &mut st.fresh,
                    &mut Vec::new(),
                    st.preserve_types,
                );
                if let Some(cr) = &cost_round {
                    inlined |= cr.run_body(
                        body,
                        mode,
                        ctx,
                        foreign,
                        &arities,
                        st.preserve_types,
                        &mut st.fresh,
                        &mut st.inline_stats,
                    );
                }
                if !(inlined
                    | known::branches(body, &mut st.fresh)
                    | devirt::named_scrutinees(body, &mut st.fresh, ctx.lang, st.preserve_types)
                    | shape::shapes(body, &mut st.fresh, ctx.primitives, st.preserve_types))
                {
                    break;
                }
                simplify_with(body, &arities, ctx.lang, st.preserve_types);
            }
            if lazy::hoist(body, &mut st.fresh, ctx.lang) {
                simplify_with(body, &arities, ctx.lang, st.preserve_types);
            }
        }
    }
    let eval_lookup = devirt::Lookup::new(module, ctx.definitions, ctx.lang);
    if eval::run_module_pass_with_types(
        module,
        ctx.exported,
        &eval_lookup,
        ctx.definitions,
        ctx.lang,
        ctx.primitives,
        ctx.eval_config,
        &mut st.module_steps,
        &mut st.retries,
        &mut st.counters,
        st.preserve_types,
    ) {
        for item in &mut module.items {
            for body in bodies(item) {
                simplify_with(body, &arities, ctx.lang, st.preserve_types);
            }
        }
    }
}

fn bodies(item: &mut Item) -> Vec<&mut Expr> {
    match &mut item.kind {
        ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => vec![body],
        ItemKind::Instance { methods, .. } => methods.iter_mut().map(|(_, m)| m).collect(),
        ItemKind::Foreign(_) | ItemKind::Constructor(_) | ItemKind::Service { .. } => Vec::new(),
    }
}

/// Simplifies `e` until nothing changes, a few times at most.
pub fn simplify(e: &mut Expr, lang: &crate::Known<'_>) {
    simplify_with(e, &|_, _| None, lang, cfg!(feature = "typed-ir"));
}

/// [`simplify`], knowing how many arguments the functions `arity` names take.
fn simplify_with(e: &mut Expr, arity: Arity, lang: &crate::Known<'_>, preserve_types: bool) {
    for _ in 0..8 {
        if !pass(e, arity, lang, preserve_types) {
            return;
        }
    }
}

fn pass(e: &mut Expr, arity: Arity, lang: &crate::Known<'_>, preserve_types: bool) -> bool {
    if let ExprKind::WithOwnerEvidence(owner, call) = &mut e.kind {
        let mut changed = pass(owner, arity, lang, preserve_types);
        call.each_child_mut(&mut |child| changed |= pass(child, arity, lang, preserve_types));
        return changed;
    }
    // the owner is the call's: in another shape of it, the first call code
    // generation meets would take it, maybe one inside its argument
    if let ExprKind::Within(_, call) = &mut e.kind {
        let mut changed = false;
        call.each_child_mut(&mut |c| changed |= pass(c, arity, lang, preserve_types));
        return changed;
    }
    let mut changed = false;
    e.each_child_mut(&mut |c| changed |= pass(c, arity, lang, preserve_types));
    changed |= walk::ordered(e, arity);
    changed |= specialize::operator(e, lang, preserve_types)
        | fold::fold(e, lang, preserve_types)
        | beta::beta(e, preserve_types)
        | devirt::known_match(e, lang, preserve_types)
        | lazy::cells(e, lang);
    changed |= known::named_again(e);
    if let ExprKind::Block(stmts, result) = &mut e.kind {
        changed |= devirt::known_lets(stmts);
        changed |= known::scrutinees(stmts, result);
        changed |= lazy::unnamed(stmts, result, lang);
        changed |= lazy::forced_again(stmts, result, lang);
        changed |= lazy::state_once(stmts, result);
        changed |= flatten(stmts, result);
        changed |= sroa::split(stmts, result);
        changed |= propagate(stmts, result, arity);
        changed |= dead(stmts, result, arity);
        if stmts.is_empty() {
            let result = mem::replace(&mut **result, Expr::new(ExprKind::Lit(Lit::Unit), e.span));
            *e = result;
            changed = true;
        }
    }
    changed
}

/// Hoists inner statements from let bindings, expression statements and block results:
/// locals are unique in a definition, so nothing is captured differently.
fn flatten(stmts: &mut Vec<Stmt>, result: &mut Box<Expr>) -> bool {
    let nested = |s: &Stmt| {
        matches!(
            s,
            Stmt::Let { value, .. } | Stmt::Expr(value) if matches!(value.kind, ExprKind::Block(..))
        )
    };
    if !stmts.iter().any(nested) && !matches!(result.kind, ExprKind::Block(..)) {
        return false;
    }
    let mut out = Vec::with_capacity(stmts.len());
    for stmt in mem::take(stmts) {
        match stmt {
            Stmt::Let {
                pat: p,
                binder_types,
                value:
                    Expr {
                        kind: ExprKind::Block(inner, value),
                        ..
                    },
            } => {
                out.extend(inner);
                out.push(Stmt::Let {
                    pat: p,
                    binder_types,
                    value: *value,
                });
            }
            Stmt::Expr(Expr {
                kind: ExprKind::Block(inner, value),
                ..
            }) => {
                out.extend(inner);
                out.push(Stmt::Expr(*value));
            }
            other => out.push(other),
        }
    }
    while let ExprKind::Block(inner, value) = &mut result.kind {
        out.append(inner);
        let value = mem::replace(
            &mut **value,
            Expr::new(ExprKind::Lit(Lit::Unit), result.span),
        );
        **result = value;
    }
    *stmts = out;
    true
}

/// A value whose copies are as cheap as the binding: a literal, a name.
fn atom(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(Lit::String(s)) => s.len() <= 32,
        ExprKind::Lit(_) | ExprKind::Local(_) | ExprKind::Global { .. } | ExprKind::Con(_) => true,
        ExprKind::Neg(_, inner) => matches!(inner.kind, ExprKind::Lit(_)),
        _ => false,
    }
}

include!("propagation.rs");

/// Replaces the uses of a top-level value of the module bound to a literal
/// with the literal, as `ReScript` does; `unused_items` drops it if private.
fn constants(module: &mut Module, lang: &crate::Known<'_>, preserve_types: bool) {
    let literals: Vec<(String, Expr)> = module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Value {
                name, dicts, body, ..
            } if dicts.is_empty() && atom(body) && fold::constant(body, lang).is_some() => {
                Some((name.clone(), body.clone()))
            }
            _ => None,
        })
        .collect();
    if literals.is_empty() {
        return;
    }
    for item in &mut module.items {
        for body in bodies(item) {
            replace_globals(body, &module.name, &literals, preserve_types);
        }
    }
}

fn replace_globals(e: &mut Expr, module: &str, literals: &[(String, Expr)], preserve_types: bool) {
    if let ExprKind::Global {
        module: m, name, ..
    } = &e.kind
        && m == module
        && let Some((_, value)) = literals.iter().find(|(n, _)| n == name)
    {
        let ty = preserve_types
            .then(|| e.ty.clone().or_else(|| value.ty.clone()))
            .flatten();
        *e = Expr::with_ty(value.kind.clone(), e.span, ty);
        return;
    }
    e.each_child_mut(&mut |c| replace_globals(c, module, literals, preserve_types));
}

/// Drops private top-level values nothing reaches whose definition shows
/// nothing when the module loads.
fn unused_items(module: &mut Module, exported: &dyn Fn(&str) -> bool) {
    loop {
        let mut used = BTreeSet::new();
        for item in &module.items {
            item.each_body(&mut |e| globals(e, &module.name, &mut used));
        }
        let before = module.items.len();
        module.items.retain(|item| match &item.kind {
            ItemKind::Value {
                name, dicts, body, ..
            } => {
                exported(name)
                    || name.contains('$')
                    || used.contains(name)
                    || !(dicts.is_empty() && droppable(body))
            }
            _ => true,
        });
        if module.items.len() == before {
            return;
        }
    }
}

fn globals(e: &Expr, module: &str, out: &mut BTreeSet<String>) {
    if let ExprKind::Global {
        module: m, name, ..
    } = &e.kind
        && m == module
    {
        out.insert(name.clone());
    }
    e.each_child(&mut |c| globals(c, module, out));
}

#[cfg(test)]
mod context_tests;
#[cfg(test)]
mod flatten_tests;
#[cfg(all(test, feature = "typed-ir"))]
mod specialize_tests;
