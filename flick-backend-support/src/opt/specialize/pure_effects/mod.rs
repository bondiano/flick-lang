//! Pure-stage specialization for effect-polymorphic functions and redundant
//! `StorageOp::AtOnce` elimination (`#2279`).
//!
//! When an effect-polymorphic function (whose own body performs no runtime
//! operations except invoking callback parameter(s) and direct self-recursion)
//! is called at a saturated site with pure-lifted callbacks (`Lift::Stage`
//! from `Pure` to `Runtime`), this pass clones a `Stage::Pure` copy in the
//! calling module, rewrites the call to `Stage::Pure`, and strips the callback
//! `Lift` wrappers. A companion cleanup strips any `StorageOp::AtOnce` wrapper
//! whose body no longer contains any runtime evaluation, restoring direct
//! zero-overhead pure calls across JS (`rt`/`effect`), Go, VM, and WASM.

mod analyze;
mod rewrite;
#[cfg(test)]
mod tests;

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::mem;

use flick_ir::{Expr, ExprKind, Item, ItemKind, Lift, Lit, Module, Pat, Span, Stage, StorageOp};

use super::{Generic, mark_no_alloc, no_alloc};
use crate::opt::Generics;
use crate::opt::bodies;
use crate::opt::walk::{respan, size};
use analyze::{
    SelfTarget, body_is_pure_specializable, inspect_app_chain, is_pure_eval, pure_to_runtime_arity,
};
use rewrite::{RewriteTarget, rewrite_app_chain, rewrite_body_pure};

const MAX_PURE_CALLEE_NODES: usize = 256;
const MAX_PURE_COPIES_PER_CALLEE: usize = 8;
const MAX_PURE_MODULE_COPIES: usize = 64;
const MAX_PURE_MODULE_GROWTH_NODES: usize = 8_192;

struct PurePending {
    copy: String,
    type_params: Vec<String>,
    inline: Option<flick_ir::InlineHint>,
    optimize: Option<flick_ir::OptimizeMode>,
    no_alloc: Option<Span>,
    body: Expr,
}

struct PureState {
    this_module: String,
    preserve_types: bool,
    made: HashMap<String, String>,
    used_names: HashSet<String>,
    per_callee_copies: HashMap<(String, String), usize>,
    total_copies: usize,
    total_growth_nodes: usize,
    pending: Vec<PurePending>,
}

/// Specializes calls to effect-polymorphic functions invoked with pure-lifted
/// callbacks into `Stage::Pure` copies, then strips redundant `AtOnce` frames.
pub(in crate::opt) fn specialize_pure_effects(
    module: &mut Module,
    definitions: Generics,
    preserve_types: bool,
) {
    let own: HashMap<String, Generic> = module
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
            } if item.allows_optimization() && dicts.is_empty() => Some((
                name.clone(),
                Generic {
                    type_params: type_params.clone(),
                    dicts: Vec::new(),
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
        .collect();
    let used_names: HashSet<String> = module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Value { name, .. } => Some(name.clone()),
            _ => None,
        })
        .collect();
    let this = module.name.clone();
    let mut found: HashMap<(String, String), Option<Generic>> = HashMap::new();
    let mut find = |m: &str, name: &str| -> Option<Generic> {
        if m == this {
            return own.get(name).cloned();
        }
        found
            .entry((m.to_owned(), name.to_owned()))
            .or_insert_with(|| {
                let head = definitions.head(m, name)?;
                let wanted = head.optimize != Some(flick_ir::OptimizeMode::None)
                    && head.dicts.is_empty()
                    && runs_at_runtime(&head.body);
                if wanted {
                    definitions.body(m, name)
                } else {
                    None
                }
            })
            .clone()
    };
    let mut state = PureState {
        this_module: this.clone(),
        preserve_types,
        made: HashMap::new(),
        used_names,
        per_callee_copies: HashMap::new(),
        total_copies: 0,
        total_growth_nodes: 0,
        pending: Vec::new(),
    };
    for item in &mut module.items {
        for body in bodies(item) {
            rewrite_calls(body, &mut find, &mut state);
        }
    }
    while let Some(mut next) = state.pending.pop() {
        rewrite_calls(&mut next.body, &mut find, &mut state);
        let span = next.body.span;
        let ty = preserve_types.then(|| next.body.ty.clone()).flatten();
        mark_no_alloc(module, &next.copy, next.no_alloc);
        module.items.push(Item {
            kind: ItemKind::Value {
                name: next.copy,
                type_params: next.type_params,
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty,
                inline: next.inline,
                optimize: next.optimize,
                body: next.body,
            },
            span,
        });
    }
    for item in &mut module.items {
        for body in bodies(item) {
            settle_pure_lifts(body);
        }
    }
    strip_pure_at_once(module);
}

/// Gives a pure function where a pure one is expected, without running it
/// through the runtime: a lambda written at a runtime stage whose body
/// performs nothing there, such as a field of a record of callbacks, and a
/// pure function lifted to that stage and back.
fn settle_pure_lifts(e: &mut Expr) {
    if !e.any_node(&mut |n| matches!(&n.kind, ExprKind::Lift(_, lift) if runtime_to_pure(lift))) {
        return;
    }
    e.walk_postorder_mut(&mut |node| {
        let ExprKind::Lift(inner, lift) = &mut node.kind else {
            return;
        };
        if !runtime_to_pure(lift) {
            return;
        }
        let pure = match &mut inner.kind {
            ExprKind::Lift(function, back) if pure_to_runtime_arity(back) == Some(1) => {
                &mut **function
            }
            ExprKind::Lambda { params, body } => match &mut params[..] {
                [param] if param.stage == Stage::Runtime && is_pure_eval(body) => {
                    param.stage = Stage::Pure;
                    &mut **inner
                }
                _ => return,
            },
            _ => return,
        };
        let unit = Expr::new(ExprKind::Lit(Lit::Unit), pure.span);
        let mut pure = mem::replace(pure, unit);
        if node.ty.is_some() {
            pure.ty = node.ty.take();
        }
        *node = pure;
    });
}

/// Whether `lift` runs a function of one stage at once and lifts nothing
/// else.
fn runtime_to_pure(lift: &Lift) -> bool {
    matches!(
        lift,
        Lift::Stage {
            param: None,
            from: Stage::Runtime,
            to: Stage::Pure,
            result: None,
        }
    )
}

/// Removes `StorageOp::AtOnce(inner)` wrappers whose `inner` performs no
/// runtime evaluation (e.g. after pure-stage specialization or inlining).
pub(in crate::opt) fn strip_pure_at_once(module: &mut Module) {
    for item in &mut module.items {
        for body in bodies(item) {
            strip_at_once_expr(body);
        }
    }
}

fn strip_at_once_expr(e: &mut Expr) {
    if !e.any_node(&mut |n| matches!(n.kind, ExprKind::Storage(_))) {
        return;
    }
    e.walk_postorder_mut(&mut |node| {
        if let ExprKind::Storage(storage) = &mut node.kind
            && storage.op == StorageOp::AtOnce
            && storage.operands.len() == 1
            && is_pure_eval(&storage.operands[0])
        {
            let inner = storage.operands.pop().expect("single AtOnce argument");
            *node = inner;
        }
    });
}

/// Whether `function` takes an argument at a runtime stage, so that it may
/// have a pure copy.
fn runs_at_runtime(function: &Expr) -> bool {
    matches!(&function.kind, ExprKind::Lambda { params, .. }
        if params.iter().any(|p| p.stage == Stage::Runtime))
}

fn rewrite_calls(
    e: &mut Expr,
    find: &mut dyn FnMut(&str, &str) -> Option<Generic>,
    state: &mut PureState,
) {
    if !e.any_node(&mut |n| {
        matches!(
            n.kind,
            ExprKind::App {
                stage: Stage::Runtime,
                ..
            }
        )
    }) {
        return;
    }
    e.walk_postorder_mut(&mut |node| rewrite_calls_here(node, find, state));
}

fn rewrite_calls_here(
    e: &mut Expr,
    find: &mut dyn FnMut(&str, &str) -> Option<Generic>,
    state: &mut PureState,
) {
    let ExprKind::App {
        stage: Stage::Runtime,
        ..
    } = &e.kind
    else {
        return;
    };

    let Some(analyze::AppChainInfo {
        module: callee_mod,
        name: callee_name,
        arity,
        pure_cbs,
    }) = inspect_app_chain(e)
    else {
        return;
    };
    let Some(generic) = find(&callee_mod, &callee_name) else {
        return;
    };
    let ExprKind::Lambda { params, body } = &generic.body.kind else {
        return;
    };
    if params.len() != arity
        || !params.iter().any(|p| p.stage == Stage::Runtime)
        || params.iter().any(|p| p.stage == Stage::Sync)
        || size(&generic.body) > MAX_PURE_CALLEE_NODES
    {
        return;
    }

    let mut cb_params: HashMap<String, usize> = HashMap::new();
    let mut cb_param_indices: Vec<(usize, String, usize)> = Vec::new();
    for &(idx, cb_arity) in &pure_cbs {
        let Some(param) = params.get(idx) else {
            return;
        };
        let Pat::Bind(name) = &param.pat else {
            return;
        };
        cb_params.insert(name.clone(), cb_arity);
        cb_param_indices.push((idx, name.clone(), cb_arity));
    }
    let self_target = SelfTarget {
        module: &callee_mod,
        name: &callee_name,
        arity,
        cb_param_indices: &cb_param_indices,
    };
    let mut shadowed = HashSet::new();
    if !body_is_pure_specializable(body, &cb_params, &self_target, &mut shadowed) {
        return;
    }

    let key = build_key(&callee_mod, &callee_name, &pure_cbs);
    let Some(copy_name) = get_or_build_pure_copy(
        state,
        &callee_mod,
        &callee_name,
        e.span,
        &generic,
        &cb_params,
        &cb_param_indices,
        key,
    ) else {
        return;
    };

    let cb_set: HashSet<usize> = pure_cbs.iter().map(|&(i, _)| i).collect();
    rewrite_app_chain(
        e,
        &state.this_module,
        &copy_name,
        arity,
        &cb_set,
        state.preserve_types,
    );
}

#[allow(clippy::too_many_arguments)]
fn get_or_build_pure_copy(
    state: &mut PureState,
    callee_mod: &str,
    callee_name: &str,
    call_span: flick_ir::Span,
    generic: &Generic,
    cb_params: &HashMap<String, usize>,
    cb_param_indices: &[(usize, String, usize)],
    key: String,
) -> Option<String> {
    if let Some(existing) = state.made.get(&key) {
        return Some(existing.clone());
    }
    let callee_key = (callee_mod.to_owned(), callee_name.to_owned());
    let callee_count = state
        .per_callee_copies
        .get(&callee_key)
        .copied()
        .unwrap_or(0);
    let nodes = size(&generic.body);
    if callee_count >= MAX_PURE_COPIES_PER_CALLEE
        || state.total_copies >= MAX_PURE_MODULE_COPIES
        || state.total_growth_nodes + nodes > MAX_PURE_MODULE_GROWTH_NODES
    {
        return None;
    }
    let copy = allocate_pure_name(
        &state.this_module,
        callee_mod,
        callee_name,
        cb_param_indices,
        &mut state.used_names,
    );
    state.made.insert(key, copy.clone());
    *state.per_callee_copies.entry(callee_key).or_insert(0) += 1;
    state.total_copies += 1;
    state.total_growth_nodes += nodes;

    let mut cloned = generic.body.clone();
    let mut no_alloc = generic.no_alloc;
    if callee_mod != state.this_module {
        respan(&mut cloned, call_span);
        no_alloc = no_alloc.and(Some(call_span));
    }
    if let ExprKind::Lambda { params, body } = &mut cloned.kind {
        for param in params.iter_mut() {
            if param.stage == Stage::Runtime {
                param.stage = Stage::Pure;
            }
        }
        #[cfg(feature = "typed-ir")]
        if state.preserve_types {
            for &(idx, _, cb_arity) in cb_param_indices {
                if let Some(ty) = params[idx].ty.take() {
                    params[idx].ty = Some(rewrite::purify_fun_type(&ty, cb_arity));
                }
                for (_, bty) in &mut params[idx].binder_types {
                    *bty = rewrite::purify_fun_type(bty, cb_arity);
                }
            }
        }
        let target = RewriteTarget {
            old_mod: callee_mod,
            old_name: callee_name,
            new_mod: &state.this_module,
            new_name: &copy,
            arity: params.len(),
            cb_params,
            cb_param_indices,
            preserve_types: state.preserve_types,
        };
        let mut shadowed = HashSet::new();
        rewrite_body_pure(body, &target, &mut shadowed);
    }
    #[cfg(feature = "typed-ir")]
    if state.preserve_types
        && let Some(ty) = cloned.ty.take()
    {
        cloned.ty = Some(rewrite::purify_callee_type(&ty, cb_param_indices));
    }

    let type_params = if state.preserve_types {
        generic.type_params.clone()
    } else {
        Vec::new()
    };
    state.pending.push(PurePending {
        copy: copy.clone(),
        type_params,
        inline: generic.inline,
        optimize: generic.optimize,
        no_alloc,
        body: cloned,
    });
    Some(copy)
}

fn build_key(module: &str, name: &str, pure_cbs: &[(usize, usize)]) -> String {
    let mut key = format!("{module}.{name}|");
    for (k, (idx, arity)) in pure_cbs.iter().enumerate() {
        if k > 0 {
            key.push(',');
        }
        let _ = write!(key, "{idx}:{arity}");
    }
    key
}

fn allocate_pure_name(
    this_module: &str,
    callee_mod: &str,
    callee_name: &str,
    cb_param_indices: &[(usize, String, usize)],
    used_names: &mut HashSet<String>,
) -> String {
    let owner = if callee_mod == this_module {
        String::new()
    } else {
        format!("{}$", callee_mod.replace('.', "$"))
    };
    let suffix = if cb_param_indices.is_empty() {
        "pure".to_owned()
    } else {
        let parts: Vec<String> = cb_param_indices
            .iter()
            .map(|(i, _, _)| i.to_string())
            .collect();
        format!("pure_{}", parts.join("_"))
    };
    let base = format!("{owner}{callee_name}${suffix}");
    if used_names.insert(base.clone()) {
        return base;
    }
    let mut n = 1usize;
    loop {
        let cand = format!("{base}_{n}");
        if used_names.insert(cand.clone()) {
            return cand;
        }
        n += 1;
    }
}

pub(super) fn bind_pat(pat: &Pat, shadowed: &mut HashSet<String>) -> Vec<String> {
    let mut names = Vec::new();
    pat.binders(&mut names);
    let mut added = Vec::new();
    for name in names {
        if shadowed.insert(name.to_owned()) {
            added.push(name.to_owned());
        }
    }
    added
}

pub(super) fn bind_pats<'a>(
    pats: impl IntoIterator<Item = &'a Pat>,
    shadowed: &mut HashSet<String>,
) -> Vec<String> {
    let mut added = Vec::new();
    for pat in pats {
        added.extend(bind_pat(pat, shadowed));
    }
    added
}

pub(super) fn unbind(added: Vec<String>, shadowed: &mut HashSet<String>) {
    for name in added {
        shadowed.remove(&name);
    }
}
