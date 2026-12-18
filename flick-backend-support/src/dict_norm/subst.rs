//! Capture-avoiding substitution and strict evaluation-order preservation
//! checks for [`flick_ir::Dict`] reductions.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::Dict;

use super::{InstanceLookup, collect_free_givens, is_total_pure_dict};

/// Capture-avoiding substitution of [`Dict::Given`] bindings in `dict`.
///
/// Respects lexical shadowing by [`Dict::Lambda`] parameters (including
/// duplicate parameter names, where the rightmost occurrence shadows earlier
/// ones) and deterministically alpha-renames colliding binders when substituted
/// replacements contain free givens matching a binder name.
pub fn subst_dict_hygienic(dict: &Dict, env: &BTreeMap<String, Dict>) -> Dict {
    if env.is_empty() {
        return dict.clone();
    }
    match dict {
        Dict::Given(name) => env.get(name).cloned().unwrap_or_else(|| dict.clone()),
        Dict::Instance { module, name, args } => Dict::Instance {
            module: module.clone(),
            name: name.clone(),
            args: args.iter().map(|a| subst_dict_hygienic(a, env)).collect(),
        },
        Dict::Super { dict, class } => Dict::Super {
            dict: Box::new(subst_dict_hygienic(dict, env)),
            class: class.clone(),
        },
        Dict::Lambda { params, body } => subst_lambda(params, body, env),
        Dict::Apply { func, args } => Dict::Apply {
            func: Box::new(subst_dict_hygienic(func, env)),
            args: args.iter().map(|a| subst_dict_hygienic(a, env)).collect(),
        },
        Dict::Structural { class, fields } => Dict::Structural {
            class: class.clone(),
            fields: fields.iter().map(|f| subst_dict_hygienic(f, env)).collect(),
        },
        Dict::Value { .. }
        | Dict::Opened { .. }
        | Dict::Field(_)
        | Dict::Primitive { .. }
        | Dict::Site { .. }
        | Dict::Error => dict.clone(),
    }
}

fn subst_lambda(params: &[String], body: &Dict, env: &BTreeMap<String, Dict>) -> Dict {
    let mut body_free_set = BTreeSet::new();
    let mut bound: Vec<&str> = params.iter().map(String::as_str).collect();
    collect_free_givens(body, &mut bound, &mut body_free_set);

    let mut active_env = BTreeMap::new();
    for (k, v) in env {
        if body_free_set.contains(k.as_str()) {
            active_env.insert(k.clone(), v.clone());
        }
    }
    if active_env.is_empty() {
        return Dict::Lambda {
            params: params.to_vec(),
            body: Box::new(body.clone()),
        };
    }

    let mut captured: BTreeSet<String> = BTreeSet::new();
    for replacement in active_env.values() {
        let mut repl_bound = Vec::new();
        let mut repl_free = BTreeSet::new();
        collect_free_givens(replacement, &mut repl_bound, &mut repl_free);
        captured.extend(repl_free.into_iter().map(str::to_owned));
    }

    let needs_alpha = params.iter().any(|p| captured.contains(p.as_str()));
    if !needs_alpha {
        return Dict::Lambda {
            params: params.to_vec(),
            body: Box::new(subst_dict_hygienic(body, &active_env)),
        };
    }

    let mut avoid = BTreeSet::new();
    collect_all_given_names(body, &mut avoid);
    for p in params {
        avoid.insert(p.clone());
    }
    for name in &captured {
        avoid.insert(name.clone());
    }
    for k in active_env.keys() {
        avoid.insert(k.clone());
    }

    // Walk right-to-left so the rightmost occurrence of any duplicate parameter
    // name owns the binding inside `body`, matching De Bruijn / JS / Go scope.
    let mut new_params = params.to_vec();
    let mut seen_right = BTreeSet::new();
    let mut inner_env = active_env;
    for idx in (0..params.len()).rev() {
        let param = &params[idx];
        let is_rightmost = seen_right.insert(param.as_str());
        if captured.contains(param.as_str()) {
            let fresh = fresh_given_name(param, &mut avoid);
            new_params[idx].clone_from(&fresh);
            if is_rightmost {
                inner_env.insert(param.clone(), Dict::Given(fresh));
            }
        }
    }

    Dict::Lambda {
        params: new_params,
        body: Box::new(subst_dict_hygienic(body, &inner_env)),
    }
}

fn collect_all_given_names(dict: &Dict, out: &mut BTreeSet<String>) {
    match dict {
        Dict::Given(name) => {
            out.insert(name.clone());
        }
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            for arg in args {
                collect_all_given_names(arg, out);
            }
        }
        Dict::Super { dict, .. } => collect_all_given_names(dict, out),
        Dict::Lambda { params, body } => {
            for p in params {
                out.insert(p.clone());
            }
            collect_all_given_names(body, out);
        }
        Dict::Apply { func, args } => {
            collect_all_given_names(func, out);
            for arg in args {
                collect_all_given_names(arg, out);
            }
        }
        Dict::Value { .. }
        | Dict::Opened { .. }
        | Dict::Field(_)
        | Dict::Primitive { .. }
        | Dict::Site { .. }
        | Dict::Error => {}
    }
}

fn fresh_given_name(base: &str, avoid: &mut BTreeSet<String>) -> String {
    let mut n = 1usize;
    loop {
        let candidate = format!("{base}${n}");
        if !avoid.contains(&candidate) {
            avoid.insert(candidate.clone());
            return candidate;
        }
        n += 1;
    }
}

/// Checks whether substituting `params -> args` into `body` preserves exact
/// evaluation order, multiplicity, and failure/divergence for every argument
/// that is not provably [`is_total_pure_dict`].
pub(super) fn can_substitute_preserving_effects(
    params: &[String],
    body: &Dict,
    args: &[Dict],
    lookup: &dyn InstanceLookup,
    max_depth: usize,
) -> bool {
    if params.len() != args.len() {
        return false;
    }

    // Track which parameter indices are non-total-pure, and map each parameter
    // name to its rightmost index (which shadows earlier duplicate names).
    let mut rightmost_idx: BTreeMap<&str, usize> = BTreeMap::new();
    for (idx, param) in params.iter().enumerate() {
        rightmost_idx.insert(param.as_str(), idx);
    }

    let mut impure_indices: BTreeSet<usize> = BTreeSet::new();
    for (idx, arg) in args.iter().enumerate() {
        if !is_total_pure_dict(arg, lookup, max_depth) {
            // An impure arg bound to a shadowed (non-rightmost) param has 0
            // uses in `body`, so substituting would drop its side effects.
            if rightmost_idx.get(params[idx].as_str()) != Some(&idx) {
                return false;
            }
            impure_indices.insert(idx);
        }
    }

    if impure_indices.is_empty() {
        return true;
    }

    // Reject if any impure parameter is referenced free under a nested Lambda
    // (which would delay, skip, or duplicate its evaluation).
    let mut impure_names: BTreeMap<&str, usize> = BTreeMap::new();
    for &idx in &impure_indices {
        impure_names.insert(params[idx].as_str(), idx);
    }
    if any_name_used_under_lambda(body, &impure_names) {
        return false;
    }

    // Walk strict left-to-right evaluation order of `body`: every impure param
    // must be evaluated exactly once, in strictly increasing index order, and
    // before any other potentially effectful/divergent operation in `body`.
    let mut state = StrictOrderCheck {
        impure_names: &impure_names,
        lookup,
        max_depth,
        seen_impure_op: false,
        last_idx: None,
        seen_count: BTreeMap::new(),
        ok: true,
    };
    state.visit(body);
    if !state.ok {
        return false;
    }

    impure_indices
        .iter()
        .all(|idx| state.seen_count.get(idx).copied().unwrap_or(0) == 1)
}

fn any_name_used_under_lambda(dict: &Dict, names: &BTreeMap<&str, usize>) -> bool {
    fn walk<'a>(
        dict: &'a Dict,
        names: &BTreeMap<&str, usize>,
        bound: &mut Vec<&'a str>,
        in_lambda: bool,
    ) -> bool {
        match dict {
            Dict::Given(g) => {
                in_lambda && !bound.contains(&g.as_str()) && names.contains_key(g.as_str())
            }
            Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
                args.iter().any(|a| walk(a, names, bound, in_lambda))
            }
            Dict::Super { dict, .. } => walk(dict, names, bound, in_lambda),
            Dict::Lambda { params, body } => {
                let mark = bound.len();
                bound.extend(params.iter().map(String::as_str));
                let used = walk(body, names, bound, true);
                bound.truncate(mark);
                used
            }
            Dict::Apply { func, args } => {
                walk(func, names, bound, in_lambda)
                    || args.iter().any(|a| walk(a, names, bound, in_lambda))
            }
            Dict::Value { .. }
            | Dict::Opened { .. }
            | Dict::Field(_)
            | Dict::Primitive { .. }
            | Dict::Site { .. }
            | Dict::Error => false,
        }
    }
    let mut bound = Vec::new();
    walk(dict, names, &mut bound, false)
}

struct StrictOrderCheck<'a> {
    impure_names: &'a BTreeMap<&'a str, usize>,
    lookup: &'a dyn InstanceLookup,
    max_depth: usize,
    seen_impure_op: bool,
    last_idx: Option<usize>,
    seen_count: BTreeMap<usize, usize>,
    ok: bool,
}

impl StrictOrderCheck<'_> {
    fn visit(&mut self, dict: &Dict) {
        if !self.ok {
            return;
        }
        match dict {
            Dict::Given(name) => {
                if let Some(&idx) = self.impure_names.get(name.as_str()) {
                    if self.seen_impure_op {
                        self.ok = false;
                        return;
                    }
                    if self.last_idx.is_some_and(|prev| idx <= prev) {
                        self.ok = false;
                        return;
                    }
                    self.last_idx = Some(idx);
                    *self.seen_count.entry(idx).or_insert(0) += 1;
                }
            }
            Dict::Instance { module, name, args } => {
                for arg in args {
                    self.visit(arg);
                    if !self.ok {
                        return;
                    }
                }
                if !args.is_empty() {
                    let pure = self
                        .lookup
                        .lookup_instance(module, name)
                        .is_some_and(|s| s.construction_pure && s.context.len() == args.len());
                    if !pure {
                        self.seen_impure_op = true;
                    }
                }
            }
            Dict::Structural { fields, .. } => {
                for field in fields {
                    self.visit(field);
                    if !self.ok {
                        return;
                    }
                }
            }
            Dict::Super { dict, .. } => {
                self.visit(dict);
                self.seen_impure_op = true;
            }
            Dict::Apply { func, args } => {
                self.visit(func);
                for arg in args {
                    self.visit(arg);
                    if !self.ok {
                        return;
                    }
                }
                self.seen_impure_op = true;
            }
            Dict::Error => {
                self.seen_impure_op = true;
            }
            Dict::Lambda { .. }
            | Dict::Value { .. }
            | Dict::Opened { .. }
            | Dict::Field(_)
            | Dict::Primitive { .. }
            | Dict::Site { .. } => {
                let _ = self.max_depth;
            }
        }
    }
}
