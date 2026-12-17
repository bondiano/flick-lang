//! Bounded bottom-up beta reduction and construction-pure superclass
//! projection for [`flick_ir::Dict`] evidence trees.

use std::collections::BTreeMap;

use flick_ir::Dict;

use super::subst::can_substitute_preserving_effects;
use super::{
    InstanceLookup, NormLimits, NormResult, all_values_reachable, contains_error, dict_node_count,
    subst_dict_hygienic,
};

/// Normalizes `dict` bottom-up using bounded, capture-avoiding beta reduction
/// and construction-pure superclass projection.
///
/// Always terminates within `limits` and falls back to the unreduced subterm
/// whenever a precondition is unsatisfied or a limit is reached.
pub fn normalize_dict(dict: &Dict, lookup: &dyn InstanceLookup, limits: NormLimits) -> NormResult {
    let mut state = NormState {
        lookup,
        limits,
        steps: 0,
        changed: false,
        exhausted: false,
    };
    let out = state.norm(dict, 0);
    NormResult {
        dict: out,
        steps: state.steps,
        changed: state.changed,
        exhausted: state.exhausted,
    }
}

struct NormState<'a> {
    lookup: &'a dyn InstanceLookup,
    limits: NormLimits,
    steps: usize,
    changed: bool,
    exhausted: bool,
}

impl NormState<'_> {
    fn norm(&mut self, dict: &Dict, depth: usize) -> Dict {
        if depth >= self.limits.max_depth || self.steps >= self.limits.max_steps {
            self.exhausted = true;
            return dict.clone();
        }
        match dict {
            Dict::Instance { module, name, args } => Dict::Instance {
                module: module.clone(),
                name: name.clone(),
                args: args.iter().map(|a| self.norm(a, depth + 1)).collect(),
            },
            Dict::Structural { class, fields } => Dict::Structural {
                class: class.clone(),
                fields: fields.iter().map(|f| self.norm(f, depth + 1)).collect(),
            },
            Dict::Lambda { params, body } => Dict::Lambda {
                params: params.clone(),
                body: Box::new(self.norm(body, depth + 1)),
            },
            Dict::Super { dict: inner, class } => {
                let norm_inner = self.norm(inner, depth + 1);
                let rebuilt = Dict::Super {
                    dict: Box::new(norm_inner),
                    class: class.clone(),
                };
                self.try_project_super(rebuilt, depth)
            }
            Dict::Apply { func, args } => {
                let norm_func = self.norm(func, depth + 1);
                let norm_args: Vec<Dict> = args.iter().map(|a| self.norm(a, depth + 1)).collect();
                let rebuilt = Dict::Apply {
                    func: Box::new(norm_func),
                    args: norm_args,
                };
                self.try_beta_reduce(rebuilt, depth)
            }
            Dict::Given(_)
            | Dict::Value { .. }
            | Dict::Opened { .. }
            | Dict::Field(_)
            | Dict::Primitive { .. }
            | Dict::Site { .. }
            | Dict::Error => dict.clone(),
        }
    }

    fn try_project_super(&mut self, dict: Dict, depth: usize) -> Dict {
        if self.steps >= self.limits.max_steps || depth >= self.limits.max_depth {
            self.exhausted = true;
            return dict;
        }
        let Dict::Super {
            dict: ref inner,
            ref class,
        } = dict
        else {
            return dict;
        };
        let Dict::Instance {
            ref module,
            ref name,
            ref args,
        } = **inner
        else {
            return dict;
        };
        let Some(summary) = self.lookup.lookup_instance(module, name) else {
            return dict;
        };
        if !summary.construction_pure || summary.context.len() != args.len() {
            return dict;
        }
        let Some((_, super_body)) = summary.supers.iter().find(|(c, _)| c == class) else {
            return dict;
        };
        if contains_error(super_body) || !all_values_reachable(super_body, self.lookup) {
            return dict;
        }
        let purity_depth = self.limits.max_depth.saturating_sub(depth).max(1);
        if !can_substitute_preserving_effects(
            &summary.context,
            super_body,
            args,
            self.lookup,
            purity_depth,
        ) {
            return dict;
        }
        let env: BTreeMap<String, Dict> = summary
            .context
            .iter()
            .cloned()
            .zip(args.iter().cloned())
            .collect();
        let candidate = subst_dict_hygienic(super_body, &env);
        let before_nodes = dict_node_count(&dict);
        let after_nodes = dict_node_count(&candidate);
        if after_nodes > self.limits.max_nodes && after_nodes > before_nodes {
            self.exhausted = true;
            return dict;
        }
        self.steps += 1;
        self.changed = true;
        self.norm(&candidate, depth + 1)
    }

    fn try_beta_reduce(&mut self, dict: Dict, depth: usize) -> Dict {
        if self.steps >= self.limits.max_steps || depth >= self.limits.max_depth {
            self.exhausted = true;
            return dict;
        }
        let Dict::Apply { ref func, ref args } = dict else {
            return dict;
        };
        let Dict::Lambda {
            ref params,
            ref body,
        } = **func
        else {
            return dict;
        };
        if params.len() != args.len() {
            return dict;
        }
        if contains_error(body) || args.iter().any(contains_error) {
            return dict;
        }
        let purity_depth = self.limits.max_depth.saturating_sub(depth).max(1);
        if !can_substitute_preserving_effects(params, body, args, self.lookup, purity_depth) {
            return dict;
        }
        let env: BTreeMap<String, Dict> =
            params.iter().cloned().zip(args.iter().cloned()).collect();
        let candidate = subst_dict_hygienic(body, &env);
        let before_nodes = dict_node_count(&dict);
        let after_nodes = dict_node_count(&candidate);
        if after_nodes > self.limits.max_nodes && after_nodes > before_nodes {
            self.exhausted = true;
            return dict;
        }
        self.steps += 1;
        self.changed = true;
        self.norm(&candidate, depth + 1)
    }
}
