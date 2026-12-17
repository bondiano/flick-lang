//! Checking pass and cycle detection for `deriving ... via ...` instances.

use std::collections::{HashMap, HashSet};

use super::{ViaInstance, ViaPending};
use crate::diagnostics::codes;
use crate::source::Span;
use crate::types::Checker;
use crate::types::classes::Dict;
use crate::types::classes::declare::Declared;
use crate::types::classes::ownership::ownership_label;
use crate::types::classes::solve::Outcome;
use crate::types::env::Form;
use crate::types::ty::{Ownership, Type};

impl Checker<'_> {
    /// Checks a `via`-derived instance after every instance in the module has
    /// been declared: representation compatibility, visibility, ownership,
    /// strategy resolution, and method-by-method role-safe transport.
    pub(in crate::types::classes) fn check_via_instance(
        &mut self,
        d: &Declared<'_>,
        via: &ViaPending,
    ) -> Option<ViaInstance> {
        let name = &d.instance.name;
        let shown_strategy = self.show(&via.strategy);
        if self.canon_via_ty(&via.target) == self.canon_via_ty(&via.strategy) {
            self.error(
                codes::C013,
                d.span,
                format!(
                    "cannot derive `{name}` via `{shown_strategy}`: a type cannot derive via itself"
                ),
            );
            return None;
        }
        if !self.check_via_ownership(d, via) {
            return None;
        }
        let (target_ctors, strategy_ctors) =
            match self.match_wrapper_representations(name, &via.target, &via.strategy) {
                Ok(pair) => pair,
                Err(message) => {
                    self.error(codes::C013, d.span, message);
                    return None;
                }
            };
        let strategy_dict = self.resolve_via_strategy(d, via)?;
        let methods = self.plan_via_methods(d, via)?;
        Some(ViaInstance {
            strategy_dict,
            target_ctors,
            strategy_ctors,
            methods,
        })
    }

    /// Rejects `via` cycles (direct or mutual) among `via`-derived instances of
    /// this module and commits all acyclic ones to `self.typing.via_instances`.
    pub(in crate::types::classes) fn finish_via_instances(
        &mut self,
        checked: Vec<(String, Span, ViaInstance)>,
    ) {
        let module = self.env.module.clone();
        let edges: HashMap<&str, Vec<String>> = checked
            .iter()
            .map(|(name, _, via)| {
                let mut deps = Vec::new();
                collect_local_dict_instances(&via.strategy_dict, &module, &mut deps);
                (name.as_str(), deps)
            })
            .collect();
        let mut cyclic = HashSet::new();
        for (name, span, _) in &checked {
            if reaches_self(name, &edges) {
                cyclic.insert(name.clone());
                self.error(
                    codes::C013,
                    *span,
                    format!("cyclic `deriving ... via` dependency for `{name}`"),
                );
            }
        }
        for (name, _, via) in checked {
            if !cyclic.contains(&name) {
                self.typing.via_instances.insert(name, via);
            }
        }
    }

    /// Ensures a `linear` or `affine` target does not derive a class whose
    /// parameter expects more permissive ownership (e.g. `Unrestricted`).
    fn check_via_ownership(&mut self, d: &Declared<'_>, via: &ViaPending) -> bool {
        let Type::Con { module, name } = via.target.spine().0 else {
            return true;
        };
        let Some(target_def) = self.env.type_def(module, name) else {
            return true;
        };
        if target_def.ownership.is_unrestricted() {
            return true;
        }
        let class_req = match self
            .env
            .type_def(&via.class_module, &via.class_name)
            .map(|d| &d.form)
        {
            Some(Form::Class {
                param_ownership, ..
            }) => param_ownership
                .first()
                .copied()
                .unwrap_or(Ownership::Unrestricted),
            _ => Ownership::Unrestricted,
        };
        if !target_def.ownership.satisfies_contract(class_req) {
            let shown_strategy = self.show(&via.strategy);
            let label = ownership_label(target_def.ownership);
            self.error(
                codes::C013,
                d.span,
                format!(
                    "cannot derive `{}` via `{shown_strategy}`: `{name}` is `{label}`, which is stricter than class `{}` requires",
                    d.instance.name, via.class_name
                ),
            );
            return false;
        }
        true
    }

    /// Resolves the unique in-scope strategy instance `C Strategy` under the
    /// derived instance's context.
    fn resolve_via_strategy(&mut self, d: &Declared<'_>, via: &ViaPending) -> Option<Dict> {
        let wanted = Type::app(
            Type::con(&via.class_module, &via.class_name),
            via.strategy.clone(),
        );
        let named_givens: Vec<(Type, String)> = d
            .instance
            .context
            .iter()
            .map(|c| {
                let canon = self.canon(c);
                let label = self.show_exact(&canon);
                (canon, label)
            })
            .collect();
        let givens = self.closure_named(&named_givens);
        let wanted_canon = self.canon(&wanted);
        let outcome = self.entail(&wanted_canon, &givens, &mut Vec::new());
        let shown_strategy = self.show(&via.strategy);
        match outcome {
            Outcome::Solved(dict) => Some(dict),
            Outcome::Missing(missing, reason) => {
                let shown_missing = self.show(&missing);
                let suffix = reason.map_or_else(String::new, |r| format!(": {r}"));
                self.error(
                    codes::C013,
                    d.span,
                    format!(
                        "cannot derive `{}` via `{shown_strategy}`: no in-scope instance `{shown_missing}`{suffix}",
                        d.instance.name
                    ),
                );
                None
            }
            Outcome::Stuck => {
                self.error(
                    codes::C013,
                    d.span,
                    format!(
                        "cannot derive `{}` via `{shown_strategy}`: strategy instance `{}` is ambiguous or underspecified",
                        d.instance.name,
                        self.show(&wanted_canon)
                    ),
                );
                None
            }
            Outcome::Conflict(part, paths, _) => {
                let shown = self.show(&part);
                self.error(
                    codes::C003,
                    d.span,
                    format!(
                        "conflicting evidence for `{shown}` while deriving `{}` via `{shown_strategy}`: matched by {}",
                        d.instance.name,
                        paths.join(" and ")
                    ),
                );
                None
            }
            Outcome::Budget(_) => {
                self.error(
                    codes::C013,
                    d.span,
                    format!(
                        "cannot derive `{}` via `{shown_strategy}`: resolving strategy instance `{}` exceeds the solver budget",
                        d.instance.name,
                        self.show(&wanted_canon)
                    ),
                );
                None
            }
        }
    }
}

/// Collects every local-module `Dict::Instance` name referenced inside `dict`.
fn collect_local_dict_instances(dict: &Dict, module: &str, out: &mut Vec<String>) {
    match dict {
        Dict::Instance {
            module: m,
            name,
            args,
        } => {
            if m == module {
                out.push(name.clone());
            }
            for arg in args {
                collect_local_dict_instances(arg, module, out);
            }
        }
        Dict::Super { dict, .. } => collect_local_dict_instances(dict, module, out),
        Dict::Structural { fields, .. } => {
            for field in fields {
                collect_local_dict_instances(field, module, out);
            }
        }
        _ => {}
    }
}

/// Whether `start` can reach itself along `edges` in one or more steps.
fn reaches_self(start: &str, edges: &HashMap<&str, Vec<String>>) -> bool {
    let mut visited = HashSet::new();
    let mut stack: Vec<&str> = edges
        .get(start)
        .into_iter()
        .flatten()
        .map(String::as_str)
        .collect();
    while let Some(node) = stack.pop() {
        if node == start {
            return true;
        }
        if visited.insert(node)
            && let Some(next) = edges.get(node)
        {
            stack.extend(next.iter().map(String::as_str));
        }
    }
    false
}
