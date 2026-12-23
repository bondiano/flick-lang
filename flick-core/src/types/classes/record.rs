//! Checking declared instances against their superclasses and recording their
//! codegen metadata.

use std::collections::HashSet;

use super::declare::Declared;
use super::ownership::binder_implicit_constraints;
use super::{Dict, Outcome, split};
use crate::diagnostics::{Diagnostic, codes};
use crate::resolve;
use crate::types::Checker;
use crate::types::env::Form;
use crate::types::ty::Type;
use crate::types::typing::{Constructor, InstanceInfo, passes_dictionary, range};

impl Checker<'_> {
    fn with_excluding<R>(&mut self, module: &str, name: &str, f: impl FnOnce(&mut Self) -> R) -> R {
        let previous = self
            .classes
            .excluding
            .replace((module.to_owned(), name.to_owned()));
        let result = f(self);
        self.classes.excluding = previous;
        result
    }

    /// After every instance is known: superclasses hold, derived fields have
    /// instances, and methods match the class.
    pub fn check_instances(&mut self, declared: &[Declared]) {
        let mut via_checked = Vec::new();
        for d in declared {
            self.classes.steps = 0;
            let name = d.instance.name.clone();
            let mut supers = Vec::new();
            let declared_supers = self.supers_of(&d.instance.head);
            let outer_named: Vec<(Type, String)> = d
                .instance
                .context
                .iter()
                .map(|c| {
                    let canon = self.canon(c);
                    let shown = self.show_exact(&canon);
                    (canon, shown)
                })
                .collect();
            for (i, s) in declared_supers.iter().enumerate() {
                let slot = super::super_slot(&declared_supers, i);
                if let Some(dict) = self.check_instance_superclass(d, &name, s, &outer_named) {
                    supers.push((slot, dict));
                }
            }
            let (derived, defaults) = if let Some(via) = &d.via {
                if let Some(checked) = self.check_via_instance(d, via) {
                    via_checked.push((name, d.span, checked));
                }
                (None, Vec::new())
            } else if let Some(fields) = &d.fields {
                (Some(self.derived_fields(d, fields)), Vec::new())
            } else if d.generic.is_some() || d.enumerates.is_some() {
                (None, Vec::new())
            } else {
                (None, self.instance_methods(d.decl, &d.instance, d.span))
            };
            self.record_instance(d, supers, derived, defaults);
        }
        if !via_checked.is_empty() {
            self.finish_via_instances(via_checked);
        }
        self.check_instance_super_cycles(declared);
    }

    #[allow(clippy::too_many_lines)]
    fn check_instance_superclass(
        &mut self,
        d: &Declared,
        name: &str,
        s: &Type,
        outer_named: &[(Type, String)],
    ) -> Option<Dict> {
        let shown = self.show(s);
        let module = d.instance.module.clone();
        let inst_name = d.instance.name.clone();
        if let Type::Forall {
            vars,
            constraints,
            body,
        } = s
        {
            let rigid_mark = self.cx.regions.rigid_kinds.len();
            let subst: Vec<(String, Type)> = vars
                .iter()
                .map(|v| {
                    let skolem = self.store.skolem(&v.name);
                    if let Type::Skolem(id) = &skolem {
                        self.cx.regions.rigid_kinds.push((*id, v.kind.clone()));
                    }
                    (v.name.clone(), skolem)
                })
                .collect();
            let skolem_types: Vec<Type> = subst.iter().map(|(_, t)| t.clone()).collect();
            let mut named_givens = outer_named.to_vec();
            let mut used_names: HashSet<String> =
                outer_named.iter().map(|(_, n)| n.clone()).collect();
            let mut lambda_params = Vec::new();
            let mut next_q = 0usize;
            for premise in constraints {
                let p = self.canon(&premise.substitute(&subst));
                if passes_dictionary(&p) {
                    let param = loop {
                        let candidate = format!("$q{next_q}");
                        next_q += 1;
                        if used_names.insert(candidate.clone()) {
                            break candidate;
                        }
                    };
                    lambda_params.push(param.clone());
                    named_givens.push((p, param));
                } else {
                    let p_name = self.show_exact(&p);
                    named_givens.push((p, p_name));
                }
            }
            for implicit in binder_implicit_constraints(vars, &skolem_types) {
                let p = self.canon(&implicit);
                let p_name = self.show_exact(&p);
                named_givens.push((p, p_name));
            }
            let givens = self.closure_named(&named_givens);
            let goal = self.canon(&body.substitute(&subst));
            let outcome = self.with_excluding(&module, &inst_name, |this| {
                this.entail(&goal, &givens, &mut Vec::new())
            });
            let goal_shown = self.show(&goal);
            let outcome_result = match outcome {
                Outcome::Solved(dict) => Some(if lambda_params.is_empty() {
                    dict
                } else {
                    Dict::Lambda {
                        params: lambda_params,
                        body: Box::new(dict),
                    }
                }),
                Outcome::Conflict(part, paths, _) => {
                    let part_shown = self.show(&part);
                    self.error(
                        codes::C003,
                        d.span,
                        format!(
                            "conflicting evidence for `{part_shown}` while checking quantified superclass `{shown}` of `{name}`: matched by {}",
                            paths.join(" and ")
                        ),
                    );
                    None
                }
                Outcome::Budget(_) => {
                    self.error(
                        codes::C009,
                        d.span,
                        format!(
                            "resolving quantified superclass `{shown}` of `{name}` exceeds the budget"
                        ),
                    );
                    None
                }
                Outcome::Missing(part, reason) => {
                    let missing = self.show(&part);
                    let mut message = format!(
                        "`{name}` needs quantified superclass `{shown}`, but cannot deduce `{missing}`"
                    );
                    if let Some(reason) = reason {
                        message = format!("{message}: {reason}");
                    }
                    self.diagnostics.push(
                        Diagnostic::error(codes::C001, message, d.span)
                            .with_fix(|| (format!("declare `instance {missing}`"), Vec::new())),
                    );
                    None
                }
                Outcome::Stuck => {
                    self.diagnostics.push(
                        Diagnostic::error(
                            codes::C001,
                            format!(
                                "`{name}` needs quantified superclass `{shown}`, but cannot deduce `{goal_shown}`"
                            ),
                            d.span,
                        )
                        .with_fix(|| (format!("declare `instance {goal_shown}`"), Vec::new())),
                    );
                    None
                }
            };
            self.cx.regions.rigid_kinds.truncate(rigid_mark);
            return outcome_result;
        }
        let givens = self.closure_named(outer_named);
        let goal = self.canon(s);
        let outcome = self.with_excluding(&module, &inst_name, |this| {
            this.entail(&goal, &givens, &mut Vec::new())
        });
        match outcome {
            Outcome::Solved(dict) => Some(dict),
            Outcome::Conflict(part, paths, _) => {
                let part_shown = self.show(&part);
                self.error(
                    codes::C003,
                    d.span,
                    format!(
                        "conflicting evidence for `{part_shown}` while checking superclass `{shown}` of `{name}`: matched by {}",
                        paths.join(" and ")
                    ),
                );
                None
            }
            Outcome::Budget(_) => {
                self.error(
                    codes::C009,
                    d.span,
                    format!("resolving superclass `{shown}` of `{name}` exceeds the budget"),
                );
                None
            }
            _ => {
                self.diagnostics.push(
                    Diagnostic::error(
                        codes::C001,
                        format!("`{name}` needs an instance `{shown}` of its superclass"),
                        d.span,
                    )
                    .with_fix(|| (format!("declare `instance {shown}`"), Vec::new())),
                );
                None
            }
        }
    }

    /// Rejects mutual superclass dictionary cycles across instances declared
    /// in this module (`I -> J` when `I`'s superclass dictionary references
    /// `Dict::Instance` `J`, `FLICK-C008`).
    fn check_instance_super_cycles(&mut self, declared: &[Declared]) {
        fn collect_instances(dict: &Dict, module: &str, out: &mut Vec<String>) {
            match dict {
                Dict::Instance {
                    module: m,
                    name,
                    args,
                } => {
                    if m == module {
                        out.push(name.clone());
                    }
                    for a in args {
                        collect_instances(a, module, out);
                    }
                }
                Dict::Lambda { body, .. } | Dict::Super { dict: body, .. } => {
                    collect_instances(body, module, out);
                }
                Dict::Apply { func, args } => {
                    collect_instances(func, module, out);
                    for a in args {
                        collect_instances(a, module, out);
                    }
                }
                Dict::Structural { fields, .. } => {
                    for f in fields {
                        collect_instances(f, module, out);
                    }
                }
                Dict::Given(_)
                | Dict::Value { .. }
                | Dict::Opened { .. }
                | Dict::Field(_)
                | Dict::Primitive { .. }
                | Dict::Site { .. }
                | Dict::Error => {}
            }
        }

        let module = self.env.module.clone();
        let edges: Vec<Vec<usize>> = declared
            .iter()
            .map(|d| {
                let Some(info) = self
                    .typing
                    .instances
                    .iter()
                    .find(|i| i.module == d.instance.module && i.name == d.instance.name)
                else {
                    return Vec::new();
                };
                let mut refs = Vec::new();
                for (_, dict) in &info.supers {
                    collect_instances(dict, &module, &mut refs);
                }
                let mut targets = Vec::new();
                for target in refs {
                    if let Some(pos) = declared
                        .iter()
                        .position(|other| other.instance.name == target)
                        && !targets.contains(&pos)
                    {
                        targets.push(pos);
                    }
                }
                targets
            })
            .collect();
        let mut reported = vec![false; declared.len()];
        for start in 0..declared.len() {
            if reported[start] {
                continue;
            }
            let Some(cycle) = resolve::shortest_cycle(start, &edges) else {
                continue;
            };
            let names: Vec<&str> = cycle
                .iter()
                .chain([&start])
                .map(|&i| declared[i].instance.name.as_str())
                .collect();
            for &i in &cycle {
                reported[i] = true;
            }
            self.error(
                codes::C008,
                declared[start].span,
                format!(
                    "the superclass dictionaries of `{}` form a cycle: {}",
                    declared[start].instance.name,
                    names.join(" -> ")
                ),
            );
        }
    }

    /// What code generation needs to build the dictionary of an instance.
    fn record_instance(
        &mut self,
        d: &Declared,
        supers: Vec<(String, Dict)>,
        fields: Option<Vec<Dict>>,
        defaults: Vec<(String, usize, Vec<Dict>)>,
    ) {
        let Some(((cm, cn), _)) = split(&d.instance.head) else {
            return;
        };
        let class = (cm.to_owned(), cn.to_owned());
        let context = d
            .instance
            .context
            .iter()
            .filter(|c| passes_dictionary(c))
            .map(|c| self.show_exact(&self.canon(c)))
            .collect();
        let derived = fields.map(|fields| {
            let target = d.instance.head.spine().1.first().map(|t| (*t).clone());
            let constructors = target.and_then(|t| self.derived_constructors(&t));
            (fields, constructors)
        });
        let info = InstanceInfo {
            module: d.instance.module.clone(),
            name: d.instance.name.clone(),
            class,
            span: range(d.span),
            context,
            supers,
            derived,
            defaults,
            generic: d.generic.clone(),
            enumerates: d.enumerates.clone(),
        };
        self.typing.instances.push(info);
    }

    /// The constructors of the type a derived instance is for; `None` when
    /// it has no variants.
    fn derived_constructors(&self, target: &Type) -> Option<Vec<Constructor>> {
        let Type::Con { module, name } = target.spine().0 else {
            return None;
        };
        let names = match self.env.type_def(module, name)?.typing() {
            Form::Adt { constructors, .. } => constructors.clone(),
            Form::Error => vec![name.to_string()],
            _ => return None,
        };
        Some(
            names
                .into_iter()
                .map(|c| Constructor {
                    module: module.to_string(),
                    ty: name.to_string(),
                    arity: self.constructor_fields(&c).len(),
                    rep: self.env.constructor_rep(module, name, &c),
                    name: c,
                    dicts: 0,
                    fields: Vec::new(),
                    type_args: Vec::new(),
                })
                .collect(),
        )
    }
}
