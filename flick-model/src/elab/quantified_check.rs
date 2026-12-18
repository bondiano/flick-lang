//! Structural coherence checks for quantified superclass declarations,
//! mirroring `QCoherent`'s acyclicity (`cls_plainSuper`, `cls_quantSuper`),
//! Paterson termination (`k5qprem`), and plain-body (`QDict.Plain`) hypotheses,
//! and for the quantified constraints constructors hold and the rank-2
//! premises of every position.

use std::collections::HashMap;

use super::Constraint;
use super::quantified::split_quant_body;
use crate::decls::Decls;
use crate::syntax::{Name, Path};
use crate::types::{Stage, Type, Var};

/// Structural coherence violations on quantified superclass declarations,
/// mirroring `QCoherent`'s acyclicity (`cls_plainSuper`, `cls_quantSuper`),
/// Paterson termination (`k5qprem`), and plain-body (`QDict.Plain`) hypotheses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuantCoherenceError {
    /// Cyclic class superclass hierarchy (across plain and/or quantified superclass heads).
    SuperclassCycle(Vec<Path>),
    /// Nested `forall` inside a quantified superclass body (forbidden by `QDict.Plain` / `FLICK-T002`).
    NestedQuantifiedSuperclass { class: Path, slot: usize },
    /// Quantified superclass premise fails Paterson termination (`k5qprem` / `FLICK-C007`):
    /// either mentions a type variable absent from the head, repeats a variable more often than
    /// the head, or is not strictly smaller than the head.
    PatersonViolation {
        class: Path,
        slot: usize,
        premise: Constraint,
        head: Constraint,
    },
    /// Nested `forall` as the head of a quantified constraint a constructor
    /// holds (`FLICK-T002`); `slot` counts the constructor's parameters.
    NestedQuantifiedHeld { constructor: Path, slot: usize },
    /// A held quantified constraint whose premise fails Paterson termination
    /// (`FLICK-C007`), as for a superclass.
    HeldPatersonViolation {
        constructor: Path,
        slot: usize,
        premise: Constraint,
        head: Constraint,
    },
    /// A premise quantified beyond rank 2 (`FLICK-T116`): its own premises or
    /// its head are quantified. `owner` is the class, constructor, instance
    /// or value whose scheme writes it; `slot` counts its parameters.
    PremiseBeyondRankTwo { owner: Path, slot: usize },
}

/// What one quantified rule `∀ᾱ. premises ⇒ head` breaks.
#[derive(Default)]
struct RuleCheck {
    nested_head: bool,
    beyond_rank_two: bool,
    paterson: Vec<(Constraint, Constraint)>,
}

/// The parameters and result of a pure dictionary function type.
fn params_of(mut cur: &Type) -> (Vec<&Type>, &Type) {
    let mut params = Vec::new();
    while let Type::Fun(p, Stage::Pure, rest) = cur {
        params.push(&**p);
        cur = rest;
    }
    (params, cur)
}

/// Whether `t` is the dictionary type of a quantified constraint.
fn quantified_dict(t: &Type) -> bool {
    let Type::Forall(scheme) = t else {
        return false;
    };
    let (_, head) = params_of(&scheme.body);
    matches!(head, Type::Dict(..)) || quantified_dict(head)
}

/// Checks one quantified rule: its head is not quantified, each premise is
/// plain or of rank 2, and each premise is smaller than the head (a rank-2
/// premise by its head and its free variables).
fn check_rule(body: &Type) -> RuleCheck {
    let (params, head) = params_of(body);
    let mut out = RuleCheck {
        nested_head: matches!(head, Type::Forall(_)),
        ..RuleCheck::default()
    };
    for p in &params {
        if let Type::Forall(inner) = p {
            let (inner_params, inner_head) = params_of(&inner.body);
            out.beyond_rank_two |= matches!(inner_head, Type::Forall(_))
                || inner_params.iter().any(|q| matches!(q, Type::Forall(_)));
        }
    }
    if out.nested_head || out.beyond_rank_two {
        return out;
    }
    let Some((premises, head)) = split_quant_body(body) else {
        return out;
    };
    let head_size = constraint_size(&head);
    let head_vars = constraint_var_bag(&head);
    for premise in premises {
        // A rank-2 premise's own premises are assumed, not solved: they
        // must be covered by the head, but only its head counts repeats.
        let (size, p_vars, p_head_vars) = if let Some(q) = premise.as_quantified_premise() {
            let free = |bag: Vec<Name>| -> Vec<Name> {
                bag.into_iter()
                    .filter(|v| !q.vars.iter().any(|(b, _)| b == v))
                    .collect()
            };
            let head_bag = free(constraint_var_bag(&q.head));
            let mut bag = head_bag.clone();
            bag.extend(free(
                q.premises.iter().flat_map(constraint_var_bag).collect(),
            ));
            (constraint_size(&q.head), bag, head_bag)
        } else {
            let bag = constraint_var_bag(&premise);
            (constraint_size(&premise), bag.clone(), bag)
        };
        let unbound = p_vars.iter().any(|v| !head_vars.contains(v));
        let repeated_more = p_head_vars.iter().any(|v| {
            let pc = p_head_vars.iter().filter(|x| *x == v).count();
            let hc = head_vars.iter().filter(|x| *x == v).count();
            pc > hc
        });
        if unbound || repeated_more || size >= head_size {
            out.paterson.push((premise, head.clone()));
        }
    }
    out
}

/// The rank of the quantified constraints a scheme takes as parameters, by
/// slot: the constraints of a signature or an instance context.
fn check_context_ranks(owner: &Path, body: &Type, errors: &mut Vec<QuantCoherenceError>) {
    let (params, _) = params_of(body);
    for (slot, p) in params.iter().enumerate() {
        if let Type::Forall(scheme) = p
            && quantified_dict(p)
            && check_rule(&scheme.body).beyond_rank_two
        {
            errors.push(QuantCoherenceError::PremiseBeyondRankTwo {
                owner: owner.clone(),
                slot,
            });
        }
    }
}

/// Checks the quantified constraints each constructor holds as it checks a
/// quantified superclass, and the rank of the premises of every quantified
/// constraint of an instance context or a signature.
fn check_held_and_ranks(decls: &Decls, errors: &mut Vec<QuantCoherenceError>) {
    let mut constructors: Vec<(&Path, _)> = decls.constructors.iter().collect();
    constructors.sort_by_key(|(p, _)| *p);
    for (path, scheme) in constructors {
        let (params, _) = params_of(&scheme.body);
        for (slot, p) in params.iter().enumerate() {
            let Type::Forall(held) = p else { continue };
            if !quantified_dict(p) {
                continue;
            }
            let rule = check_rule(&held.body);
            if rule.nested_head {
                errors.push(QuantCoherenceError::NestedQuantifiedHeld {
                    constructor: path.clone(),
                    slot,
                });
            }
            if rule.beyond_rank_two {
                errors.push(QuantCoherenceError::PremiseBeyondRankTwo {
                    owner: path.clone(),
                    slot,
                });
            }
            for (premise, head) in rule.paterson {
                errors.push(QuantCoherenceError::HeldPatersonViolation {
                    constructor: path.clone(),
                    slot,
                    premise,
                    head,
                });
            }
        }
    }
    let mut schemes: Vec<(&Path, _)> = decls.instances.iter().chain(&decls.values).collect();
    schemes.sort_by_key(|(p, _)| *p);
    for (path, scheme) in schemes {
        check_context_ranks(path, &scheme.body, errors);
    }
}

fn type_size(t: &Type) -> usize {
    match t {
        Type::App(a, b) | Type::Fun(a, _, b) => 1 + type_size(a) + type_size(b),
        Type::Eff(_, _, x)
        | Type::Ref(x)
        | Type::Captured(x, _)
        | Type::Bounded(x, _)
        | Type::Exists(_, _, x)
        | Type::OpenedExists(_, _, x) => 1 + type_size(x),
        Type::Record(f) => 1 + f.fields.values().map(type_size).sum::<usize>(),
        Type::Tuple(ts) | Type::Dict(_, ts) => 1 + ts.iter().map(type_size).sum::<usize>(),
        Type::Stuck(f, ts) => {
            1 + f
                .env()
                .iter()
                .chain(ts.iter())
                .map(type_size)
                .sum::<usize>()
        }
        Type::Forall(s) => 1 + type_size(&s.body),
        _ => 1,
    }
}

fn constraint_size(c: &Constraint) -> usize {
    c.args.iter().map(type_size).sum()
}

fn collect_var_bag(t: &Type, out: &mut Vec<Name>) {
    match t {
        Type::Var(Var::Named(n)) => out.push(n.clone()),
        Type::App(a, b) | Type::Fun(a, _, b) => {
            collect_var_bag(a, out);
            collect_var_bag(b, out);
        }
        Type::Eff(_, _, x)
        | Type::Ref(x)
        | Type::Captured(x, _)
        | Type::Bounded(x, _)
        | Type::Exists(_, _, x)
        | Type::OpenedExists(_, _, x) => collect_var_bag(x, out),
        Type::Record(f) => {
            for ty in f.fields.values() {
                collect_var_bag(ty, out);
            }
        }
        Type::Tuple(ts) | Type::Dict(_, ts) => {
            for ty in ts.iter() {
                collect_var_bag(ty, out);
            }
        }
        Type::Stuck(f, ts) => {
            for ty in f.env().iter().chain(ts.iter()) {
                collect_var_bag(ty, out);
            }
        }
        Type::Forall(s) => collect_var_bag(&s.body, out),
        _ => {}
    }
}

fn constraint_var_bag(c: &Constraint) -> Vec<Name> {
    let mut out = Vec::new();
    for a in &c.args {
        collect_var_bag(a, &mut out);
    }
    out
}

fn super_head_class(sup_ty: &Type) -> Option<Path> {
    match sup_ty {
        Type::Forall(scheme) => split_quant_body(&scheme.body).map(|(_, h)| h.class),
        other => Constraint::from_dict_type(other).map(|c| c.class),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum VisitColor {
    Visiting,
    Done,
}

fn dfs_super_cycles(
    decls: &Decls,
    node: &Path,
    stack: &mut Vec<Path>,
    colors: &mut HashMap<Path, VisitColor>,
    errors: &mut Vec<QuantCoherenceError>,
) {
    colors.insert(node.clone(), VisitColor::Visiting);
    stack.push(node.clone());
    if let Some(class) = decls.classes.get(node) {
        for sup_ty in &class.supers {
            let Some(target) = super_head_class(sup_ty) else {
                continue;
            };
            match colors.get(&target) {
                Some(VisitColor::Visiting) => {
                    if let Some(pos) = stack.iter().position(|p| p == &target) {
                        let mut cycle = stack[pos..].to_vec();
                        cycle.push(target);
                        errors.push(QuantCoherenceError::SuperclassCycle(cycle));
                    }
                }
                Some(VisitColor::Done) => {}
                None => dfs_super_cycles(decls, &target, stack, colors, errors),
            }
        }
    }
    stack.pop();
    colors.insert(node.clone(), VisitColor::Done);
}

/// Checks the structural quantified-superclass coherence obligations of `QCoherent`:
/// - superclass acyclicity across plain and quantified heads (`no_cyclic_superclass` / `FLICK-C008`),
/// - no nested `forall` as the head of a quantified superclass (`QDict.Plain` / `FLICK-T002`),
/// - Paterson-style termination on quantified superclass premises (`k5qprem` / `FLICK-C007`),
/// - the same two for the quantified constraints constructors hold,
/// - premises of rank 2 at most in every position (`FLICK-T116`).
pub fn check_quant_coherence(decls: &Decls) -> Result<(), Vec<QuantCoherenceError>> {
    let mut errors = Vec::new();
    let mut class_paths: Vec<&Path> = decls.classes.keys().collect();
    class_paths.sort();

    for &class_path in &class_paths {
        let class = &decls.classes[class_path];
        for (slot, sup_ty) in class.supers.iter().enumerate() {
            let Type::Forall(scheme) = sup_ty else {
                continue;
            };
            let rule = check_rule(&scheme.body);
            if rule.nested_head {
                errors.push(QuantCoherenceError::NestedQuantifiedSuperclass {
                    class: class_path.clone(),
                    slot,
                });
                continue;
            }
            if rule.beyond_rank_two {
                errors.push(QuantCoherenceError::PremiseBeyondRankTwo {
                    owner: class_path.clone(),
                    slot,
                });
            }
            for (premise, head) in rule.paterson {
                errors.push(QuantCoherenceError::PatersonViolation {
                    class: class_path.clone(),
                    slot,
                    premise,
                    head,
                });
            }
        }
    }

    check_held_and_ranks(decls, &mut errors);

    let mut colors = HashMap::new();
    let mut stack = Vec::new();
    for &class_path in &class_paths {
        if !colors.contains_key(class_path) {
            dfs_super_cycles(decls, class_path, &mut stack, &mut colors, &mut errors);
        }
    }

    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}
