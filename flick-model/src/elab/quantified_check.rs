//! Structural coherence checks for quantified superclass declarations,
//! mirroring `QCoherent`'s acyclicity (`cls_plainSuper`, `cls_quantSuper`),
//! Paterson termination (`k5qprem`), and plain-body (`QDict.Plain`) hypotheses.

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

fn contains_nested_forall(mut cur: &Type) -> bool {
    while let Type::Fun(_, Stage::Pure, rest) = cur {
        cur = rest;
    }
    matches!(cur, Type::Forall(_))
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
/// - no nested `forall` inside a quantified superclass body (`QDict.Plain` / `FLICK-T002`),
/// - Paterson-style termination on quantified superclass premises (`k5qprem` / `FLICK-C007`).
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
            if contains_nested_forall(&scheme.body) {
                errors.push(QuantCoherenceError::NestedQuantifiedSuperclass {
                    class: class_path.clone(),
                    slot,
                });
                continue;
            }
            let Some((premises, head)) = split_quant_body(&scheme.body) else {
                continue;
            };
            let head_size = constraint_size(&head);
            let head_vars = constraint_var_bag(&head);
            for premise in premises {
                let p_vars = constraint_var_bag(&premise);
                let unbound = p_vars.iter().any(|v| !head_vars.contains(v));
                let repeated_more = p_vars.iter().any(|v| {
                    let pc = p_vars.iter().filter(|x| *x == v).count();
                    let hc = head_vars.iter().filter(|x| *x == v).count();
                    pc > hc
                });
                if unbound || repeated_more || constraint_size(&premise) >= head_size {
                    errors.push(QuantCoherenceError::PatersonViolation {
                        class: class_path.clone(),
                        slot,
                        premise,
                        head: head.clone(),
                    });
                }
            }
        }
    }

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
