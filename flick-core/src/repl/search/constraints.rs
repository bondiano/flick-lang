//! Class-constraint subsumption and instance satisfaction checking for `:search`.

use std::collections::HashMap;

use crate::types::{Instance, Type};

use super::unify::{MType, Matcher};

/// `(class_params, superclass_constraints)` for one class declaration.
pub(super) type SuperEntry = (Vec<String>, Vec<Type>);

/// Class metadata collected from visible interfaces for constraint subsumption.
#[derive(Debug, Clone, Default)]
pub(super) struct ClassEnv {
    /// Known class instances (`Show Int`, `Functor List`, ...).
    pub instances: Vec<Instance>,
    /// Superclass relations: class short name -> `(params, supers)`.
    pub supers: HashMap<String, Vec<SuperEntry>>,
}

/// Checks candidate constraints against query constraints and known instances.
///
/// Returns `None` if a ground constraint is provably unsatisfiable (e.g. `Numeric String`),
/// or `Some(extra_count)` for the number of unsatisfied polymorphic constraints.
pub(super) fn check_constraints(
    m: &Matcher,
    cand_constraints: &[Type],
    query_constraints: &[Type],
    class_env: &ClassEnv,
) -> Option<u16> {
    if cand_constraints.is_empty() {
        return Some(0);
    }
    let query_entailed = expand_query_constraints(m, query_constraints, class_env);
    let mut extra = 0u16;
    for c in cand_constraints {
        let mut dummy = m.clone();
        let lowered = dummy.lower_cand(c, false);
        let resolved = m.resolve_deep(&lowered);
        if query_entailed.iter().any(|qc| mtype_eq(qc, &resolved)) {
            continue;
        }
        if is_satisfied_by_instance(&resolved, &query_entailed, class_env, 0) {
            continue;
        }
        if is_ground(&resolved) {
            return None;
        }
        extra = extra.saturating_add(1);
    }
    Some(extra)
}

fn expand_query_constraints(
    m: &Matcher,
    query_constraints: &[Type],
    class_env: &ClassEnv,
) -> Vec<MType> {
    let mut out: Vec<MType> = query_constraints.iter().map(|c| m.lower_query(c)).collect();
    let mut i = 0;
    while i < out.len() && out.len() < 32 {
        let current = out[i].clone();
        i += 1;
        let Some((class_name, args)) = mtype_spine_con(&current) else {
            continue;
        };
        if let Some(defs) = class_env.supers.get(class_name) {
            for (params, supers) in defs {
                if params.len() != args.len() {
                    continue;
                }
                let env: HashMap<&str, &MType> = params
                    .iter()
                    .zip(args.iter())
                    .map(|(p, a)| (p.as_str(), *a))
                    .collect();
                for sup in supers {
                    let inst = subst_type_to_mtype(sup, &env);
                    if !out.iter().any(|existing| mtype_eq(existing, &inst)) {
                        out.push(inst);
                    }
                }
            }
        }
    }
    out
}

fn is_satisfied_by_instance(
    goal: &MType,
    assumed: &[MType],
    class_env: &ClassEnv,
    depth: usize,
) -> bool {
    if depth > 4 {
        return false;
    }
    if assumed.iter().any(|a| mtype_eq(a, goal)) {
        return true;
    }
    let Some((goal_class, _)) = mtype_spine_con(goal) else {
        return false;
    };
    for inst in &class_env.instances {
        let (head_con, _) = inst.head.spine();
        let Type::Con { name, .. } = head_con else {
            continue;
        };
        if name != goal_class {
            continue;
        }
        let mut sub = HashMap::new();
        if match_instance_head(&inst.head, goal, &mut sub) {
            let all_ctx_ok = inst.context.iter().all(|ctx| {
                let ctx_env: HashMap<&str, &MType> =
                    sub.iter().map(|(k, v)| (k.as_str(), v)).collect();
                let sub_goal = subst_type_to_mtype(ctx, &ctx_env);
                is_satisfied_by_instance(&sub_goal, assumed, class_env, depth + 1)
            });
            if all_ctx_ok {
                return true;
            }
        }
    }
    false
}

fn match_instance_head(pattern: &Type, target: &MType, env: &mut HashMap<String, MType>) -> bool {
    match (pattern, target) {
        (Type::Var(v), t) => {
            if let Some(existing) = env.get(v) {
                mtype_eq(existing, t)
            } else {
                env.insert(v.clone(), t.clone());
                true
            }
        }
        (
            Type::Con {
                module: m1,
                name: n1,
            },
            MType::Con {
                module: m2,
                name: n2,
            },
        ) => n1 == n2 && (m1 == m2 || m1.is_empty() || m2.is_empty()),
        (Type::App { head: h1, arg: a1 }, MType::App(h2, a2)) => {
            match_instance_head(h1, h2, env) && match_instance_head(a1, a2, env)
        }
        (Type::Tuple(xs), MType::Tuple(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| match_instance_head(x, y, env))
        }
        (Type::Captured { ty, .. } | Type::Bounded { ty, .. }, t) => {
            match_instance_head(ty, t, env)
        }
        (p, MType::Captured { ty, .. }) => match_instance_head(p, ty, env),
        _ => false,
    }
}

fn subst_type_to_mtype(ty: &Type, env: &HashMap<&str, &MType>) -> MType {
    match ty {
        Type::Var(v) => env
            .get(v.as_str())
            .map_or_else(|| MType::CandVar(v.clone()), |t| (*t).clone()),
        Type::Con { module, name } => MType::Con {
            module: module.to_string(),
            name: name.to_string(),
        },
        Type::Symbol(s) => MType::Symbol(s.clone()),
        Type::App { head, arg } => MType::App(
            Box::new(subst_type_to_mtype(head, env)),
            Box::new(subst_type_to_mtype(arg, env)),
        ),
        Type::Tuple(xs) => MType::Tuple(xs.iter().map(|x| subst_type_to_mtype(x, env)).collect()),
        Type::Captured { ty, .. } | Type::Bounded { ty, .. } => subst_type_to_mtype(ty, env),
        _ => MType::Any,
    }
}

fn mtype_spine_con(ty: &MType) -> Option<(&str, Vec<&MType>)> {
    let mut args = Vec::new();
    let mut head = ty;
    while let MType::App(h, a) = head {
        args.push(a.as_ref());
        head = h.as_ref();
    }
    args.reverse();
    match head {
        MType::Con { name, .. } => Some((name.as_str(), args)),
        _ => None,
    }
}

fn mtype_eq(a: &MType, b: &MType) -> bool {
    match (a, b) {
        (MType::QueryRigid(x), MType::QueryRigid(y))
        | (MType::CandVar(x), MType::CandVar(y))
        | (MType::Symbol(x), MType::Symbol(y)) => x == y,
        (
            MType::Con {
                module: m1,
                name: n1,
            },
            MType::Con {
                module: m2,
                name: n2,
            },
        ) => n1 == n2 && (m1 == m2 || m1.is_empty() || m2.is_empty()),
        (MType::App(h1, a1), MType::App(h2, a2)) => mtype_eq(h1, h2) && mtype_eq(a1, a2),
        (MType::Tuple(xs), MType::Tuple(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| mtype_eq(x, y))
        }
        (MType::Captured { ty, .. }, other) | (other, MType::Captured { ty, .. }) => {
            mtype_eq(ty, other)
        }
        _ => false,
    }
}

fn is_ground(ty: &MType) -> bool {
    match ty {
        MType::CandVar(_) | MType::QueryRigid(_) | MType::QueryWild(_) | MType::Any => false,
        MType::Con { .. } | MType::Symbol(_) => true,
        MType::App(h, a) => is_ground(h) && is_ground(a),
        MType::Fun {
            param,
            effects,
            result,
        } => {
            is_ground(param)
                && is_ground(result)
                && effects
                    .as_ref()
                    .is_none_or(|e| is_ground(&e.0) && is_ground(&e.1))
        }
        MType::Tuple(xs) => xs.iter().all(is_ground),
        MType::Record { fields, tail } => {
            fields.values().all(is_ground) && tail.as_deref().is_none_or(is_ground)
        }
        MType::Row(r) => r.entries.iter().all(|(_, t)| is_ground(t)) && r.tails.is_empty(),
        MType::Captured { ty, .. } => is_ground(ty),
    }
}
