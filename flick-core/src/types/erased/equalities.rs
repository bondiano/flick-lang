//! Static index equalities implied by a single-constructor erased witness
//! parameter, used when lowering checker types into backend IR types.

use std::collections::{HashMap, HashSet};

use crate::iface::{Entity, Namespace};
use crate::types::Checker;
use crate::types::env::Form;
use crate::types::gadt::scheme::built;
use crate::types::ty::Type;

impl Checker<'_> {
    /// Returns the `(ctor_vars, built_type)` of the unique constructor of an
    /// eligible erased witness type, if statically unique.
    pub(super) fn unique_erased_ctor_built(&self, inner: &Type) -> Option<(HashSet<String>, Type)> {
        let bare = self.whnf(inner);
        let (head, _) = bare.spine();
        let Type::Con { module, name } = head else {
            return None;
        };
        let def = self.env.type_def(module, name)?;
        if def.native.is_some() {
            return None;
        }
        let Form::Adt { constructors, .. } = &def.form else {
            return None;
        };
        let mut found = None;
        for ctor in constructors {
            let entity = Entity {
                module: module.to_string(),
                namespace: Namespace::Constructor,
                name: ctor.clone(),
            };
            let scheme = self.env.value(&entity)?;
            let (ctor_vars, built_ty) = match scheme {
                Type::Forall { vars, body, .. } => (
                    vars.iter().map(|v| v.name.clone()).collect(),
                    built(body).clone(),
                ),
                other => (HashSet::new(), built(other).clone()),
            };
            if witness_structurally_compatible(&ctor_vars, &built_ty, &bare) {
                if found.is_some() {
                    return None;
                }
                found = Some((ctor_vars, built_ty));
            }
        }
        found
    }

    /// Extracts static `Var -> Type` substitutions forced by an erased witness
    /// parameter type (e.g. `NonEmptyEvidence s` forces `s -> Present`).
    #[cfg(not(target_arch = "wasm32"))]
    pub(in crate::types) fn erased_var_subst(&self, inner: &Type) -> Vec<(String, Type)> {
        let Some((ctor_vars, built_ty)) = self.unique_erased_ctor_built(inner) else {
            return Vec::new();
        };
        let bare = self.whnf(inner);
        let mut out = Vec::new();
        let mut seen = HashMap::new();
        collect_var_equalities(&ctor_vars, &built_ty, &bare, &mut seen, &mut out);
        out
    }

    pub(super) fn record_erased_skolem_equalities(&mut self, inner: &Type) {
        let Some((ctor_vars, built_ty)) = self.unique_erased_ctor_built(inner) else {
            return;
        };
        let bare = self.whnf(inner);
        let mut seen = HashMap::new();
        collect_skolem_equalities(
            &ctor_vars,
            &built_ty,
            &bare,
            &mut seen,
            &mut self.typing.erased.skolems,
        );
    }
}

fn mentions_any_var(ty: &Type, vars: &HashSet<String>) -> bool {
    !vars.is_empty() && ty.contains(&mut |t| matches!(t, Type::Var(n) if vars.contains(n)))
}

fn witness_structurally_compatible(
    ctor_vars: &HashSet<String>,
    ctor_ty: &Type,
    query: &Type,
) -> bool {
    match (ctor_ty, query) {
        (Type::Var(v), _) if ctor_vars.contains(v) => true,
        (_, Type::Var(_) | Type::Skolem(_) | Type::Meta(_) | Type::Error) => true,
        (
            Type::Con {
                module: m1,
                name: n1,
            },
            Type::Con {
                module: m2,
                name: n2,
            },
        ) => m1 == m2 && n1 == n2,
        (Type::App { head: h1, arg: a1 }, Type::App { head: h2, arg: a2 }) => {
            witness_structurally_compatible(ctor_vars, h1, h2)
                && witness_structurally_compatible(ctor_vars, a1, a2)
        }
        (Type::Tuple(xs), Type::Tuple(ys)) if xs.len() == ys.len() => xs
            .iter()
            .zip(ys)
            .all(|(x, y)| witness_structurally_compatible(ctor_vars, x, y)),
        _ => ctor_ty == query,
    }
}

fn collect_skolem_equalities(
    ctor_vars: &HashSet<String>,
    ctor_ty: &Type,
    query: &Type,
    seen: &mut HashMap<String, Type>,
    out: &mut HashMap<u32, Type>,
) {
    match (ctor_ty, query) {
        (Type::Var(v), _) if ctor_vars.contains(v) => {
            if let Some(prev) = seen.get(v) {
                if prev != query {
                    if let Type::Skolem(id) = query {
                        out.entry(*id).or_insert_with(|| prev.clone());
                    } else if let Type::Skolem(id) = prev {
                        out.entry(*id).or_insert_with(|| query.clone());
                    }
                }
            } else {
                seen.insert(v.clone(), query.clone());
            }
        }
        (_, Type::Skolem(id)) if !mentions_any_var(ctor_ty, ctor_vars) => {
            out.entry(*id).or_insert_with(|| ctor_ty.clone());
        }
        (Type::App { head: h1, arg: a1 }, Type::App { head: h2, arg: a2 }) => {
            collect_skolem_equalities(ctor_vars, h1, h2, seen, out);
            collect_skolem_equalities(ctor_vars, a1, a2, seen, out);
        }
        (Type::Tuple(xs), Type::Tuple(ys)) if xs.len() == ys.len() => {
            for (x, y) in xs.iter().zip(ys) {
                collect_skolem_equalities(ctor_vars, x, y, seen, out);
            }
        }
        _ => {}
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn collect_var_equalities(
    ctor_vars: &HashSet<String>,
    ctor_ty: &Type,
    query: &Type,
    seen: &mut HashMap<String, Type>,
    out: &mut Vec<(String, Type)>,
) {
    match (ctor_ty, query) {
        (Type::Var(v), _) if ctor_vars.contains(v) => {
            if let Some(prev) = seen.get(v) {
                if prev != query {
                    if let Type::Var(name) = query {
                        if !out.iter().any(|(n, _)| n == name) {
                            out.push((name.clone(), prev.clone()));
                        }
                    } else if let Type::Var(name) = prev
                        && !out.iter().any(|(n, _)| n == name)
                    {
                        out.push((name.clone(), query.clone()));
                    }
                }
            } else {
                seen.insert(v.clone(), query.clone());
            }
        }
        (_, Type::Var(name)) if !mentions_any_var(ctor_ty, ctor_vars) => {
            if !out.iter().any(|(n, _)| n == name) {
                out.push((name.clone(), ctor_ty.clone()));
            }
        }
        (Type::App { head: h1, arg: a1 }, Type::App { head: h2, arg: a2 }) => {
            collect_var_equalities(ctor_vars, h1, h2, seen, out);
            collect_var_equalities(ctor_vars, a1, a2, seen, out);
        }
        (Type::Tuple(xs), Type::Tuple(ys)) if xs.len() == ys.len() => {
            for (x, y) in xs.iter().zip(ys) {
                collect_var_equalities(ctor_vars, x, y, seen, out);
            }
        }
        _ => {}
    }
}
