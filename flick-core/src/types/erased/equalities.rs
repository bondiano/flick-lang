//! Static index equalities implied by a single-constructor erased witness
//! parameter, used when lowering checker types into backend IR types.

use std::collections::{HashMap, HashSet};

use crate::iface::{Entity, Namespace};
use crate::types::Checker;
use crate::types::env::Form;
use crate::types::gadt::columns::replace_skolems;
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
        let mut subst: Vec<(String, Type)> = Vec::new();
        solve(self.erased_equalities(inner), |left, right| {
            let (left, right) = (left.substitute(&subst), right.substitute(&subst));
            let found = match (&left, &right) {
                (ty, Type::Var(name)) | (Type::Var(name), ty) => (name.clone(), ty.clone()),
                _ => return Some((left, right)),
            };
            if !found
                .1
                .contains(&mut |t| matches!(t, Type::Var(n) if *n == found.0))
            {
                let found = [found];
                for (_, earlier) in &mut subst {
                    *earlier = earlier.substitute(&found);
                }
                subst.extend(found);
            }
            None
        });
        subst
    }

    /// The same equalities for the body of the function, where its type
    /// variables are rigid. They hold on top of what the witnesses before this
    /// one say, as [`erased_var_subst`](Self::erased_var_subst) is applied to
    /// the witnesses after it.
    pub(super) fn record_erased_skolem_equalities(&mut self, inner: &Type) {
        let mut equals: Vec<(u32, Type)> = (self.typing.erased.skolems.iter())
            .map(|(id, ty)| (*id, ty.clone()))
            .collect();
        let known = equals.len();
        solve(self.erased_equalities(inner), |left, right| {
            let left = replace_skolems(left, &equals);
            let right = replace_skolems(right, &equals);
            let (id, ty) = match (&left, &right) {
                (ty, Type::Skolem(id)) | (Type::Skolem(id), ty) => (*id, ty.clone()),
                _ => return Some((left, right)),
            };
            if !ty.contains(&mut |t| matches!(t, Type::Skolem(s) if *s == id)) {
                equals.push((id, ty));
            }
            None
        });
        self.typing.erased.skolems.extend(equals.drain(known..));
    }

    /// The pairs of types that a witness of the type `inner` makes equal.
    fn erased_equalities(&self, inner: &Type) -> Vec<(Type, Type)> {
        let Some((ctor_vars, built_ty)) = self.unique_erased_ctor_built(inner) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        collect_equalities(
            &ctor_vars,
            &built_ty,
            &self.whnf(inner),
            &mut HashMap::new(),
            &mut out,
        );
        out
    }
}

/// Offers each equality to `bind`, which takes one with a variable on a side
/// and gives any other back resolved; the parts of that one are equal too.
fn solve(
    mut equalities: Vec<(Type, Type)>,
    mut bind: impl FnMut(&Type, &Type) -> Option<(Type, Type)>,
) {
    equalities.reverse();
    while let Some((left, right)) = equalities.pop() {
        let Some(pair) = (left != right).then(|| bind(&left, &right)).flatten() else {
            continue;
        };
        match pair {
            (Type::App { head: h1, arg: a1 }, Type::App { head: h2, arg: a2 }) => {
                equalities.push((*a1, *a2));
                equalities.push((*h1, *h2));
            }
            (Type::Tuple(xs), Type::Tuple(ys)) if xs.len() == ys.len() => {
                equalities.extend(xs.into_iter().zip(ys).rev());
            }
            (
                Type::Fun {
                    param: p1,
                    result: r1,
                    ..
                },
                Type::Fun {
                    param: p2,
                    result: r2,
                    ..
                },
            ) => {
                equalities.push((*r1, *r2));
                equalities.push((*p1, *p2));
            }
            _ => {}
        }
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

fn collect_equalities(
    ctor_vars: &HashSet<String>,
    ctor_ty: &Type,
    query: &Type,
    seen: &mut HashMap<String, Type>,
    out: &mut Vec<(Type, Type)>,
) {
    match (ctor_ty, query) {
        (Type::Var(v), _) if ctor_vars.contains(v) => {
            if let Some(first) = seen.get(v) {
                out.push((first.clone(), query.clone()));
            } else {
                seen.insert(v.clone(), query.clone());
            }
        }
        (_, Type::Var(_) | Type::Skolem(_)) if !mentions_any_var(ctor_ty, ctor_vars) => {
            out.push((ctor_ty.clone(), query.clone()));
        }
        (Type::App { head: h1, arg: a1 }, Type::App { head: h2, arg: a2 }) => {
            collect_equalities(ctor_vars, h1, h2, seen, out);
            collect_equalities(ctor_vars, a1, a2, seen, out);
        }
        (Type::Tuple(xs), Type::Tuple(ys)) if xs.len() == ys.len() => {
            for (x, y) in xs.iter().zip(ys) {
                collect_equalities(ctor_vars, x, y, seen, out);
            }
        }
        _ => {}
    }
}
