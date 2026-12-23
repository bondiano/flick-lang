//! Erasure of `fc::Type::Erased` witness parameter stages when translating
//! `flick-core` schemes into λFlick schemes.
//!
//! Lowering removes every `erased W` parameter stage and every `match` on its
//! statically unique constructor before IR. To check lowered λFlick terms
//! against their schemes, we drop each erased arrow stage and apply the static
//! index equalities implied by that constructor (e.g. `NonEmptyEvidence s`
//! forces `s = Present`).

use std::collections::{HashMap, HashSet};

use flick_core::types as fc;

use crate::syntax::Path;

/// Raw ADT constructor lists and constructor schemes indexed by `Path`,
/// collected during `Decls::add_kinds` before scheme translation.
#[derive(Clone, Default)]
pub struct ErasedWitnesses {
    pub adts: HashMap<Path, Vec<String>>,
    pub ctors: HashMap<Path, fc::Type>,
}

impl ErasedWitnesses {
    /// Returns `ty` with every `erased W -> ...` stage removed and its
    /// statically forced index equalities substituted into the enclosing scheme.
    pub fn erase(&self, ty: &fc::Type) -> fc::Type {
        if !contains_erased(ty) {
            return ty.clone();
        }
        self.erase_ty(ty)
    }

    fn erase_ty(&self, ty: &fc::Type) -> fc::Type {
        match ty {
            fc::Type::Forall {
                vars,
                constraints,
                body,
            } => {
                let mut subst = Vec::new();
                let stripped = self.strip_erased_spine(body, &mut subst);
                let bound: HashSet<&str> = vars.iter().map(|b| b.name.as_str()).collect();
                let local_subst: Vec<(String, fc::Type)> = subst
                    .into_iter()
                    .filter(|(name, _)| bound.contains(name.as_str()))
                    .collect();
                let (vars, constraints, body) = if local_subst.is_empty() {
                    (vars.clone(), constraints.clone(), stripped)
                } else {
                    let removed: HashSet<&str> =
                        local_subst.iter().map(|(n, _)| n.as_str()).collect();
                    let vars = vars
                        .iter()
                        .filter(|b| !removed.contains(b.name.as_str()))
                        .cloned()
                        .collect();
                    let constraints = constraints
                        .iter()
                        .map(|c| c.substitute(&local_subst))
                        .collect();
                    let body = stripped.substitute(&local_subst);
                    (vars, constraints, body)
                };
                fc::Type::Forall {
                    vars,
                    constraints: constraints.iter().map(|c| self.erase_ty(c)).collect(),
                    body: Box::new(self.erase_ty(&body)),
                }
            }
            fc::Type::Fun {
                param,
                effects: None,
                result,
                ..
            } if matches!(param.as_ref(), fc::Type::Erased(_)) => {
                let fc::Type::Erased(inner) = param.as_ref() else {
                    unreachable!();
                };
                let mut subst = Vec::new();
                self.refine(inner, &mut subst);
                self.erase_ty(&result.substitute(&subst))
            }
            fc::Type::Captured {
                ty: inner,
                captures,
                value,
                elided,
            } if matches!(
                inner.as_ref(),
                fc::Type::Fun { param, effects: None, .. }
                    if matches!(param.as_ref(), fc::Type::Erased(_))
            ) =>
            {
                let erased = self.erase_ty(inner);
                if matches!(erased, fc::Type::Fun { .. } | fc::Type::Forall { .. }) {
                    fc::Type::Captured {
                        ty: Box::new(erased),
                        captures: captures.clone(),
                        value: *value,
                        elided: *elided,
                    }
                } else {
                    erased
                }
            }
            other => other.map_children(&mut |child| self.erase_ty(child)),
        }
    }

    fn strip_erased_spine(&self, ty: &fc::Type, subst: &mut Vec<(String, fc::Type)>) -> fc::Type {
        match ty {
            fc::Type::Fun {
                param,
                effects: None,
                result,
                ..
            } if matches!(param.as_ref(), fc::Type::Erased(_)) => {
                let fc::Type::Erased(inner) = param.as_ref() else {
                    unreachable!();
                };
                self.refine(&inner.substitute(subst), subst);
                self.strip_erased_spine(result, subst)
            }
            fc::Type::Fun {
                param_name,
                param,
                effects,
                stage,
                result,
            } => fc::Type::Fun {
                param_name: param_name.clone(),
                param: param.clone(),
                effects: effects.clone(),
                stage: *stage,
                result: Box::new(self.strip_erased_spine(result, subst)),
            },
            fc::Type::Captured {
                ty: inner,
                captures,
                value,
                elided,
            } => {
                let next = self.strip_erased_spine(inner, subst);
                if matches!(next, fc::Type::Fun { .. } | fc::Type::Forall { .. }) {
                    fc::Type::Captured {
                        ty: Box::new(next),
                        captures: captures.clone(),
                        value: *value,
                        elided: *elided,
                    }
                } else {
                    next
                }
            }
            other => other.clone(),
        }
    }

    /// Adds what a witness of the type `inner` says to `subst`.
    fn refine(&self, inner: &fc::Type, subst: &mut Vec<(String, fc::Type)>) {
        let bare_inner = bare(inner);
        let Some((ctor_vars, built_ty)) = self.unique_ctor_built(bare_inner) else {
            return;
        };
        let mut equal = Vec::new();
        let mut seen = HashMap::new();
        collect_equalities(&ctor_vars, &built_ty, bare_inner, &mut seen, &mut equal);
        for (left, right) in equal {
            equate(&left, &right, subst);
        }
    }

    fn unique_ctor_built(&self, inner: &fc::Type) -> Option<(HashSet<String>, fc::Type)> {
        let bare_inner = bare(inner);
        let (head, _) = bare_inner.spine();
        let fc::Type::Con { module, name } = head else {
            return None;
        };
        let ctors = self.adts.get(&Path::new(module, name))?;
        let mut found = None;
        for ctor in ctors {
            let scheme = self.ctors.get(&Path::new(module, ctor))?;
            let (ctor_vars, built_ty) = match bare(scheme) {
                fc::Type::Forall { vars, body, .. } => (
                    vars.iter().map(|v| v.name.clone()).collect(),
                    built(body).clone(),
                ),
                other => (HashSet::new(), built(other).clone()),
            };
            if structurally_compatible(&ctor_vars, &built_ty, bare_inner) {
                if found.is_some() {
                    return None;
                }
                found = Some((ctor_vars, built_ty));
            }
        }
        found
    }
}

fn contains_erased(ty: &fc::Type) -> bool {
    ty.contains(&mut |t| matches!(t, fc::Type::Erased(_)))
}

fn bare(mut ty: &fc::Type) -> &fc::Type {
    while let fc::Type::Captured { ty: inner, .. } | fc::Type::Bounded { ty: inner, .. } = ty {
        ty = inner;
    }
    ty
}

fn built(mut ty: &fc::Type) -> &fc::Type {
    loop {
        ty = bare(ty);
        if let fc::Type::Fun { result, .. } = ty {
            ty = result;
        } else {
            return ty;
        }
    }
}

fn mentions_any_var(ty: &fc::Type, vars: &HashSet<String>) -> bool {
    !vars.is_empty() && ty.contains(&mut |t| matches!(t, fc::Type::Var(n) if vars.contains(n)))
}

fn structurally_compatible(
    ctor_vars: &HashSet<String>,
    ctor_ty: &fc::Type,
    query: &fc::Type,
) -> bool {
    match (ctor_ty, query) {
        (fc::Type::Var(v), _) if ctor_vars.contains(v) => true,
        (_, fc::Type::Var(_) | fc::Type::Skolem(_) | fc::Type::Meta(_) | fc::Type::Error) => true,
        (
            fc::Type::Con {
                module: m1,
                name: n1,
            },
            fc::Type::Con {
                module: m2,
                name: n2,
            },
        ) => m1 == m2 && n1 == n2,
        (fc::Type::App { head: h1, arg: a1 }, fc::Type::App { head: h2, arg: a2 }) => {
            structurally_compatible(ctor_vars, h1, h2) && structurally_compatible(ctor_vars, a1, a2)
        }
        (fc::Type::Tuple(xs), fc::Type::Tuple(ys)) if xs.len() == ys.len() => xs
            .iter()
            .zip(ys)
            .all(|(x, y)| structurally_compatible(ctor_vars, x, y)),
        _ => ctor_ty == query,
    }
}

/// The pairs of types that a witness built as `ctor_ty` makes equal. `seen` has
/// what stood at the first place of each constructor variable: what stands at
/// a later place of it (`Refl : Eq a a`) is the same type.
fn collect_equalities(
    ctor_vars: &HashSet<String>,
    ctor_ty: &fc::Type,
    query: &fc::Type,
    seen: &mut HashMap<String, fc::Type>,
    out: &mut Vec<(fc::Type, fc::Type)>,
) {
    match (ctor_ty, query) {
        (fc::Type::Var(v), _) if ctor_vars.contains(v) => match seen.get(v) {
            Some(first) => out.push((first.clone(), query.clone())),
            None => drop(seen.insert(v.clone(), query.clone())),
        },
        (_, fc::Type::Var(_)) if !mentions_any_var(ctor_ty, ctor_vars) => {
            out.push((ctor_ty.clone(), query.clone()));
        }
        (fc::Type::App { head: h1, arg: a1 }, fc::Type::App { head: h2, arg: a2 }) => {
            collect_equalities(ctor_vars, h1, h2, seen, out);
            collect_equalities(ctor_vars, a1, a2, seen, out);
        }
        (fc::Type::Tuple(xs), fc::Type::Tuple(ys)) if xs.len() == ys.len() => {
            for (x, y) in xs.iter().zip(ys) {
                collect_equalities(ctor_vars, x, y, seen, out);
            }
        }
        _ => {}
    }
}

/// Unifies two types under `subst`, whose targets name no variable it replaces.
fn equate(left: &fc::Type, right: &fc::Type, subst: &mut Vec<(String, fc::Type)>) {
    let (left, right) = (left.substitute(subst), right.substitute(subst));
    if left == right {
        return;
    }
    match (&left, &right) {
        (ty, fc::Type::Var(name)) | (fc::Type::Var(name), ty) => {
            if ty.contains(&mut |t| matches!(t, fc::Type::Var(n) if n == name)) {
                return;
            }
            let found = [(name.clone(), ty.clone())];
            for (_, earlier) in subst.iter_mut() {
                *earlier = earlier.substitute(&found);
            }
            subst.extend(found);
        }
        (fc::Type::App { head: h1, arg: a1 }, fc::Type::App { head: h2, arg: a2 }) => {
            equate(h1, h2, subst);
            equate(a1, a2, subst);
        }
        (fc::Type::Tuple(xs), fc::Type::Tuple(ys)) if xs.len() == ys.len() => {
            for (x, y) in xs.iter().zip(ys) {
                equate(x, y, subst);
            }
        }
        (
            fc::Type::Fun {
                param: p1,
                result: r1,
                ..
            },
            fc::Type::Fun {
                param: p2,
                result: r2,
                ..
            },
        ) => {
            equate(p1, p2, subst);
            equate(r1, r2, subst);
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::check::{TypeError, check_program};
    use crate::run;
    use crate::syntax::{Name, Path};

    fn errors(src: &str) -> Vec<(Path, TypeError)> {
        let modules = run::compile_source(src).expect("compile");
        let checked: HashSet<Name> = (modules.iter())
            .map(|m| Name::from(m.name.as_str()))
            .collect();
        check_program(&run::program(&modules), &run::decls(&modules), &checked)
    }

    /// `Refl : Eq a a` says its two arguments are one type, directly, inside
    /// a type, part by part and together with other witnesses.
    #[test]
    fn a_repeated_constructor_variable_equates_its_places() {
        let found = errors(
            r"module App.Cast exposing (..)

type Eq a b =
  | Refl : Eq a a

cast : erased (Eq a b) -> a -> b
let cast proof value =
  match proof with
  | Refl -> value

nested : erased (Eq (List a) b) -> List a -> b
let nested proof value =
  match proof with
  | Refl -> value

through : erased (Eq a b) -> erased (Eq b c) -> a -> c
let through first second value =
  match first with
  | Refl ->
    match second with
    | Refl -> value

back : erased (Eq a b) -> erased (Eq c b) -> a -> c
let back first second value =
  match first with
  | Refl ->
    match second with
    | Refl -> value

around : erased (Eq a b) -> erased (Eq a c) -> erased (Eq d c) -> b -> d
let around first second third value =
  match first with
  | Refl ->
    match second with
    | Refl ->
      match third with
      | Refl -> value

parts : erased (Eq (List a, b) (List b, c)) -> List a -> List c
let parts proof values =
  match proof with
  | Refl -> values

type Chain a b c d =
  | Linked : Chain a a b b

linked : erased (Chain a b b c) -> a -> c
let linked proof value =
  match proof with
  | Linked -> value

used : Unit -> Int
let used () =
  cast Refl 1
    + through Refl Refl 2
    + back Refl Refl 3
    + around Refl Refl Refl 4
    + linked Linked (List.length (parts Refl [5]))
",
        );
        assert!(found.is_empty(), "{found:#?}");
    }

    #[test]
    fn model_accepts_erased_witness_program() {
        let src = r"module App.ErasedWitness exposing (minimum, forward, minimum_checked)

kind BatchShape = Empty | Present

type Batch (s : BatchShape) a =
  | EmptyBatch : Batch Empty a
  | FilledBatch a (List a) : Batch Present a

type NonEmptyEvidence (s : BatchShape) =
  | PresentEvidence : NonEmptyEvidence Present

smaller : Ord a => a -> a -> a
let smaller best value =
  match compare value best with
  | LT -> value
  | _ -> best

minimum : Ord a => erased (NonEmptyEvidence s) -> Batch s a -> a
let minimum evidence batch =
  match evidence with
  | PresentEvidence ->
    match batch with
    | FilledBatch first rest ->
      List.fold_left smaller first rest

forward : Ord a => erased (NonEmptyEvidence s) -> Batch s a -> a
let forward ev batch =
  match ev with
  | PresentEvidence -> minimum ev batch

minimum_checked : Ord a => List a -> Option a
let minimum_checked prices =
  match prices with
  | [] -> None
  | [first, ...rest] -> Some (forward PresentEvidence (FilledBatch first rest))
";
        let modules = run::compile_source(src).expect("compile");
        let decls = run::decls(&modules);
        let program = run::program(&modules);
        let checked: HashSet<Name> = modules
            .iter()
            .map(|m| Name::from(m.name.as_str()))
            .collect();
        let errors = check_program(&program, &decls, &checked);
        assert!(
            errors.is_empty(),
            "unexpected model errors:\n{errors:#?}\nminimum scheme={:?}\nadts={:?}\nctors={:?}",
            decls.values.get(&Path::new("App.ErasedWitness", "minimum")),
            decls
                .erased_witnesses
                .adts
                .get(&Path::new("App.ErasedWitness", "NonEmptyEvidence")),
            decls
                .erased_witnesses
                .ctors
                .get(&Path::new("App.ErasedWitness", "PresentEvidence")),
        );
    }
}
