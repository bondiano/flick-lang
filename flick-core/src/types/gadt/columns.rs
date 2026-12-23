//! The types of the columns of the exhaustiveness check: the fields of a
//! constructor at the type of the value it is matched against, and whether
//! that value can be built by it at all.

use super::refine::Refined;
use super::row_facts::{self, Equation};
use super::scheme::{built, is_hidden_captures};
use crate::iface::{Entity, Namespace};
use crate::types::Checker;
use crate::types::error_match::error_column;
use crate::types::kinds::Kind;
use crate::types::lang::Lang;
use crate::types::patterns::Ctor;
use crate::types::ty::{Binder, Type};

/// What each rigid variable of a matched type equals, as a constructor tells.
type Equals = Vec<(u32, Type)>;

/// Facts learned along one usefulness specialization. Constructor-local
/// existential indices and row variables get a fresh identity per constructor
/// occurrence, shared across its fields; facts never enter inference.
#[derive(Clone, Debug, PartialEq)]
pub(in crate::types) struct Coverage {
    equations: Vec<Equation>,
    rigid_kinds: Vec<(u32, Kind)>,
    scope: usize,
    next_skolem: u32,
}

impl Coverage {
    pub(in crate::types) fn new(checker: &Checker<'_>) -> Self {
        Self {
            equations: checker.store.row_equalities.clone(),
            rigid_kinds: Vec::new(),
            scope: 0,
            next_skolem: checker.store.next_skolem_id(),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(in crate::types) struct Columns {
    pub types: Vec<Type>,
    pub facts: Coverage,
}

/// The specialized fields of one constructor occurrence together with the
/// equalities, row equations, and synthetic existential rigid variables it
/// introduces.
struct Specialized {
    fields: Vec<Type>,
    equals: Equals,
    rows: Vec<Equation>,
    rigid_kinds: Vec<(u32, Kind)>,
    next_skolem: u32,
}

impl Checker<'_> {
    /// Whether the constructor `name` of the type `module.ty_name` builds
    /// values of type `ty`.
    pub(in crate::types) fn builds(
        &self,
        module: &str,
        ty_name: &str,
        name: &str,
        ty: &Type,
    ) -> bool {
        let ctor = Ctor::Variant {
            module: module.to_owned(),
            ty: ty_name.to_owned(),
            name: name.to_owned(),
        };
        self.columns_after(&ctor, ty, 0, &[], &Coverage::new(self))
            .is_some()
    }

    /// The columns once one of type `ty` is specialized to `ctor`: its
    /// `arity` fields, then `rest`, the other parts of the same value, which
    /// learn what `ctor` tells about the rigid variables of `ty`. `None` when
    /// no value of `ty` is built by `ctor`.
    pub(in crate::types) fn columns_after(
        &self,
        ctor: &Ctor,
        ty: &Type,
        arity: usize,
        rest: &[Type],
        facts: &Coverage,
    ) -> Option<Columns> {
        let Specialized {
            fields: mut columns,
            equals,
            rows,
            rigid_kinds,
            next_skolem,
        } = self.ctor_fields_at(ctor, ty, arity, facts)?;
        columns.extend(rest.iter().map(|t| replace_skolems(t, &equals)));
        let mut equations: Vec<_> = facts
            .equations
            .iter()
            .map(|e| Equation {
                kind: e.kind,
                left: replace_skolems(&e.left, &equals),
                right: replace_skolems(&e.right, &equals),
                level: e.level,
            })
            .collect();
        equations.extend(rows);
        row_facts::consistent(self, &equations).then_some(Columns {
            types: columns,
            facts: Coverage {
                equations,
                rigid_kinds,
                scope: facts.scope + 1,
                next_skolem,
            },
        })
    }

    /// The types of the `arity` fields of `ctor` in a value of type `ty`, and
    /// what it tells about the rigid variables of `ty`; `None` when no value
    /// of `ty` is built by it. A type that is not known makes its fields not
    /// known either (`Error`).
    fn ctor_fields_at(
        &self,
        ctor: &Ctor,
        ty: &Type,
        arity: usize,
        facts: &Coverage,
    ) -> Option<Specialized> {
        let plain = |fields: Vec<Type>| {
            Some(Specialized {
                fields,
                equals: Vec::new(),
                rows: Vec::new(),
                rigid_kinds: facts.rigid_kinds.clone(),
                next_skolem: facts.next_skolem,
            })
        };
        let unknown = || plain(vec![Type::Error; arity]);
        if *ty == Type::Error {
            return unknown();
        }
        let t = match self.errors_row(ty) {
            Some(row) => match error_column(ctor, &row)? {
                Type::Error => return unknown(),
                element => self.whnf(&element),
            },
            None => self.whnf(ty),
        };
        match ctor {
            Ctor::Variant { module, name, .. } => {
                self.variant_fields_at(module, name, &t, arity, facts)
            }
            Ctor::Tuple(_) => match t {
                Type::Tuple(items) if items.len() == arity => plain(items),
                _ => unknown(),
            },
            Ctor::List(_) | Ctor::ListRest(_) => match t.spine() {
                (head, args) if head.is_lang(Lang::List) && args.len() == 1 => {
                    plain(vec![args[0].clone(); arity])
                }
                _ => unknown(),
            },
            Ctor::Bool(_) | Ctor::Unit | Ctor::Literal(_) => unknown(),
        }
    }

    /// Specializes a variant constructor `module.name` against `t`, assigning
    /// fresh rigid identities to its existential variables.
    fn variant_fields_at(
        &self,
        module: &str,
        name: &str,
        t: &Type,
        arity: usize,
        facts: &Coverage,
    ) -> Option<Specialized> {
        let unknown = || {
            Some(Specialized {
                fields: vec![Type::Error; arity],
                equals: Vec::new(),
                rows: Vec::new(),
                rigid_kinds: facts.rigid_kinds.clone(),
                next_skolem: facts.next_skolem,
            })
        };
        let entity = Entity {
            module: module.to_owned(),
            namespace: Namespace::Constructor,
            name: name.to_owned(),
        };
        let Some(scheme) = self.env.value(&entity) else {
            return unknown();
        };
        let (vars, body) = match scheme {
            Type::Forall { vars, body, .. } => (&vars[..], &**body),
            t => (&[][..], t),
        };
        let scope = facts.scope;
        let fresh: Vec<_> = vars
            .iter()
            .filter(|v| !is_hidden_captures(v))
            .map(|v| {
                (
                    v.name.clone(),
                    Type::Var(format!("$coverage/{scope}/{}", v.name)),
                )
            })
            .collect();
        let body = body.substitute(&fresh);
        let vars: Vec<_> = vars
            .iter()
            .map(|v| {
                let name = fresh.iter().find(|(name, _)| name == &v.name).map_or_else(
                    || v.name.clone(),
                    |(_, ty)| {
                        let Type::Var(name) = ty else { unreachable!() };
                        name.clone()
                    },
                );
                Binder { name, ..v.clone() }
            })
            .collect();
        let locals: Vec<Binder> = vars
            .iter()
            .filter(|v| !is_hidden_captures(v))
            .cloned()
            .collect();
        let (bound, equals, rows) =
            match self.refine_with_kinds(&locals, built(&body), t, &facts.rigid_kinds) {
                Refined::Impossible => return None,
                Refined::Unifier {
                    bound,
                    equals,
                    rows,
                } => (bound, equals, rows),
                Refined::Unknown | Refined::Unsupported(_) => return unknown(),
            };
        let ExistentialSubst {
            subst,
            rigid_kinds,
            next_skolem,
        } = existential_subst(&vars, &bound, facts);
        let equals: Equals = equals
            .into_iter()
            .map(|(s, ty)| (s, ty.substitute(&subst)))
            .collect();
        let rows: Vec<Equation> = rows.into_iter().map(|e| e.substitute(&subst)).collect();
        let mut fields = Vec::new();
        let mut current = body.substitute(&subst);
        while let Type::Fun { param, result, .. } = current {
            fields.push(replace_skolems(&param, &equals));
            current = *result;
        }
        if fields.len() == arity {
            Some(Specialized {
                fields,
                equals,
                rows,
                rigid_kinds,
                next_skolem,
            })
        } else {
            unknown()
        }
    }
}

struct ExistentialSubst {
    subst: Vec<(String, Type)>,
    rigid_kinds: Vec<(u32, Kind)>,
    next_skolem: u32,
}

/// Builds the coverage substitution for a constructor's quantified variables:
/// each hidden existential variable gets a fresh rigid identity shared across
/// all of the constructor's fields, while hidden capture rows stay opaque.
fn existential_subst(
    vars: &[Binder],
    bound: &[(String, Type)],
    facts: &Coverage,
) -> ExistentialSubst {
    let mut next_skolem = facts.next_skolem;
    let mut rigid_kinds = facts.rigid_kinds.clone();
    let mut subst: Vec<(String, Type)> = Vec::with_capacity(vars.len());
    for v in vars {
        if let Some((_, ty)) = bound.iter().find(|(b, _)| *b == v.name) {
            subst.push((v.name.clone(), ty.clone()));
        } else if is_hidden_captures(v) {
            subst.push((v.name.clone(), Type::Error));
        } else {
            let skolem = next_skolem;
            next_skolem = next_skolem
                .checked_add(1)
                .expect("fewer than 2^32 coverage rigid variables");
            rigid_kinds.push((skolem, v.kind.clone()));
            subst.push((v.name.clone(), Type::Skolem(skolem)));
        }
    }
    // A bound variable may stand for one that the constructor hides.
    let subst = subst
        .iter()
        .map(|(v, ty)| (v.clone(), ty.substitute(&subst)))
        .collect();
    ExistentialSubst {
        subst,
        rigid_kinds,
        next_skolem,
    }
}

/// `t` with the rigid variables an arm learned the types of replaced.
pub(in crate::types) fn replace_skolems(t: &Type, equals: &[(u32, Type)]) -> Type {
    if equals.is_empty() {
        return t.clone();
    }
    match t {
        Type::Skolem(s) => equals
            .iter()
            .find(|(x, _)| x == s)
            .map_or_else(|| t.clone(), |(_, ty)| replace_skolems(ty, equals)),
        t => t.map_children(&mut |c| replace_skolems(c, equals)),
    }
}

#[cfg(test)]
mod tests {
    use crate::diagnostics::{Code, codes};
    use crate::source::SourceMap;

    fn check(source: &str) -> Vec<(Code, String)> {
        let mut sources = SourceMap::default();
        let file = sources.add("Hidden.fl", source);
        crate::check(&sources, file)
            .into_iter()
            .map(|d| (d.code, d.message))
            .collect()
    }

    const PREAMBLE: &str = "\
module Hidden exposing (..)

type Tag a =
  | IsNat : Tag Int
  | IsBool : Tag Bool

type Packed =
  | Both (Tag a) (Tag a) : Packed
";

    #[test]
    fn shared_existential_index_eliminates_heterogeneous_match() {
        let source = format!(
            "{PREAMBLE}
inspect : Packed -> Bool
let inspect packed =
  match packed with
  | Both IsNat IsNat -> true
  | Both IsBool IsBool -> false
"
        );
        assert_eq!(check(&source), Vec::new());
    }

    #[test]
    fn shared_existential_index_reports_missing_homogeneous_arm() {
        let source = format!(
            "{PREAMBLE}
inspect : Packed -> Bool
let inspect packed =
  match packed with
  | Both IsNat IsNat -> true
"
        );
        let diags = check(&source);
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].0, codes::T009);
        assert!(diags[0].1.contains("`Both IsBool _`"), "{diags:?}");
    }

    #[test]
    fn shared_existential_index_flags_heterogeneous_arm_as_unreachable() {
        let source = format!(
            "{PREAMBLE}
inspect : Packed -> Bool
let inspect packed =
  match packed with
  | Both IsNat IsNat -> true
  | Both IsBool IsBool -> false
  | Both IsNat IsBool -> false
"
        );
        let diags = check(&source);
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].0, codes::T010);
        assert!(
            diags[0]
                .1
                .contains("no value of the matched type is built so"),
            "{diags:?}"
        );
    }

    #[test]
    fn separate_existential_packages_keep_independent_indices() {
        let missing_cross = format!(
            "{PREAMBLE}
inspect_pair : (Packed, Packed) -> Bool
let inspect_pair pair =
  match pair with
  | (Both IsNat IsNat, Both IsNat IsNat) -> true
  | (Both IsBool IsBool, Both IsBool IsBool) -> false
"
        );
        let diags = check(&missing_cross);
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].0, codes::T009);
        assert!(
            diags[0].1.contains("`(Both IsNat IsNat, Both IsBool _)`"),
            "{diags:?}"
        );

        let complete = format!(
            "{PREAMBLE}
inspect_pair : (Packed, Packed) -> Bool
let inspect_pair pair =
  match pair with
  | (Both IsNat IsNat, Both IsNat IsNat) -> true
  | (Both IsNat IsNat, Both IsBool IsBool) -> false
  | (Both IsBool IsBool, Both IsNat IsNat) -> false
  | (Both IsBool IsBool, Both IsBool IsBool) -> true
"
        );
        assert_eq!(check(&complete), Vec::new());
    }

    #[test]
    fn existential_service_row_index_shared_across_fields() {
        let source = "\
module HiddenRows exposing (..)

service Db =
  get : Unit ->{} Unit

service Log =
  write : Unit ->{} Unit

type RowChoice (r : ServiceRow) =
  | JustDb : RowChoice {Db}
  | WithLog : RowChoice {Db, Log}

type PackedRow =
  | BothRows (RowChoice r) (RowChoice r) : PackedRow

inspect : PackedRow -> Bool
let inspect packed =
  match packed with
  | BothRows JustDb JustDb -> true
  | BothRows WithLog WithLog -> false
";
        assert_eq!(check(source), Vec::new());
    }
}
