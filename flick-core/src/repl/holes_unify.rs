//! Structural type unification and ranking for REPL typed-hole fits.

use std::collections::{BTreeMap, BTreeSet};

use crate::types::lang::Lang;
use crate::types::{Row, Type, without_value_captures};

/// Scope origin tier for a hole fit candidate, ordered by preference.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum FitTier {
    /// Lexical local variable or parameter in the current phrase.
    Local = 0,
    /// Binding defined in an earlier REPL phrase (`<repl:K>`).
    Session = 1,
    /// Unqualified name brought in via `import M exposing (...)` or `Prelude`.
    OpenImport = 2,
}

/// One in-scope candidate matching a typed hole.
#[derive(Debug, Clone)]
pub struct HoleFit {
    pub name: String,
    pub ty: Type,
    pub tier: FitTier,
    /// `0` for explicit user imports / locals, `1` for `Prelude` or `it`.
    pub sub_tier: u8,
    /// `0` for concrete match, `1` for polymorphic structured match, `2` for bare type var.
    pub specificity: u8,
    /// Recency key: higher means newer phrase or closer local scope.
    pub recency: usize,
}

/// Clean display type for a hole: removes internal capture qualifiers while
/// keeping user-visible function, application, tuple, record, and row structure.
pub(super) fn clean_hole_type(ty: &Type) -> Type {
    strip_captures(&without_value_captures(ty, &[]))
}

fn strip_captures(ty: &Type) -> Type {
    match ty {
        Type::Captured { ty, .. } | Type::Bounded { ty, .. } => strip_captures(ty),
        Type::App { head, arg } => Type::App {
            head: Box::new(strip_captures(head)),
            arg: Box::new(strip_captures(arg)),
        },
        Type::Fun {
            param_name,
            param,
            effects,
            stage,
            result,
        } => Type::Fun {
            param_name: param_name.clone(),
            param: Box::new(strip_captures(param)),
            effects: effects.clone(),
            stage: *stage,
            result: Box::new(strip_captures(result)),
        },
        Type::Tuple(items) => Type::Tuple(items.iter().map(strip_captures).collect()),
        Type::Record(row) => Type::Record(strip_row_captures(row)),
        Type::Row(row) => Type::Row(strip_row_captures(row)),
        Type::Forall {
            vars,
            constraints,
            body,
        } => Type::Forall {
            vars: vars.clone(),
            constraints: constraints.iter().map(strip_captures).collect(),
            body: Box::new(strip_captures(body)),
        },
        other => other.clone(),
    }
}

fn strip_row_captures(row: &Row) -> Row {
    Row {
        entries: row
            .entries
            .iter()
            .map(|(elem, ty)| (elem.clone(), strip_captures(ty)))
            .collect(),
        tail: row.tail.as_ref().map(|t| Box::new(strip_captures(t))),
        optional: row.optional.clone(),
        written: row.written.clone(),
    }
}

/// Collects free `Type::Var` names appearing anywhere in `ty`.
pub(super) fn collect_type_vars(ty: &Type, out: &mut BTreeSet<String>) {
    match ty {
        Type::Var(name) => {
            out.insert(name.clone());
        }
        Type::App { head, arg } => {
            collect_type_vars(head, out);
            collect_type_vars(arg, out);
        }
        Type::Fun {
            param,
            effects,
            result,
            ..
        } => {
            collect_type_vars(param, out);
            if let Some(eff) = effects {
                collect_type_vars(&eff.services, out);
                collect_type_vars(&eff.errors, out);
            }
            collect_type_vars(result, out);
        }
        Type::Erased(inner) => collect_type_vars(inner, out),
        Type::Tuple(items) => {
            for item in items {
                collect_type_vars(item, out);
            }
        }
        Type::Record(row) | Type::Row(row) => {
            for (_, t) in &row.entries {
                collect_type_vars(t, out);
            }
            if let Some(tail) = &row.tail {
                collect_type_vars(tail, out);
            }
        }
        Type::Union(a, b) => {
            collect_type_vars(a, out);
            collect_type_vars(b, out);
        }
        Type::Without { row, .. } => collect_type_vars(row, out),
        Type::Index(index) => index.for_each_type(&mut |t| collect_type_vars(t, out)),
        Type::Captured { ty, .. } | Type::Bounded { ty, .. } => collect_type_vars(ty, out),
        Type::Forall {
            vars,
            constraints,
            body,
        } => {
            let mut inner = BTreeSet::new();
            for c in constraints {
                collect_type_vars(c, &mut inner);
            }
            collect_type_vars(body, &mut inner);
            for binder in vars {
                inner.remove(&binder.name);
            }
            out.extend(inner);
        }
        Type::Exists { contract, body, .. } => {
            collect_type_vars(contract, out);
            collect_type_vars(body, out);
        }
        Type::Con { .. } | Type::Symbol(_) | Type::Meta(_) | Type::Skolem(_) | Type::Error => {}
    }
}

/// Returns `Some(specificity)` when `candidate` unifies with `hole_ty` under
/// standard first-order type unification with fresh variable instantiation.
///
/// `specificity`:
/// - `0`: concrete candidate matching cleanly
/// - `1`: polymorphic structured candidate (e.g. `a -> a` for `Int -> b`)
/// - `2`: bare polymorphic type variable (e.g. `forall a. a`)
pub(super) fn candidate_fit(candidate: &Type, hole_ty: &Type, tier: FitTier) -> Option<u8> {
    let clean_cand = clean_hole_type(candidate);
    let clean_hole = clean_hole_type(hole_ty);

    let (cand_constraints, cand_body) = unwrap_forall(&clean_cand);
    let (_, hole_body) = unwrap_forall(&clean_hole);

    // Avoid suggesting bare `forall a. a` wildcards from open imports when the
    // hole expects a concrete or function type.
    let cand_is_bare_var = matches!(cand_body, Type::Var(_));
    let hole_is_bare_var = matches!(hole_body, Type::Var(_));
    if cand_is_bare_var && !hole_is_bare_var && tier == FitTier::OpenImport {
        return None;
    }

    let mut unifier = Unifier::default();
    let mut cand_map = BTreeMap::new();
    let mut hole_map = BTreeMap::new();
    let cand_u = unifier.instantiate(cand_body, &mut cand_map);
    let hole_u = unifier.instantiate(hole_body, &mut hole_map);

    if !unifier.unify(&cand_u, &hole_u) {
        return None;
    }

    // Check basic constraint plausibility (e.g. don't suggest `Numeric a => a -> a`
    // when `a` unified with `String` or a function type).
    for constraint in cand_constraints {
        if !constraint_plausible(&unifier, constraint, &cand_map) {
            return None;
        }
    }

    let specificity = if cand_is_bare_var {
        2
    } else {
        u8::from(!cand_map.is_empty())
    };
    Some(specificity)
}

fn unwrap_forall(ty: &Type) -> (&[Type], &Type) {
    match ty {
        Type::Forall {
            constraints, body, ..
        } => (constraints.as_slice(), body.as_ref()),
        other => (&[], other),
    }
}

fn constraint_plausible(
    unifier: &Unifier,
    constraint: &Type,
    cand_map: &BTreeMap<String, u32>,
) -> bool {
    let (head, args) = constraint.spine();
    let Type::Con { name, .. } = head else {
        return true;
    };
    let Some(first) = args.first() else {
        return true;
    };
    let resolved = match first {
        Type::Var(v) => match cand_map.get(v) {
            Some(&id) => unifier.resolve(&UType::Var(id)),
            None => return true,
        },
        _ => return true,
    };
    match name.as_str() {
        "Numeric" | "Integral" => match &resolved {
            UType::Var(_) | UType::Any => true,
            UType::Con { name, .. } => matches!(name.as_str(), "Int" | "Float"),
            _ => false,
        },
        "Show" | "Eq" | "Ord" => !matches!(resolved, UType::Fun { .. }),
        _ => true,
    }
}

#[derive(Debug, Clone)]
enum UType {
    Var(u32),
    Con {
        module: String,
        name: String,
    },
    Symbol(String),
    App(Box<UType>, Box<UType>),
    Fun {
        param: Box<UType>,
        effectful: bool,
        result: Box<UType>,
    },
    Tuple(Vec<UType>),
    Record {
        fields: BTreeMap<String, UType>,
        tail: Option<Box<UType>>,
    },
    Any,
}

#[derive(Default)]
struct Unifier {
    next: u32,
    bindings: BTreeMap<u32, UType>,
}

impl Unifier {
    fn fresh(&mut self) -> u32 {
        let id = self.next;
        self.next += 1;
        id
    }

    fn instantiate(&mut self, ty: &Type, vars: &mut BTreeMap<String, u32>) -> UType {
        match ty {
            Type::Var(name) => {
                let id = *vars.entry(name.clone()).or_insert_with(|| self.fresh());
                UType::Var(id)
            }
            Type::Con { module, name } => UType::Con {
                module: module.to_string(),
                name: name.to_string(),
            },
            Type::Symbol(s) => UType::Symbol(s.clone()),
            Type::App { head, arg } => UType::App(
                Box::new(self.instantiate(head, vars)),
                Box::new(self.instantiate(arg, vars)),
            ),
            Type::Fun {
                param,
                effects,
                result,
                ..
            } => UType::Fun {
                param: Box::new(self.instantiate(param, vars)),
                effectful: effects.is_some(),
                result: Box::new(self.instantiate(result, vars)),
            },
            Type::Tuple(items) => UType::Tuple(
                items
                    .iter()
                    .map(|item| self.instantiate(item, vars))
                    .collect(),
            ),
            Type::Record(row) => {
                let mut fields = BTreeMap::new();
                for (elem, field_ty) in &row.entries {
                    if let Some(name) = elem.name() {
                        fields.insert(name.to_owned(), self.instantiate(field_ty, vars));
                    }
                }
                let tail = row
                    .tail
                    .as_ref()
                    .map(|t| Box::new(self.instantiate(t, vars)));
                UType::Record { fields, tail }
            }
            Type::Captured { ty, .. } | Type::Bounded { ty, .. } => self.instantiate(ty, vars),
            Type::Forall { body, .. } => self.instantiate(body, vars),
            Type::Row(_)
            | Type::Erased(_)
            | Type::Union(_, _)
            | Type::Without { .. }
            | Type::Exists { .. }
            | Type::Index(_)
            | Type::Meta(_)
            | Type::Skolem(_)
            | Type::Error => UType::Any,
        }
    }

    fn resolve(&self, ty: &UType) -> UType {
        match ty {
            UType::Var(id) => match self.bindings.get(id) {
                Some(bound) => self.resolve(bound),
                None => UType::Var(*id),
            },
            other => other.clone(),
        }
    }

    fn occurs(&self, target: u32, ty: &UType) -> bool {
        match self.resolve(ty) {
            UType::Var(id) => id == target,
            UType::App(h, a) => self.occurs(target, &h) || self.occurs(target, &a),
            UType::Fun { param, result, .. } => {
                self.occurs(target, &param) || self.occurs(target, &result)
            }
            UType::Tuple(items) => items.iter().any(|t| self.occurs(target, t)),
            UType::Record { fields, tail } => {
                fields.values().any(|t| self.occurs(target, t))
                    || tail.as_deref().is_some_and(|t| self.occurs(target, t))
            }
            UType::Con { .. } | UType::Symbol(_) | UType::Any => false,
        }
    }

    /// Unifies candidate type `cand` against expected hole type `hole`.
    fn unify(&mut self, cand: &UType, hole: &UType) -> bool {
        let a = self.resolve(cand);
        let b = self.resolve(hole);
        match (a, b) {
            (UType::Any, _) | (_, UType::Any) => true,
            (UType::Var(x), UType::Var(y)) if x == y => true,
            (UType::Var(x), other) => {
                if self.occurs(x, &other) {
                    return false;
                }
                self.bindings.insert(x, other);
                true
            }
            (other, UType::Var(y)) => {
                if self.occurs(y, &other) {
                    return false;
                }
                self.bindings.insert(y, other);
                true
            }
            (
                UType::Con {
                    module: m1,
                    name: n1,
                },
                UType::Con {
                    module: m2,
                    name: n2,
                },
            ) => n1 == n2 && (m1 == m2 || m1.is_empty() || m2.is_empty()),
            (UType::Symbol(s1), UType::Symbol(s2)) => s1 == s2,
            (UType::App(h1, a1), UType::App(h2, a2)) => {
                self.unify(&h1, &h2) && self.unify(&a1, &a2)
            }
            (
                UType::Fun {
                    param: p1,
                    effectful: eff1,
                    result: r1,
                },
                UType::Fun {
                    param: p2,
                    effectful: eff2,
                    result: r2,
                },
            ) => {
                // Pure functions lift into effectful positions, but effectful
                // functions do not fit strictly pure positions.
                if eff1 && !eff2 {
                    return false;
                }
                self.unify(&p1, &p2) && self.unify(&r1, &r2)
            }
            (UType::Tuple(xs), UType::Tuple(ys)) => {
                xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| self.unify(x, y))
            }
            (
                UType::Record {
                    fields: f1,
                    tail: t1,
                },
                UType::Record {
                    fields: f2,
                    tail: t2,
                },
            ) => self.unify_records(&f1, t1.as_deref(), &f2, t2.as_deref()),
            _ => false,
        }
    }

    fn unify_records(
        &mut self,
        f1: &BTreeMap<String, UType>,
        t1: Option<&UType>,
        f2: &BTreeMap<String, UType>,
        t2: Option<&UType>,
    ) -> bool {
        for (name, ty1) in f1 {
            if let Some(ty2) = f2.get(name) {
                if !self.unify(ty1, ty2) {
                    return false;
                }
            } else if t2.is_none() {
                return false;
            }
        }
        for name in f2.keys() {
            if !f1.contains_key(name) && t1.is_none() {
                return false;
            }
        }
        true
    }
}

/// Returns `true` for internal/placeholder `Prelude` bindings that are unhelpful
/// as hole suggestions (such as `todo`).
pub(super) fn is_excluded_prelude_fit(name: &str, ty: &Type) -> bool {
    if matches!(name, "todo" | "echo" | "undefined" | "panic") {
        return true;
    }
    let clean = clean_hole_type(ty);
    let (head, _) = clean.spine();
    head.is_lang(Lang::CallSite)
}
