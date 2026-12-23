//! Structural type-unification and polarity-aware subsumption for `:search`.

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::types::Type;
use crate::types::lang::{self, Lang};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Polarity {
    /// Candidate must be `<=` query (`cand <: query`).
    Covariant,
    /// Query must be `<=` candidate (`query <: cand`).
    Contravariant,
}

impl Polarity {
    pub(super) fn flip(self) -> Self {
        match self {
            Polarity::Covariant => Polarity::Contravariant,
            Polarity::Contravariant => Polarity::Covariant,
        }
    }
}

/// Internal term representation distinguishing candidate variables (flexible)
/// from query variables (rigid) and query `_` holes (flexible).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum MType {
    CandVar(String),
    QueryRigid(String),
    QueryWild(String),
    Con {
        module: String,
        name: String,
    },
    Symbol(String),
    App(Box<MType>, Box<MType>),
    Fun {
        param: Box<MType>,
        effects: Option<Box<(MType, MType)>>,
        result: Box<MType>,
    },
    Tuple(Vec<MType>),
    Record {
        fields: HashMap<String, MType>,
        tail: Option<Box<MType>>,
    },
    Row(MRow),
    Captured {
        ty: Box<MType>,
        captures: Box<MType>,
    },
    Any,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct MRow {
    pub entries: Vec<(RowKey, MType)>,
    pub tails: Vec<MType>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum RowKey {
    Named { module: String, name: String },
    Var(String),
}

impl RowKey {
    pub(super) fn from_named(raw: &str) -> Self {
        match raw.rsplit_once('.') {
            Some((m, n)) => RowKey::Named {
                module: m.to_owned(),
                name: n.to_owned(),
            },
            None => RowKey::Named {
                module: String::new(),
                name: raw.to_owned(),
            },
        }
    }

    pub(super) fn matches(&self, other: &RowKey) -> bool {
        match (self, other) {
            (
                RowKey::Named {
                    module: m1,
                    name: n1,
                },
                RowKey::Named {
                    module: m2,
                    name: n2,
                },
            ) => n1 == n2 && (m1 == m2 || m1.is_empty() || m2.is_empty()),
            (RowKey::Var(a), RowKey::Var(b)) => a == b,
            _ => false,
        }
    }
}

#[derive(Clone)]
pub(super) struct Matcher {
    pub(super) query_wildcards: BTreeSet<String>,
    pub(super) cand_bindings: HashMap<String, MType>,
    pub(super) wild_bindings: HashMap<String, MType>,
    pub(super) capture_only_vars: HashSet<String>,
    pub(super) value_vars: HashSet<String>,
    pub(super) subsumption_steps: u16,
}

impl Matcher {
    pub(super) fn new(query_wildcards: &BTreeSet<String>) -> Self {
        Self {
            query_wildcards: query_wildcards.clone(),
            cand_bindings: HashMap::new(),
            wild_bindings: HashMap::new(),
            capture_only_vars: HashSet::new(),
            value_vars: HashSet::new(),
            subsumption_steps: 0,
        }
    }

    pub(super) fn lower_cand(&mut self, ty: &Type, in_capture: bool) -> MType {
        match ty {
            Type::Var(v) => {
                if in_capture {
                    self.capture_only_vars.insert(v.clone());
                } else {
                    self.value_vars.insert(v.clone());
                }
                MType::CandVar(v.clone())
            }
            Type::Con { module, name } => MType::Con {
                module: module.to_string(),
                name: name.to_string(),
            },
            Type::Symbol(s) => MType::Symbol(s.clone()),
            Type::App { head, arg } => MType::App(
                Box::new(self.lower_cand(head, in_capture)),
                Box::new(self.lower_cand(arg, in_capture)),
            ),
            Type::Fun {
                param,
                effects,
                result,
                ..
            } => MType::Fun {
                param: Box::new(self.lower_cand(param, false)),
                effects: effects.as_ref().map(|e| {
                    Box::new((
                        self.lower_cand(&e.services, false),
                        self.lower_cand(&e.errors, false),
                    ))
                }),
                result: Box::new(self.lower_cand(result, false)),
            },
            Type::Tuple(items) => {
                MType::Tuple(items.iter().map(|t| self.lower_cand(t, false)).collect())
            }
            Type::Record(row) => {
                let mut fields = HashMap::new();
                for (elem, field_ty) in &row.entries {
                    if let Some(name) = elem.name() {
                        fields.insert(name.to_owned(), self.lower_cand(field_ty, false));
                    }
                }
                let tail = row
                    .tail
                    .as_ref()
                    .map(|t| Box::new(self.lower_cand(t, false)));
                MType::Record { fields, tail }
            }
            Type::Row(_) | Type::Union(_, _) | Type::Without { .. } => {
                MType::Row(self.flatten_cand_row(ty, in_capture))
            }
            Type::Captured { ty, captures, .. } | Type::Bounded { ty, captures } => {
                MType::Captured {
                    ty: Box::new(self.lower_cand(ty, false)),
                    captures: Box::new(self.lower_cand(captures, true)),
                }
            }
            Type::Forall { body, .. } => self.lower_cand(body, in_capture),
            Type::Erased(inner) => self.lower_cand(inner, false),
            Type::Exists { .. }
            | Type::Index(_)
            | Type::Meta(_)
            | Type::Skolem(_)
            | Type::Error => MType::Any,
        }
    }

    pub(super) fn lower_query(&self, ty: &Type) -> MType {
        match ty {
            Type::Var(v) => {
                if self.query_wildcards.contains(v) {
                    MType::QueryWild(v.clone())
                } else {
                    MType::QueryRigid(v.clone())
                }
            }
            Type::Con { module, name } => MType::Con {
                module: module.to_string(),
                name: name.to_string(),
            },
            Type::Symbol(s) => MType::Symbol(s.clone()),
            Type::App { head, arg } => MType::App(
                Box::new(self.lower_query(head)),
                Box::new(self.lower_query(arg)),
            ),
            Type::Fun {
                param,
                effects,
                result,
                ..
            } => MType::Fun {
                param: Box::new(self.lower_query(param)),
                effects: effects.as_ref().map(|e| {
                    Box::new((self.lower_query(&e.services), self.lower_query(&e.errors)))
                }),
                result: Box::new(self.lower_query(result)),
            },
            Type::Tuple(items) => MType::Tuple(items.iter().map(|t| self.lower_query(t)).collect()),
            Type::Record(row) => {
                let mut fields = HashMap::new();
                for (elem, field_ty) in &row.entries {
                    if let Some(name) = elem.name() {
                        fields.insert(name.to_owned(), self.lower_query(field_ty));
                    }
                }
                let tail = row.tail.as_ref().map(|t| Box::new(self.lower_query(t)));
                MType::Record { fields, tail }
            }
            Type::Row(_) | Type::Union(_, _) | Type::Without { .. } => {
                MType::Row(self.flatten_query_row(ty))
            }
            Type::Captured { ty, captures, .. } | Type::Bounded { ty, captures } => {
                MType::Captured {
                    ty: Box::new(self.lower_query(ty)),
                    captures: Box::new(self.lower_query(captures)),
                }
            }
            Type::Forall { body, .. } => self.lower_query(body),
            Type::Erased(inner) => self.lower_query(inner),
            Type::Exists { .. }
            | Type::Index(_)
            | Type::Meta(_)
            | Type::Skolem(_)
            | Type::Error => MType::Any,
        }
    }

    pub(super) fn resolve(&self, ty: &MType) -> MType {
        match ty {
            MType::CandVar(v) => match self.cand_bindings.get(v) {
                Some(bound) => self.resolve(bound),
                None => MType::CandVar(v.clone()),
            },
            MType::QueryWild(v) => match self.wild_bindings.get(v) {
                Some(bound) => self.resolve(bound),
                None => MType::QueryWild(v.clone()),
            },
            other => other.clone(),
        }
    }

    pub(super) fn resolve_deep(&self, ty: &MType) -> MType {
        match self.resolve(ty) {
            MType::App(h, a) => MType::App(
                Box::new(self.resolve_deep(&h)),
                Box::new(self.resolve_deep(&a)),
            ),
            MType::Fun {
                param,
                effects,
                result,
            } => MType::Fun {
                param: Box::new(self.resolve_deep(&param)),
                effects: effects
                    .map(|e| Box::new((self.resolve_deep(&e.0), self.resolve_deep(&e.1)))),
                result: Box::new(self.resolve_deep(&result)),
            },
            MType::Tuple(items) => {
                MType::Tuple(items.iter().map(|t| self.resolve_deep(t)).collect())
            }
            MType::Record { fields, tail } => MType::Record {
                fields: fields
                    .into_iter()
                    .map(|(k, v)| (k, self.resolve_deep(&v)))
                    .collect(),
                tail: tail.map(|t| Box::new(self.resolve_deep(&t))),
            },
            MType::Captured { ty, captures } => MType::Captured {
                ty: Box::new(self.resolve_deep(&ty)),
                captures: Box::new(self.resolve_deep(&captures)),
            },
            other => other,
        }
    }

    fn occurs_cand(&self, name: &str, ty: &MType) -> bool {
        match self.resolve(ty) {
            MType::CandVar(v) => v == name,
            MType::App(h, a) => self.occurs_cand(name, &h) || self.occurs_cand(name, &a),
            MType::Fun {
                param,
                effects,
                result,
            } => {
                self.occurs_cand(name, &param)
                    || self.occurs_cand(name, &result)
                    || effects.as_ref().is_some_and(|e| {
                        self.occurs_cand(name, &e.0) || self.occurs_cand(name, &e.1)
                    })
            }
            MType::Tuple(items) => items.iter().any(|t| self.occurs_cand(name, t)),
            MType::Record { fields, tail } => {
                fields.values().any(|t| self.occurs_cand(name, t))
                    || tail.as_deref().is_some_and(|t| self.occurs_cand(name, t))
            }
            MType::Captured { ty, captures } => {
                self.occurs_cand(name, &ty) || self.occurs_cand(name, &captures)
            }
            MType::Row(row) => {
                row.entries.iter().any(|(_, t)| self.occurs_cand(name, t))
                    || row.tails.iter().any(|t| self.occurs_cand(name, t))
            }
            MType::QueryRigid(_)
            | MType::QueryWild(_)
            | MType::Con { .. }
            | MType::Symbol(_)
            | MType::Any => false,
        }
    }

    pub(super) fn subsume(&mut self, cand: &Type, query: &Type, polarity: Polarity) -> bool {
        let c = self.lower_cand(cand, false);
        let q = self.lower_query(query);
        self.subsume_m(&c, &q, polarity)
    }

    pub(super) fn subsume_row(
        &mut self,
        cand_row: &Type,
        query_row: &Type,
        polarity: Polarity,
        is_capture: bool,
    ) -> bool {
        let c = MType::Row(self.flatten_cand_row(cand_row, is_capture));
        let q = MType::Row(self.flatten_query_row(query_row));
        self.subsume_m_row(&c, &q, polarity, is_capture)
    }

    pub(super) fn subsume_m(&mut self, cand: &MType, query: &MType, polarity: Polarity) -> bool {
        let c = self.resolve(cand);
        let q = self.resolve(query);

        if let Some(res) = self.subsume_special(&c, &q, polarity) {
            return res;
        }

        match (c, q) {
            (MType::Any, _) | (_, MType::Any) => true,
            (MType::CandVar(a), MType::CandVar(b)) if a == b => true,
            (MType::QueryRigid(a), MType::QueryRigid(b)) => a == b,
            (MType::QueryWild(w), other) | (other, MType::QueryWild(w)) => {
                self.wild_bindings.insert(w, other);
                true
            }
            (MType::CandVar(v), other) => {
                if self.occurs_cand(&v, &other) {
                    return false;
                }
                self.cand_bindings.insert(v, other);
                true
            }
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
            (MType::Symbol(s1), MType::Symbol(s2)) => s1 == s2,
            (MType::App(h1, a1), MType::App(h2, a2)) => {
                self.subsume_m(&h1, &h2, polarity) && self.subsume_m(&a1, &a2, polarity)
            }
            (
                MType::Fun {
                    param: p1,
                    effects: e1,
                    result: r1,
                },
                MType::Fun {
                    param: p2,
                    effects: e2,
                    result: r2,
                },
            ) => self.subsume_fun(&p1, e1.as_deref(), &r1, &p2, e2.as_deref(), &r2, polarity),
            (MType::Tuple(xs), MType::Tuple(ys)) => {
                xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys.iter())
                        .all(|(x, y)| self.subsume_m(x, y, polarity))
            }
            (
                MType::Record {
                    fields: f1,
                    tail: t1,
                },
                MType::Record {
                    fields: f2,
                    tail: t2,
                },
            ) => self.subsume_records(&f1, t1.as_deref(), &f2, t2.as_deref(), polarity),
            (c @ MType::Row(_), q @ MType::Row(_)) => self.subsume_m_row(&c, &q, polarity, false),
            _ => false,
        }
    }

    fn subsume_records(
        &mut self,
        f1: &HashMap<String, MType>,
        t1: Option<&MType>,
        f2: &HashMap<String, MType>,
        t2: Option<&MType>,
        polarity: Polarity,
    ) -> bool {
        let mut extra_in_q = HashMap::new();
        for (k, v2) in f2 {
            if let Some(v1) = f1.get(k) {
                if !self.subsume_m(v1, v2, polarity) {
                    return false;
                }
            } else if t1.is_some() {
                extra_in_q.insert(k.clone(), v2.clone());
            } else {
                return false;
            }
        }
        for k in f1.keys() {
            if !f2.contains_key(k) && t2.is_none() {
                return false;
            }
        }
        if let Some(MType::CandVar(v)) = t1.map(|t| self.resolve(t))
            && (!extra_in_q.is_empty() || t2.is_some())
        {
            self.cand_bindings.insert(
                v,
                MType::Record {
                    fields: extra_in_q,
                    tail: t2.cloned().map(Box::new),
                },
            );
        }
        true
    }
}

pub(super) fn split_captured(ty: &MType) -> (&MType, Option<&MType>) {
    match ty {
        MType::Captured { ty, captures } => (ty.as_ref(), Some(captures.as_ref())),
        other => (other, None),
    }
}

pub(super) fn extract_three_arg_lang(ty: &MType, item: Lang) -> Option<(&MType, &MType, &MType)> {
    let mut args = Vec::new();
    let mut head = ty;
    while let MType::App(h, a) = head {
        args.push(a.as_ref());
        head = h.as_ref();
    }
    args.reverse();
    let MType::Con { module, name } = head else {
        return None;
    };
    let expected = lang::item(item);
    let name_ok = *name == expected.name && (module.is_empty() || *module == expected.module);
    if name_ok && args.len() == 3 {
        Some((args[0], args[1], args[2]))
    } else {
        None
    }
}
