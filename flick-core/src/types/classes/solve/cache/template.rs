//! Canonical solver context summaries, alpha-renamed keys, and hygienic
//! dictionary templates for [`super::ScopedCache`].

use std::cell::OnceCell;
use std::collections::HashSet;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use super::super::{ClosedGivens, EvidenceTrust, QuantStep};
use super::remap::remap_skolems;
use super::walk::{hash_value, intern_leaf, is_quant_param_name};
use super::{MAX_CACHED_DICT_NODES, MAX_CONTEXT_NODES};
use crate::types::classes::{Dict, split};
use crate::types::ty::Type;

/// positional slots into [`ContextSummary::leaves`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(in crate::types::classes::solve) enum TemplateDict {
    Leaf(usize),
    /// Dictionary parameter bound by an enclosing `Dict::Lambda`.
    BoundParam(String),
    /// `$qN` assumption parameter inherited from an enclosing quantified goal
    /// or instance superclass check; kept literal for hygiene.
    LiteralGiven(String),
    Super {
        dict: Box<TemplateDict>,
        class: String,
    },
    Instance {
        module: String,
        name: String,
        args: Vec<TemplateDict>,
    },
    Structural {
        class: String,
        fields: Vec<TemplateDict>,
    },
    Lambda {
        params: Vec<String>,
        body: Box<TemplateDict>,
    },
    Apply {
        func: Box<TemplateDict>,
        args: Vec<TemplateDict>,
    },
}

impl TemplateDict {
    /// Abstracts a dictionary appearing in `ClosedGivens`, registering each
    /// non-`$q` evidence leaf in `leaves` and recording `$q*` names for hygiene.
    fn from_context_dict(
        dict: &Dict,
        leaves: &mut Vec<Dict>,
        q_names: &mut Vec<String>,
        bound: &mut Vec<String>,
    ) -> Option<Self> {
        match dict {
            Dict::Given(name) => {
                if bound.iter().any(|p| p == name) {
                    return Some(Self::BoundParam(name.clone()));
                }
                if is_quant_param_name(name) {
                    if !q_names.iter().any(|n| n == name) {
                        q_names.push(name.clone());
                    }
                    return Some(Self::LiteralGiven(name.clone()));
                }
                Some(Self::Leaf(intern_leaf(leaves, dict)))
            }
            Dict::Field(_) | Dict::Value { .. } | Dict::Opened { .. } => {
                Some(Self::Leaf(intern_leaf(leaves, dict)))
            }
            Dict::Super { dict, class } => Some(Self::Super {
                dict: Box::new(Self::from_context_dict(dict, leaves, q_names, bound)?),
                class: class.clone(),
            }),
            Dict::Instance { module, name, args } => {
                let mut out = Vec::with_capacity(args.len());
                for arg in args {
                    out.push(Self::from_context_dict(arg, leaves, q_names, bound)?);
                }
                Some(Self::Instance {
                    module: module.clone(),
                    name: name.clone(),
                    args: out,
                })
            }
            Dict::Structural { class, fields } => {
                let mut out = Vec::with_capacity(fields.len());
                for field in fields {
                    out.push(Self::from_context_dict(field, leaves, q_names, bound)?);
                }
                Some(Self::Structural {
                    class: class.clone(),
                    fields: out,
                })
            }
            Dict::Lambda { params, body } => {
                let mark = bound.len();
                for p in params {
                    if is_quant_param_name(p) && !q_names.iter().any(|n| n == p) {
                        q_names.push(p.clone());
                    }
                    bound.push(p.clone());
                }
                let body = Self::from_context_dict(body, leaves, q_names, bound);
                bound.truncate(mark);
                Some(Self::Lambda {
                    params: params.clone(),
                    body: Box::new(body?),
                })
            }
            Dict::Apply { func, args } => {
                let func = Box::new(Self::from_context_dict(func, leaves, q_names, bound)?);
                let mut out = Vec::with_capacity(args.len());
                for arg in args {
                    out.push(Self::from_context_dict(arg, leaves, q_names, bound)?);
                }
                Some(Self::Apply { func, args: out })
            }
            Dict::Primitive { .. } | Dict::Site { .. } | Dict::Error => None,
        }
    }

    /// Abstracts a solved dictionary against an already-known leaf table.
    /// Returns `None` if `dict` contains `Primitive`, `Site`, `Error`, exceeds
    /// the node cap, or references any leaf absent from `leaves`/`q_names`.
    pub(super) fn abstract_result(
        dict: &Dict,
        leaves: &[Dict],
        q_names: &[String],
    ) -> Option<Self> {
        let mut budget = MAX_CACHED_DICT_NODES;
        let mut bound = Vec::new();
        Self::abstract_result_inner(dict, leaves, q_names, &mut bound, &mut budget)
    }

    fn abstract_result_inner(
        dict: &Dict,
        leaves: &[Dict],
        q_names: &[String],
        bound: &mut Vec<String>,
        budget: &mut usize,
    ) -> Option<Self> {
        *budget = budget.checked_sub(1)?;
        match dict {
            Dict::Given(name) => {
                if bound.iter().any(|p| p == name) {
                    return Some(Self::BoundParam(name.clone()));
                }
                if is_quant_param_name(name) {
                    return q_names
                        .iter()
                        .any(|n| n == name)
                        .then(|| Self::LiteralGiven(name.clone()));
                }
                leaves.iter().position(|l| l == dict).map(Self::Leaf)
            }
            Dict::Field(_) | Dict::Value { .. } | Dict::Opened { .. } => {
                leaves.iter().position(|l| l == dict).map(Self::Leaf)
            }
            Dict::Super { dict, class } => Some(Self::Super {
                dict: Box::new(Self::abstract_result_inner(
                    dict, leaves, q_names, bound, budget,
                )?),
                class: class.clone(),
            }),
            Dict::Instance { module, name, args } => {
                let mut out = Vec::with_capacity(args.len());
                for arg in args {
                    out.push(Self::abstract_result_inner(
                        arg, leaves, q_names, bound, budget,
                    )?);
                }
                Some(Self::Instance {
                    module: module.clone(),
                    name: name.clone(),
                    args: out,
                })
            }
            Dict::Structural { class, fields } => {
                let mut out = Vec::with_capacity(fields.len());
                for field in fields {
                    out.push(Self::abstract_result_inner(
                        field, leaves, q_names, bound, budget,
                    )?);
                }
                Some(Self::Structural {
                    class: class.clone(),
                    fields: out,
                })
            }
            Dict::Lambda { params, body } => {
                let mark = bound.len();
                bound.extend(params.iter().cloned());
                let body = Self::abstract_result_inner(body, leaves, q_names, bound, budget);
                bound.truncate(mark);
                Some(Self::Lambda {
                    params: params.clone(),
                    body: Box::new(body?),
                })
            }
            Dict::Apply { func, args } => {
                let func = Box::new(Self::abstract_result_inner(
                    func, leaves, q_names, bound, budget,
                )?);
                let mut out = Vec::with_capacity(args.len());
                for arg in args {
                    out.push(Self::abstract_result_inner(
                        arg, leaves, q_names, bound, budget,
                    )?);
                }
                Some(Self::Apply { func, args: out })
            }
            Dict::Primitive { .. } | Dict::Site { .. } | Dict::Error => None,
        }
    }

    /// Rebinds every `Leaf(idx)` slot to the querying scope's `leaves[idx]`.
    pub(super) fn instantiate(&self, leaves: &[Dict]) -> Dict {
        match self {
            Self::Leaf(idx) => leaves[*idx].clone(),
            Self::BoundParam(name) | Self::LiteralGiven(name) => Dict::Given(name.clone()),
            Self::Super { dict, class } => Dict::Super {
                dict: Box::new(dict.instantiate(leaves)),
                class: class.clone(),
            },
            Self::Instance { module, name, args } => Dict::Instance {
                module: module.clone(),
                name: name.clone(),
                args: args.iter().map(|a| a.instantiate(leaves)).collect(),
            },
            Self::Structural { class, fields } => Dict::Structural {
                class: class.clone(),
                fields: fields.iter().map(|f| f.instantiate(leaves)).collect(),
            },
            Self::Lambda { params, body } => Dict::Lambda {
                params: params.clone(),
                body: Box::new(body.instantiate(leaves)),
            },
            Self::Apply { func, args } => Dict::Apply {
                func: Box::new(func.instantiate(leaves)),
                args: args.iter().map(|a| a.instantiate(leaves)).collect(),
            },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct CanonQuant {
    obligation: Type,
    steps: Vec<QuantStep>,
    premise_perm: Vec<usize>,
    trust: EvidenceTrust,
    base: TemplateDict,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) struct CanonicalContextData {
    atomic: Vec<(Type, TemplateDict)>,
    quant: Vec<CanonQuant>,
    q_given_names: Vec<String>,
}

/// Precomputed canonical summary attached lazily to a [`ClosedGivens`].
#[derive(Debug)]
pub(in crate::types::classes::solve) struct ContextSummary {
    pub(super) alpha: Rc<CanonicalContextData>,
    pub(super) alpha_hash: u64,
    pub(super) skolems: Vec<u32>,
    leaves: Vec<Dict>,
    q_given_names: Vec<String>,
    atomic_classes: HashSet<(String, String)>,
    quant_classes: HashSet<(String, String)>,
    exact: OnceCell<(u64, Rc<CanonicalContextData>)>,
}

impl ContextSummary {
    pub(in crate::types::classes::solve) fn build(givens: &ClosedGivens) -> Option<Rc<Self>> {
        let mut budget = MAX_CONTEXT_NODES;
        let mut skolems = Vec::new();
        let mut leaves = Vec::new();
        let mut q_names = Vec::new();
        let mut bound = Vec::new();
        let mut atomic = Vec::with_capacity(givens.atomic.len());
        let mut atomic_classes = HashSet::new();
        for (ty, dict) in &givens.atomic {
            if let Some(((m, n), _)) = split(ty) {
                atomic_classes.insert((m.to_owned(), n.to_owned()));
            }
            let canon_ty = remap_skolems(ty, &mut skolems, &mut budget)?;
            let tmpl =
                TemplateDict::from_context_dict(dict, &mut leaves, &mut q_names, &mut bound)?;
            atomic.push((canon_ty, tmpl));
        }
        let mut quant = Vec::with_capacity(givens.quant.len());
        let mut quant_classes = HashSet::new();
        for q in &givens.quant {
            if let Some(((m, n), _)) = split(&q.head) {
                quant_classes.insert((m.to_owned(), n.to_owned()));
            }
            let canon_ty = remap_skolems(&q.obligation.0, &mut skolems, &mut budget)?;
            let base =
                TemplateDict::from_context_dict(&q.base, &mut leaves, &mut q_names, &mut bound)?;
            quant.push(CanonQuant {
                obligation: canon_ty,
                steps: q.steps.clone(),
                premise_perm: q.premise_perm.clone(),
                trust: q.trust,
                base,
            });
        }
        q_names.sort();
        q_names.dedup();
        let data = CanonicalContextData {
            atomic,
            quant,
            q_given_names: q_names.clone(),
        };
        let alpha_hash = hash_value(&data);
        Some(Rc::new(Self {
            alpha: Rc::new(data),
            alpha_hash,
            skolems,
            leaves,
            q_given_names: q_names,
            atomic_classes,
            quant_classes,
            exact: OnceCell::new(),
        }))
    }

    /// True if any atomic or quantified given in scope has a head class in
    /// `classes_used`.
    pub(super) fn touches_any_class(&self, classes_used: &[(String, String)]) -> bool {
        classes_used
            .iter()
            .any(|c| self.atomic_classes.contains(c) || self.quant_classes.contains(c))
    }

    /// Lazily constructs a non-alpha-renamed context key for scopes with
    /// active GADT type equalities (`self.store.equalities` non-empty).
    pub(super) fn exact_context(&self, givens: &ClosedGivens) -> (u64, Rc<CanonicalContextData>) {
        let (hash, data) = self.exact.get_or_init(|| {
            let mut leaves = self.leaves.clone();
            let mut q_names = self.q_given_names.clone();
            let mut bound = Vec::new();
            let atomic = givens
                .atomic
                .iter()
                .map(|(ty, dict)| {
                    let tmpl = TemplateDict::from_context_dict(
                        dict,
                        &mut leaves,
                        &mut q_names,
                        &mut bound,
                    )
                    .expect("validated context summary dict");
                    (ty.clone(), tmpl)
                })
                .collect();
            let quant = givens
                .quant
                .iter()
                .map(|q| {
                    let base = TemplateDict::from_context_dict(
                        &q.base,
                        &mut leaves,
                        &mut q_names,
                        &mut bound,
                    )
                    .expect("validated context summary quant base");
                    CanonQuant {
                        obligation: q.obligation.0.clone(),
                        steps: q.steps.clone(),
                        premise_perm: q.premise_perm.clone(),
                        trust: q.trust,
                        base,
                    }
                })
                .collect();
            let data = CanonicalContextData {
                atomic,
                quant,
                q_given_names: self.q_given_names.clone(),
            };
            let h = hash_value(&data);
            (h, Rc::new(data))
        });
        (*hash, Rc::clone(data))
    }
}

#[derive(Debug, Clone)]
pub(super) struct ScopedKey {
    pub(super) context_hash: u64,
    pub(super) goal: Type,
    pub(super) excluding: Option<(String, String)>,
    pub(super) equalities: Vec<(u32, Type, Option<u32>)>,
    pub(super) store_level: u32,
    pub(super) skolem_excess_levels: Vec<u32>,
    pub(super) context: Rc<CanonicalContextData>,
}

impl PartialEq for ScopedKey {
    fn eq(&self, other: &Self) -> bool {
        self.context_hash == other.context_hash
            && self.store_level == other.store_level
            && self.excluding == other.excluding
            && self.skolem_excess_levels == other.skolem_excess_levels
            && self.goal == other.goal
            && self.equalities == other.equalities
            && (Rc::ptr_eq(&self.context, &other.context) || *self.context == *other.context)
    }
}

impl Eq for ScopedKey {}

impl Hash for ScopedKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.context_hash.hash(state);
        self.goal.hash(state);
        self.excluding.hash(state);
        self.equalities.hash(state);
        self.store_level.hash(state);
        self.skolem_excess_levels.hash(state);
    }
}

/// Prepared probe key plus the querying scope's leaf table for hygienic
/// rebinding on hit or template abstraction on insert.
pub(super) struct ScopedProbe {
    pub key: ScopedKey,
    pub summary: Rc<ContextSummary>,
}

impl ScopedProbe {
    pub(super) fn leaves(&self) -> &[Dict] {
        &self.summary.leaves
    }

    pub(super) fn q_given_names(&self) -> &[String] {
        &self.summary.q_given_names
    }
}
