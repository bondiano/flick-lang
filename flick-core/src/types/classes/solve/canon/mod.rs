//! Capture-avoiding alpha-normalization, canonical premise ordering, hygienic
//! nested-binder freshening, and obligation-vs-evidence separation for
//! quantified superclass rules.

mod order;
#[cfg(test)]
mod tests;
mod vars;

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};

use super::QuantStep;
use crate::types::classes::Dict;
use crate::types::kinds::Kind;
use crate::types::ty::{Binder, Ownership, Type};
use order::{cmp_kind, cmp_ownership, cmp_type};
pub(super) use vars::rename_quant_type;
use vars::{
    alloc_canon, collect_all_var_names, collect_free_vars, discover_bound_vars, normalize_type_body,
};

/// Capture-avoiding alpha-normalized logical obligation of a quantified
/// superclass rule (`forall ᾱ. P̄ => H`) with canonically ordered premises.
///
/// Strictly separated from [`QuantEvidenceKey`]: two rules sharing a
/// [`QuantObligation`] express the same logical entailment schema, but may be
/// backed by distinct executable dictionary paths or explicit dynamic
/// dictionaries.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct QuantObligation(pub Type);

/// Coherence trust classification of a quantified superclass dictionary source.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum EvidenceTrust {
    /// Derived solely from compiler-checked coherent class/instance/given
    /// evidence governed by K1'/K7 coherence (`QCoherent`).
    Coherent,
    /// Depends on an explicit first-class dictionary (`Dict::Value` or
    /// `Dict::Opened`) outside global K1'/K7 coherence, or on one a matched
    /// value holds (`Dict::Field`), built where this scope cannot see.
    Explicit,
}

/// Executable evidence identity of a quantified superclass entry, capturing its
/// concrete dictionary base, superclass/application steps, and ABI premise
/// permutation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct QuantEvidenceKey<'a> {
    pub base: &'a Dict,
    pub steps: &'a [QuantStep],
    pub premise_perm: &'a [usize],
}

/// Result of canonicalizing a quantified rule `forall vars. premises => head`.
#[derive(Debug, Clone)]
pub(super) struct CanonicalQuant {
    pub obligation: QuantObligation,
    /// Maps canonical premise slot `i` -> original written premise index.
    pub canon_to_orig: Vec<usize>,
    /// Inverse map: original written premise index `j` -> canonical slot.
    pub orig_to_canon: Vec<usize>,
}

/// Classifies whether `dict` depends on any explicit first-class dictionary
/// (`Dict::Value` or `Dict::Opened`) or on one a matched value holds.
pub(super) fn evidence_trust(dict: &Dict) -> EvidenceTrust {
    match dict {
        Dict::Value { .. } | Dict::Opened { .. } | Dict::Field(_) => EvidenceTrust::Explicit,
        Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => evidence_trust(dict),
        Dict::Apply { func, args } => {
            if evidence_trust(func) == EvidenceTrust::Explicit
                || args
                    .iter()
                    .any(|a| evidence_trust(a) == EvidenceTrust::Explicit)
            {
                EvidenceTrust::Explicit
            } else {
                EvidenceTrust::Coherent
            }
        }
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            if args
                .iter()
                .any(|a| evidence_trust(a) == EvidenceTrust::Explicit)
            {
                EvidenceTrust::Explicit
            } else {
                EvidenceTrust::Coherent
            }
        }
        Dict::Given(_) | Dict::Primitive { .. } | Dict::Site { .. } | Dict::Error => {
            EvidenceTrust::Coherent
        }
    }
}

/// Whether `dict` depends on a dictionary a matched value holds.
pub(in crate::types::classes) fn is_held(dict: &Dict) -> bool {
    match dict {
        Dict::Field(_) => true,
        Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => is_held(dict),
        Dict::Apply { func, args } => is_held(func) || args.iter().any(is_held),
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            args.iter().any(is_held)
        }
        Dict::Given(_)
        | Dict::Value { .. }
        | Dict::Opened { .. }
        | Dict::Primitive { .. }
        | Dict::Site { .. }
        | Dict::Error => false,
    }
}

/// True when a quantified given comes directly from a quantified assumption
/// without any superclass projection (`Dict::Super` or `QuantStep::Super`).
pub(super) fn is_direct_quant_evidence(base: &Dict, steps: &[QuantStep]) -> bool {
    fn has_super(dict: &Dict) -> bool {
        match dict {
            Dict::Super { .. } => true,
            Dict::Lambda { body, .. } => has_super(body),
            Dict::Apply { func, args } => has_super(func) || args.iter().any(has_super),
            Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
                args.iter().any(has_super)
            }
            Dict::Given(_)
            | Dict::Value { .. }
            | Dict::Opened { .. }
            | Dict::Field(_)
            | Dict::Primitive { .. }
            | Dict::Site { .. }
            | Dict::Error => false,
        }
    }

    !steps.iter().any(|s| matches!(s, QuantStep::Super(_))) && !has_super(base)
}

/// Hygienically renames `inner_vars` apart from `outer_vars`, all variable
/// names occurring in `outer_premises`/`outer_head`, and all variable names
/// occurring in `inner_premises`/`inner_head`, preventing accidental capture.
pub(super) fn freshen_quant_vars(
    outer_vars: &[Binder],
    outer_premises: &[Type],
    outer_head: &Type,
    inner_vars: &[Binder],
    inner_premises: &[Type],
    inner_head: &Type,
) -> (Vec<Binder>, HashMap<String, String>) {
    let mut outer_used: HashSet<String> = outer_vars.iter().map(|b| b.name.clone()).collect();
    for t in outer_premises.iter().chain([outer_head]) {
        collect_all_var_names(t, &mut outer_used);
    }
    let mut avoid = outer_used.clone();
    for b in inner_vars {
        avoid.insert(b.name.clone());
    }
    for t in inner_premises.iter().chain([inner_head]) {
        collect_all_var_names(t, &mut avoid);
    }

    let mut renamed = Vec::with_capacity(inner_vars.len());
    let mut rename = HashMap::new();
    for b in inner_vars {
        if !outer_used.contains(&b.name) {
            outer_used.insert(b.name.clone());
            avoid.insert(b.name.clone());
            renamed.push(b.clone());
            continue;
        }
        let mut suffix = 1usize;
        let fresh = loop {
            let cand = format!("{}{suffix}", b.name);
            if !avoid.contains(&cand) && !avoid.contains(&format!("{cand}$Dict")) {
                break cand;
            }
            suffix += 1;
        };
        outer_used.insert(fresh.clone());
        avoid.insert(fresh.clone());
        rename.insert(b.name.clone(), fresh.clone());
        renamed.push(Binder::with_ownership(fresh, b.kind.clone(), b.ownership));
    }
    (renamed, rename)
}

/// Computes the capture-avoiding alpha-canonical obligation of
/// `forall vars. premises => head` together with its deterministic premise
/// permutation (`canon_to_orig` / `orig_to_canon`).
pub(super) fn canonicalize_quant_rule(
    vars: &[Binder],
    premises: &[Type],
    head: &Type,
) -> CanonicalQuant {
    let bound_set: HashSet<&str> = vars.iter().map(|b| b.name.as_str()).collect();
    let binder_of: HashMap<&str, &Binder> = vars.iter().map(|b| (b.name.as_str(), b)).collect();

    let mut free = HashSet::new();
    collect_free_vars(head, &bound_set, &mut free);
    for p in premises {
        collect_free_vars(p, &bound_set, &mut free);
    }

    // Phase A: discover head-bound variables first (independent of premise order).
    let mut next_q = 0usize;
    let mut head_order = Vec::new();
    discover_bound_vars(head, &bound_set, &mut head_order);
    let mut canon_map: HashMap<String, String> = HashMap::new();
    for name in &head_order {
        let fresh = alloc_canon("$qvar", &mut next_q, &free);
        canon_map.insert(name.clone(), fresh);
    }

    // Phase B: sort premises by variable-name-independent canonical keys,
    // preserving duplicate premise multiplicity as a bijection on `0..premises.len()`.
    let rem_bound: HashSet<&str> = bound_set
        .iter()
        .copied()
        .filter(|name| !canon_map.contains_key(*name))
        .collect();
    let (canon_to_orig, orig_to_canon) =
        sort_premises_canon(premises, &canon_map, &rem_bound, &binder_of, &free);

    // Phase C: assign canonical names to premise-only bound vars in canonical
    // premise order, followed by unused binders sorted by `(kind, ownership)`.
    let mut ordered_binders: Vec<Binder> = Vec::with_capacity(vars.len());
    for name in &head_order {
        let orig = binder_of[name.as_str()];
        ordered_binders.push(Binder::with_ownership(
            canon_map[name].clone(),
            orig.kind.clone(),
            orig.ownership,
        ));
    }

    let mut prem_order = Vec::new();
    for &orig_idx in &canon_to_orig {
        discover_bound_vars(&premises[orig_idx], &rem_bound, &mut prem_order);
    }
    for name in prem_order {
        if canon_map.contains_key(&name) {
            continue;
        }
        let fresh = alloc_canon("$qvar", &mut next_q, &free);
        let orig = binder_of[name.as_str()];
        canon_map.insert(name, fresh.clone());
        ordered_binders.push(Binder::with_ownership(
            fresh,
            orig.kind.clone(),
            orig.ownership,
        ));
    }

    let mut unused: Vec<&Binder> = vars
        .iter()
        .filter(|b| !canon_map.contains_key(&b.name))
        .collect();
    unused.sort_by(|a, b| {
        cmp_kind(&a.kind, &b.kind).then_with(|| cmp_ownership(a.ownership, b.ownership))
    });
    for orig in unused {
        let fresh = alloc_canon("$qvar", &mut next_q, &free);
        canon_map.insert(orig.name.clone(), fresh.clone());
        ordered_binders.push(Binder::with_ownership(
            fresh,
            orig.kind.clone(),
            orig.ownership,
        ));
    }

    let canon_premises: Vec<Type> = canon_to_orig
        .iter()
        .map(|&orig_idx| {
            normalize_type_body(&premises[orig_idx], &canon_map, &free, "$qvar", &mut next_q)
        })
        .collect();
    let canon_head = normalize_type_body(head, &canon_map, &free, "$qvar", &mut next_q);

    CanonicalQuant {
        obligation: QuantObligation(Type::Forall {
            vars: ordered_binders,
            constraints: canon_premises,
            body: Box::new(canon_head),
        }),
        canon_to_orig,
        orig_to_canon,
    }
}

fn sort_premises_canon(
    premises: &[Type],
    canon_map: &HashMap<String, String>,
    rem_bound: &HashSet<&str>,
    binder_of: &HashMap<&str, &Binder>,
    free: &HashSet<String>,
) -> (Vec<usize>, Vec<usize>) {
    let local_keys: Vec<PremiseLocalKey> = premises
        .iter()
        .map(|p| premise_local_key(p, canon_map, rem_bound, binder_of, free))
        .collect();
    let mut canon_to_orig: Vec<usize> = (0..premises.len()).collect();
    if rem_bound.is_empty() || premises.len() <= 1 {
        canon_to_orig.sort_by(|&a, &b| local_keys[a].cmp(&local_keys[b]));
    } else {
        let var_sigs = premise_var_signatures(rem_bound, binder_of, &local_keys);
        let full_keys: Vec<(&PremiseLocalKey, Vec<&PremiseVarSig>)> = local_keys
            .iter()
            .map(|lk| {
                let mut sigs: Vec<&PremiseVarSig> = lk
                    .rem_vars
                    .iter()
                    .filter_map(|v| var_sigs.get(v.as_str()))
                    .collect();
                sigs.sort();
                (lk, sigs)
            })
            .collect();
        canon_to_orig.sort_by(|&a, &b| {
            full_keys[a]
                .0
                .cmp(full_keys[b].0)
                .then_with(|| full_keys[a].1.cmp(&full_keys[b].1))
        });
    }
    let mut orig_to_canon = vec![0usize; premises.len()];
    for (canon_idx, &orig_idx) in canon_to_orig.iter().enumerate() {
        orig_to_canon[orig_idx] = canon_idx;
    }
    (canon_to_orig, orig_to_canon)
}

#[derive(Clone, Eq)]
struct PremiseLocalKey {
    canon_ty: Type,
    local_binders: Vec<(Kind, Ownership)>,
    rem_vars: Vec<String>,
}

impl PartialEq for PremiseLocalKey {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl PartialOrd for PremiseLocalKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for PremiseLocalKey {
    fn cmp(&self, other: &Self) -> Ordering {
        cmp_type(&self.canon_ty, &other.canon_ty).then_with(|| {
            self.local_binders
                .len()
                .cmp(&other.local_binders.len())
                .then_with(|| {
                    self.local_binders
                        .iter()
                        .zip(&other.local_binders)
                        .find_map(|((ka, oa), (kb, ob))| {
                            let c = cmp_kind(ka, kb).then_with(|| cmp_ownership(*oa, *ob));
                            (c != Ordering::Equal).then_some(c)
                        })
                        .unwrap_or(Ordering::Equal)
                })
        })
    }
}

#[derive(Clone, Eq)]
struct PremiseVarSig {
    kind: Kind,
    ownership: Ownership,
    occurrences: Vec<(PremiseLocalKey, usize)>,
}

impl PartialEq for PremiseVarSig {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl PartialOrd for PremiseVarSig {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for PremiseVarSig {
    fn cmp(&self, other: &Self) -> Ordering {
        cmp_kind(&self.kind, &other.kind)
            .then_with(|| cmp_ownership(self.ownership, other.ownership))
            .then_with(|| self.occurrences.cmp(&other.occurrences))
    }
}

fn premise_local_key(
    premise: &Type,
    head_canon: &HashMap<String, String>,
    rem_bound: &HashSet<&str>,
    binder_of: &HashMap<&str, &Binder>,
    free: &HashSet<String>,
) -> PremiseLocalKey {
    let mut rem_vars = Vec::new();
    if !rem_bound.is_empty() {
        discover_bound_vars(premise, rem_bound, &mut rem_vars);
    }
    let mut local_map = head_canon.clone();
    let mut local_binders = Vec::with_capacity(rem_vars.len());
    let mut next_p = 0usize;
    for name in &rem_vars {
        let fresh = alloc_canon("$pvar", &mut next_p, free);
        let b = binder_of[name.as_str()];
        local_map.insert(name.clone(), fresh);
        local_binders.push((b.kind.clone(), b.ownership));
    }
    let mut next_i = 0usize;
    let canon_ty = normalize_type_body(premise, &local_map, free, "$ivar", &mut next_i);
    PremiseLocalKey {
        canon_ty,
        local_binders,
        rem_vars,
    }
}

fn premise_var_signatures<'a>(
    rem_bound: &HashSet<&'a str>,
    binder_of: &HashMap<&str, &Binder>,
    local_keys: &[PremiseLocalKey],
) -> HashMap<&'a str, PremiseVarSig> {
    let mut out = HashMap::with_capacity(rem_bound.len());
    for &name in rem_bound {
        let mut occs = Vec::new();
        for lk in local_keys {
            if let Some(pos) = lk.rem_vars.iter().position(|v| v == name) {
                occs.push((lk.clone(), pos));
            }
        }
        occs.sort();
        let b = binder_of[name];
        out.insert(
            name,
            PremiseVarSig {
                kind: b.kind.clone(),
                ownership: b.ownership,
                occurrences: occs,
            },
        );
    }
    out
}
