//! Capture-avoiding alpha-normalization, canonical premise ordering, and
//! obligation-vs-evidence separation for quantified superclasses in the
//! reference elaboration model (`flick-model`), mirroring `flick-core`.

mod order;
mod vars;

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};

use super::Constraint;
use super::quantified::{QuantGiven, QuantStep};
use crate::decls::Decls;
use crate::syntax::{Name, Term};
use crate::types::Kind;
use order::{cmp_constraint, cmp_kind, cmp_slice};
pub(super) use vars::collect_free_vars;
use vars::{
    alloc_canon, build_renaming_subst, discover_constraint_vars, normalize_constraint_foralls,
};

/// Capture-avoiding alpha-normalized logical obligation of a quantified
/// superclass rule (`∀vars. premises ⇒ head`) with canonically sorted premises.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantObligation(pub (Vec<(Name, Kind)>, Vec<Constraint>, Constraint));

/// Coherence trust classification of a quantified superclass dictionary source.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EvidenceTrust {
    /// Derived solely from compiler-checked coherent class/instance/given
    /// evidence governed by K1'/K7 coherence (`QCoherent`).
    Coherent,
    /// Depends on an explicit first-class dictionary outside K1'/K7 coherence.
    Explicit,
}

/// Result of canonicalizing a quantified rule `∀vars. premises ⇒ head`.
#[derive(Clone, Debug)]
pub(super) struct CanonicalQuant {
    pub obligation: QuantObligation,
    /// Maps canonical premise slot `i` -> original written premise index.
    pub canon_to_orig: Vec<usize>,
    /// Inverse permutation: original written premise index `j` -> canonical slot.
    pub orig_to_canon: Vec<usize>,
}

/// Structural equality on dictionary evidence [`Term`]s (used to separate
/// logical obligation identity from executable dictionary identity).
pub(super) fn same_evidence_term(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::Var(x), Term::Var(y)) => x == y,
        (Term::Global(x), Term::Global(y)) => x == y,
        (Term::Field(ta, fa), Term::Field(tb, fb)) => fa == fb && same_evidence_term(ta, tb),
        (Term::App(fa, aa), Term::App(fb, ab)) => {
            same_evidence_term(fa, fb) && same_evidence_term(aa, ab)
        }
        (Term::Lam(pa, ba), Term::Lam(pb, bb)) => pa == pb && same_evidence_term(ba, bb),
        _ => false,
    }
}

/// True when a quantified given comes directly from a quantified assumption
/// without any superclass field projection (`Term::Field` or `QuantStep::Super`).
pub(super) fn is_direct_quant_term(base: &Term, steps: &[QuantStep]) -> bool {
    fn has_field(term: &Term) -> bool {
        match term {
            Term::Field(..) => true,
            Term::App(f, a) => has_field(f) || has_field(a),
            Term::Lam(_, b) => has_field(b),
            _ => false,
        }
    }
    !steps.iter().any(|s| matches!(s, QuantStep::Super(_))) && !has_field(base)
}

/// Inserts `cand` into `quant` enforcing obligation-vs-evidence separation:
/// 1. Identical obligation AND identical `(base, steps, premise_perm)` -> skip.
/// 2. Same obligation, all participating entries `Coherent` -> deduplicate
///    under #1976 `QCoherent` (preferring direct evidence over derived).
/// 3. New obligation OR either side `Explicit` with distinct evidence -> keep
///    so transitive superclasses continue expanding and conflicts reject cleanly.
pub(super) fn insert_quant_given(quant: &mut Vec<QuantGiven>, cand: QuantGiven) -> bool {
    let mut matching_indices = Vec::new();
    for (idx, existing) in quant.iter().enumerate() {
        if existing.obligation == cand.obligation {
            if same_evidence_term(&existing.base, &cand.base)
                && existing.steps == cand.steps
                && existing.premise_perm == cand.premise_perm
            {
                return false;
            }
            matching_indices.push(idx);
        }
    }
    if !matching_indices.is_empty()
        && cand.trust == EvidenceTrust::Coherent
        && matching_indices
            .iter()
            .all(|&idx| quant[idx].trust == EvidenceTrust::Coherent)
    {
        let rep = matching_indices[0];
        if is_direct_quant_term(&cand.base, &cand.steps)
            && !is_direct_quant_term(&quant[rep].base, &quant[rep].steps)
        {
            quant[rep] = cand;
        }
        return false;
    }
    quant.push(cand);
    true
}

/// Remaps every `QuantStep::Apply` index through `orig_to_canon` after
/// reordering premises into canonical order.
pub(super) fn remap_quant_steps(steps: &[QuantStep], orig_to_canon: &[usize]) -> Vec<QuantStep> {
    steps
        .iter()
        .map(|step| match step {
            QuantStep::Apply(indices) => QuantStep::Apply(
                indices
                    .iter()
                    .map(|&orig_idx| orig_to_canon[orig_idx])
                    .collect(),
            ),
            QuantStep::Super(slot) => QuantStep::Super(slot.clone()),
        })
        .collect()
}

/// Computes the capture-avoiding alpha-canonical obligation of
/// `∀vars. premises ⇒ head` together with its deterministic premise permutation.
pub(super) fn canonicalize_quant_rule(
    decls: &Decls,
    vars: &[(Name, Kind)],
    premises: &[Constraint],
    head: &Constraint,
) -> CanonicalQuant {
    let bound: HashSet<Name> = vars.iter().map(|(v, _)| v.clone()).collect();
    let kind_of: HashMap<Name, Kind> = vars.iter().cloned().collect();

    let mut free = HashSet::new();
    for a in &head.args {
        collect_free_vars(a, &bound, &mut free);
    }
    for p in premises {
        for a in &p.args {
            collect_free_vars(a, &bound, &mut free);
        }
    }

    // Phase A: head-first binder discovery (premise-order-independent).
    let mut next_q = 0usize;
    let mut head_order = Vec::new();
    discover_constraint_vars(head, &bound, &mut head_order);
    let mut head_canon: HashMap<Name, Name> = HashMap::new();
    for name in &head_order {
        let fresh = alloc_canon("$q", &mut next_q, &free);
        head_canon.insert(name.clone(), fresh);
    }

    // Phase B: canonical premise sorting preserving duplicate multiplicity.
    let rem_bound: HashSet<Name> = bound
        .iter()
        .filter(|v| !head_canon.contains_key(*v))
        .cloned()
        .collect();
    let (canon_to_orig, orig_to_canon) =
        sort_premises_canon(decls, premises, &head_canon, &rem_bound, &kind_of, &free);

    // Phase C: number remaining premise-only vars in canonical premise order,
    // then unused binders sorted by kind.
    let mut full_canon = head_canon;
    let mut norm_vars: Vec<(Name, Kind)> = Vec::with_capacity(vars.len());
    for name in &head_order {
        let k = kind_of.get(name).cloned().unwrap_or(Kind::Type);
        norm_vars.push((full_canon[name].clone(), k));
    }

    let mut prem_order = Vec::new();
    for &orig_idx in &canon_to_orig {
        discover_constraint_vars(&premises[orig_idx], &rem_bound, &mut prem_order);
    }
    for name in prem_order {
        if full_canon.contains_key(&name) {
            continue;
        }
        let fresh = alloc_canon("$q", &mut next_q, &free);
        let k = kind_of.get(&name).cloned().unwrap_or(Kind::Type);
        full_canon.insert(name, fresh.clone());
        norm_vars.push((fresh, k));
    }

    let mut unused: Vec<&(Name, Kind)> = vars
        .iter()
        .filter(|(v, _)| !full_canon.contains_key(v))
        .collect();
    unused.sort_by(|(_, ka), (_, kb)| cmp_kind(ka, kb));
    for (v, k) in unused {
        let fresh = alloc_canon("$q", &mut next_q, &free);
        full_canon.insert(v.clone(), fresh.clone());
        norm_vars.push((fresh, k.clone()));
    }

    let sigma = build_renaming_subst(&full_canon, &kind_of);
    let norm_premises: Vec<Constraint> = canon_to_orig
        .iter()
        .map(|&orig_idx| {
            normalize_constraint_foralls(
                decls,
                &premises[orig_idx].subst(decls, &sigma),
                &free,
                "$q",
                &mut next_q,
            )
        })
        .collect();
    let norm_head =
        normalize_constraint_foralls(decls, &head.subst(decls, &sigma), &free, "$q", &mut next_q);

    CanonicalQuant {
        obligation: QuantObligation((norm_vars, norm_premises, norm_head)),
        canon_to_orig,
        orig_to_canon,
    }
}

fn sort_premises_canon(
    decls: &Decls,
    premises: &[Constraint],
    head_canon: &HashMap<Name, Name>,
    rem_bound: &HashSet<Name>,
    kind_of: &HashMap<Name, Kind>,
    free: &HashSet<Name>,
) -> (Vec<usize>, Vec<usize>) {
    let local_keys: Vec<PremiseLocalKey> = premises
        .iter()
        .map(|p| premise_local_key(decls, p, head_canon, rem_bound, kind_of, free))
        .collect();
    let mut canon_to_orig: Vec<usize> = (0..premises.len()).collect();
    if rem_bound.is_empty() || premises.len() <= 1 {
        canon_to_orig.sort_by(|&a, &b| local_keys[a].cmp(&local_keys[b]));
    } else {
        let var_sigs = premise_var_signatures(rem_bound, kind_of, &local_keys);
        let full_keys: Vec<(&PremiseLocalKey, Vec<&PremiseVarSig>)> = local_keys
            .iter()
            .map(|lk| {
                let mut sigs: Vec<&PremiseVarSig> =
                    lk.rem_vars.iter().filter_map(|v| var_sigs.get(v)).collect();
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
    canon_c: Constraint,
    local_kinds: Vec<Kind>,
    rem_vars: Vec<Name>,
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
        cmp_constraint(&self.canon_c, &other.canon_c)
            .then_with(|| cmp_slice(&self.local_kinds, &other.local_kinds, cmp_kind))
    }
}

#[derive(Clone, Eq)]
struct PremiseVarSig {
    kind: Kind,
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
        cmp_kind(&self.kind, &other.kind).then_with(|| self.occurrences.cmp(&other.occurrences))
    }
}

fn premise_local_key(
    decls: &Decls,
    premise: &Constraint,
    head_canon: &HashMap<Name, Name>,
    rem_bound: &HashSet<Name>,
    kind_of: &HashMap<Name, Kind>,
    free: &HashSet<Name>,
) -> PremiseLocalKey {
    let mut rem_vars = Vec::new();
    if !rem_bound.is_empty() {
        discover_constraint_vars(premise, rem_bound, &mut rem_vars);
    }
    let mut local_map = head_canon.clone();
    let mut local_kinds = Vec::with_capacity(rem_vars.len());
    let mut next_p = 0usize;
    for name in &rem_vars {
        let fresh = alloc_canon("$p", &mut next_p, free);
        let k = kind_of.get(name).cloned().unwrap_or(Kind::Type);
        local_map.insert(name.clone(), fresh);
        local_kinds.push(k);
    }
    let sigma = build_renaming_subst(&local_map, kind_of);
    let mut next_i = 0usize;
    let canon_c = normalize_constraint_foralls(
        decls,
        &premise.subst(decls, &sigma),
        free,
        "$i",
        &mut next_i,
    );
    PremiseLocalKey {
        canon_c,
        local_kinds,
        rem_vars,
    }
}

fn premise_var_signatures<'a>(
    rem_bound: &'a HashSet<Name>,
    kind_of: &HashMap<Name, Kind>,
    local_keys: &[PremiseLocalKey],
) -> HashMap<&'a Name, PremiseVarSig> {
    let mut out = HashMap::with_capacity(rem_bound.len());
    for name in rem_bound {
        let mut occs = Vec::new();
        for lk in local_keys {
            if let Some(pos) = lk.rem_vars.iter().position(|v| v == name) {
                occs.push((lk.clone(), pos));
            }
        }
        occs.sort();
        let k = kind_of.get(name).cloned().unwrap_or(Kind::Type);
        out.insert(
            name,
            PremiseVarSig {
                kind: k,
                occurrences: occs,
            },
        );
    }
    out
}
