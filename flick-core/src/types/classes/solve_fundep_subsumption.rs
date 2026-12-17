//! Subsumption collapsing and `Unknown`-candidate conflict checks supporting
//! quantified/global functional-dependency analysis (`solve_fundep.rs`).

use std::collections::HashSet;

use super::matching::{Match, Subst, match_type_for_vars};
use super::solve::{EvidenceTrust, QuantGiven, QuantStep};
use super::solve_fundep::{FdCandidate, UnknownFrom};
use super::{split, vars};
use crate::types::Checker;
use crate::types::env::Fundep;
use crate::types::ty::{Binder, Type};

struct DirectFdTarget<'a> {
    outputs: Vec<Type>,
    unbound: HashSet<&'a str>,
    out_unbound: HashSet<String>,
    premises: Vec<Type>,
}

impl Checker<'_> {
    pub(super) fn unknown_from_could_conflict(
        &self,
        unknown_from: &[UnknownFrom<'_>],
        agreed: &FdCandidate<'_>,
        fd: &Fundep,
    ) -> bool {
        if agreed.has_unbound {
            return true;
        }
        unknown_from.iter().any(|u| {
            let (head, bound_vars): (&Type, &[Binder]) = match u {
                UnknownFrom::Atomic(g) => (g, &[]),
                UnknownFrom::Quant(q) => (&q.head, &q.vars),
                UnknownFrom::Instance(inst) => (&inst.head, &inst.vars),
            };
            let Some((_, u_args)) = split(head) else {
                return true;
            };
            fd.to.iter().enumerate().any(|(k, &j)| {
                let Some(u_pat) = u_args.get(j) else {
                    return true;
                };
                if vars(u_pat)
                    .iter()
                    .any(|v| bound_vars.iter().any(|b| b.name == *v))
                {
                    return true;
                }
                let u_out = self.canon(u_pat);
                self.match_rigid_eq(&u_out, &agreed.outputs[k]) != Match::Yes
            })
        })
    }

    pub(super) fn collapse_subsumed_quant_fd(
        &mut self,
        quant_matched: &mut Vec<(usize, &QuantGiven, Subst)>,
        fd: &Fundep,
    ) {
        if quant_matched.len() <= 1 {
            return;
        }
        if quant_matched
            .iter()
            .any(|(_, q, _)| q.trust != EvidenceTrust::Coherent)
        {
            return;
        }
        let direct_indices: Vec<usize> = quant_matched
            .iter()
            .enumerate()
            .filter_map(|(i, (_, q, _))| {
                (!q.steps.iter().any(|s| matches!(s, QuantStep::Super(_)))).then_some(i)
            })
            .collect();
        let [direct_idx] = direct_indices[..] else {
            return;
        };
        let (_, direct_q, direct_subst) = &quant_matched[direct_idx];
        let Some(direct_outputs) = self.fd_substituted_outputs(&direct_q.head, direct_subst, fd)
        else {
            return;
        };
        let direct_unbound: HashSet<&str> = direct_q
            .vars
            .iter()
            .filter(|b| !direct_subst.iter().any(|(n, _)| *n == b.name))
            .map(|b| b.name.as_str())
            .collect();
        let direct_out_unbound: HashSet<String> = direct_outputs
            .iter()
            .flat_map(vars)
            .filter(|v| direct_unbound.contains(v.as_str()))
            .collect();
        let direct_premises: Vec<Type> = direct_q
            .premises
            .iter()
            .map(|p| self.canon(&p.substitute(direct_subst)))
            .collect();

        let target = DirectFdTarget {
            outputs: direct_outputs,
            unbound: direct_unbound,
            out_unbound: direct_out_unbound,
            premises: direct_premises,
        };
        let all_subsumed = quant_matched
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != direct_idx)
            .all(|(_, (_, other_q, other_subst))| {
                self.is_quant_fd_subsumed(other_q, other_subst, fd, &target)
            });
        if all_subsumed {
            *quant_matched = vec![quant_matched.swap_remove(direct_idx)];
        }
    }

    fn fd_substituted_outputs(&self, head: &Type, subst: &Subst, fd: &Fundep) -> Option<Vec<Type>> {
        let (_, head_args) = split(head)?;
        fd.to
            .iter()
            .map(|&j| head_args.get(j).map(|p| self.canon(&p.substitute(subst))))
            .collect()
    }

    fn is_quant_fd_subsumed(
        &mut self,
        other_q: &QuantGiven,
        other_subst: &Subst,
        fd: &Fundep,
        direct: &DirectFdTarget<'_>,
    ) -> bool {
        let Some(other_outputs) = self.fd_substituted_outputs(&other_q.head, other_subst, fd)
        else {
            return false;
        };
        let other_unbound: Vec<Binder> = other_q
            .vars
            .iter()
            .filter(|b| !other_subst.iter().any(|(n, _)| *n == b.name))
            .cloned()
            .collect();
        let mut combined_subst = other_subst.clone();
        if direct.unbound.is_empty() && other_unbound.is_empty() {
            if !other_outputs
                .iter()
                .zip(&direct.outputs)
                .all(|(o, d)| self.match_rigid_eq(o, d) == Match::Yes)
            {
                return false;
            }
        } else {
            let mut alpha = Subst::new();
            if !other_outputs
                .iter()
                .zip(&direct.outputs)
                .all(|(o, d)| match_type_for_vars(&other_unbound, o, d, &mut alpha) == Match::Yes)
            {
                return false;
            }
            let mut seen_targets = HashSet::new();
            for (_, target) in &alpha {
                let Type::Var(dv) = target else {
                    return false;
                };
                if !direct.unbound.contains(dv.as_str()) || !seen_targets.insert(dv.clone()) {
                    return false;
                }
            }
            if seen_targets != direct.out_unbound {
                return false;
            }
            combined_subst.extend(alpha);
        }
        let other_premises: Vec<Type> = other_q
            .premises
            .iter()
            .map(|p| self.canon(&p.substitute(&combined_subst)))
            .collect();
        let premise_closure = self.closure(&other_premises);
        direct.premises.iter().all(|dp| {
            premise_closure
                .atomic
                .iter()
                .any(|(g, _)| g == dp || self.given_serves(dp, g) == Match::Yes)
        })
    }
}
