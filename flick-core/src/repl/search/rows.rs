//! Effect-row, error-row, and capture-row flattening, subsumption, and
//! instantiation counting for `:search`.

use std::collections::HashSet;

use crate::types::lang::Lang;
use crate::types::{Atom, Elem, Type};

use super::unify::{
    MRow, MType, Matcher, Polarity, RowKey, extract_three_arg_lang, split_captured,
};

impl Matcher {
    pub(super) fn subsume_special(
        &mut self,
        c: &MType,
        q: &MType,
        polarity: Polarity,
    ) -> Option<bool> {
        if matches!(c, MType::Captured { .. }) || matches!(q, MType::Captured { .. }) {
            let (c_inner, c_cap) = split_captured(c);
            let (q_inner, q_cap) = split_captured(q);
            if !self.subsume_m(c_inner, q_inner, polarity) {
                return Some(false);
            }
            let c_cap_row = c_cap
                .cloned()
                .unwrap_or_else(|| MType::Row(MRow::default()));
            let q_cap_row = q_cap
                .cloned()
                .unwrap_or_else(|| MType::Row(MRow::default()));
            return Some(self.subsume_m_row(&c_cap_row, &q_cap_row, polarity, true));
        }

        for lang_item in [Lang::Eff, Lang::Lazy] {
            if let (Some((c_r, c_e, c_a)), Some((q_r, q_e, q_a))) = (
                extract_three_arg_lang(c, lang_item),
                extract_three_arg_lang(q, lang_item),
            ) {
                return Some(
                    self.subsume_m_row(c_r, q_r, polarity, false)
                        && self.subsume_m_row(c_e, q_e, polarity, false)
                        && self.subsume_m(c_a, q_a, polarity),
                );
            }
        }
        if let (Some((c_ri, c_e, c_ro)), Some((q_ri, q_e, q_ro))) = (
            extract_three_arg_lang(c, Lang::Layer),
            extract_three_arg_lang(q, Lang::Layer),
        ) {
            return Some(
                self.subsume_m_row(c_ri, q_ri, polarity, false)
                    && self.subsume_m_row(c_e, q_e, polarity, false)
                    && self.subsume_m_row(c_ro, q_ro, Polarity::Covariant, false)
                    && self.subsume_m_row(c_ro, q_ro, Polarity::Contravariant, false),
            );
        }
        None
    }

    #[expect(clippy::too_many_arguments, reason = "two function arrow signatures")]
    pub(super) fn subsume_fun(
        &mut self,
        p1: &MType,
        e1: Option<&(MType, MType)>,
        r1: &MType,
        p2: &MType,
        e2: Option<&(MType, MType)>,
        r2: &MType,
        polarity: Polarity,
    ) -> bool {
        let eff_ok = match (polarity, e1, e2) {
            (Polarity::Covariant | Polarity::Contravariant, None, None) => true,
            // An arrow whose rows hold only candidate variables is pure once they are empty.
            (_, Some(rows), None) if self.bind_pure(rows) => true,
            (Polarity::Covariant, None, Some(_)) | (Polarity::Contravariant, Some(_), None) => {
                self.subsumption_steps = self.subsumption_steps.saturating_add(1);
                true
            }
            (Polarity::Covariant, Some(_), None) | (Polarity::Contravariant, None, Some(_)) => {
                false
            }
            (_, Some(x), Some(y)) => {
                self.subsume_m_row(&x.0, &y.0, polarity, false)
                    && self.subsume_m_row(&x.1, &y.1, polarity, false)
            }
        };
        eff_ok && self.subsume_m(p1, p2, polarity.flip()) && self.subsume_m(r1, r2, polarity)
    }

    /// Binds the candidate variables of the effect rows `rows` to the empty
    /// row, and keeps the bindings only when nothing else is left in them.
    fn bind_pure(&mut self, rows: &(MType, MType)) -> bool {
        let empty = MType::Row(MRow::default());
        let mut trial = self.clone();
        let pure = trial.subsume_m_row(&rows.0, &empty, Polarity::Covariant, false)
            && trial.subsume_m_row(&rows.1, &empty, Polarity::Covariant, false);
        if pure {
            *self = trial;
        }
        pure
    }

    pub(super) fn flatten_cand_row(&mut self, ty: &Type, in_capture: bool) -> MRow {
        let mut out = MRow::default();
        self.collect_row(ty, true, in_capture, &mut out);
        out
    }

    pub(super) fn flatten_query_row(&self, ty: &Type) -> MRow {
        let mut out = MRow::default();
        let mut dummy = self.clone();
        dummy.collect_row(ty, false, false, &mut out);
        out
    }

    fn collect_row(&mut self, ty: &Type, is_cand: bool, in_capture: bool, out: &mut MRow) {
        match ty {
            Type::Row(row) => {
                for (elem, val) in &row.entries {
                    if matches!(elem, Elem::Live | Elem::Provided(_) | Elem::ProvidedAny) {
                        continue;
                    }
                    let lowered = if is_cand {
                        self.lower_cand(val, in_capture)
                    } else {
                        self.lower_query(val)
                    };
                    match elem {
                        Elem::Named(name) => {
                            out.entries.push((RowKey::from_named(name), lowered));
                        }
                        Elem::Capture(Atom::Var(v))
                        | Elem::Service(Atom::Var(v))
                        | Elem::Error(Atom::Var(v)) => {
                            if is_cand {
                                if in_capture {
                                    self.capture_only_vars.insert(v.clone());
                                }
                                out.tails.push(MType::CandVar(v.clone()));
                            } else if self.query_wildcards.contains(v) {
                                out.tails.push(MType::QueryWild(v.clone()));
                            } else {
                                out.entries.push((RowKey::Var(v.clone()), lowered));
                            }
                        }
                        _ => {}
                    }
                }
                if let Some(tail) = &row.tail {
                    self.collect_row(tail, is_cand, in_capture, out);
                }
            }
            Type::Union(a, b) => {
                self.collect_row(a, is_cand, in_capture, out);
                self.collect_row(b, is_cand, in_capture, out);
            }
            Type::Without { row, gone } => {
                let mut inner = MRow::default();
                self.collect_row(row, is_cand, in_capture, &mut inner);
                let gone_keys: Vec<RowKey> = gone
                    .iter()
                    .filter_map(|e| e.name().map(RowKey::from_named))
                    .collect();
                for (k, v) in inner.entries {
                    if !gone_keys.iter().any(|g| g.matches(&k)) {
                        out.entries.push((k, v));
                    }
                }
                out.tails.extend(inner.tails);
            }
            Type::Var(v) => {
                if is_cand {
                    if in_capture {
                        self.capture_only_vars.insert(v.clone());
                    }
                    out.tails.push(MType::CandVar(v.clone()));
                } else if self.query_wildcards.contains(v) {
                    out.tails.push(MType::QueryWild(v.clone()));
                } else {
                    out.tails.push(MType::QueryRigid(v.clone()));
                }
            }
            _ => {}
        }
    }

    pub(super) fn subsume_m_row(
        &mut self,
        cand: &MType,
        query: &MType,
        polarity: Polarity,
        is_capture: bool,
    ) -> bool {
        let (lower_m, upper_m) = match polarity {
            Polarity::Covariant => (cand, query),
            Polarity::Contravariant => (query, cand),
        };
        let sub = self.expand_mrow(lower_m, is_capture);
        let sup = self.expand_mrow(upper_m, is_capture);

        let mut absorbed_entries = Vec::new();
        for (key, sub_ty) in &sub.entries {
            if let Some((_, sup_ty)) = sup.entries.iter().find(|(k, _)| k.matches(key)) {
                let (c_ty, q_ty) = match polarity {
                    Polarity::Covariant => (sub_ty, sup_ty),
                    Polarity::Contravariant => (sup_ty, sub_ty),
                };
                if !self.subsume_m(c_ty, q_ty, polarity) {
                    return false;
                }
            } else if sup
                .tails
                .iter()
                .any(|t| matches!(t, MType::CandVar(_) | MType::QueryWild(_)))
            {
                absorbed_entries.push((key.clone(), sub_ty.clone()));
            } else {
                return false;
            }
        }

        let mut absorbed_tails = Vec::new();
        for tail in &sub.tails {
            match tail {
                MType::QueryRigid(q) => {
                    if sup
                        .tails
                        .iter()
                        .any(|t| matches!(t, MType::QueryRigid(q2) if q2 == q))
                    {
                        continue;
                    }
                    if sup
                        .tails
                        .iter()
                        .any(|t| matches!(t, MType::CandVar(_) | MType::QueryWild(_)))
                    {
                        absorbed_tails.push(MType::QueryRigid(q.clone()));
                    } else {
                        return false;
                    }
                }
                MType::CandVar(v) if !self.cand_bindings.contains_key(v) => {
                    let rem_entries: Vec<(RowKey, MType)> = sup
                        .entries
                        .iter()
                        .filter(|(k, _)| !sub.entries.iter().any(|(sk, _)| sk.matches(k)))
                        .cloned()
                        .collect();
                    let rem_tails: Vec<MType> = sup
                        .tails
                        .iter()
                        .filter(|t| !matches!(t, MType::CandVar(v2) if v2 == v))
                        .cloned()
                        .collect();
                    self.cand_bindings.insert(
                        v.clone(),
                        MType::Row(MRow {
                            entries: rem_entries,
                            tails: rem_tails,
                        }),
                    );
                }
                _ => {}
            }
        }

        if let Some(MType::CandVar(v)) = sup.tails.iter().find(|t| matches!(t, MType::CandVar(_)))
            && !self.cand_bindings.contains_key(v)
        {
            let new_row = MRow {
                entries: absorbed_entries,
                tails: absorbed_tails,
            };
            self.cand_bindings.insert(v.clone(), MType::Row(new_row));
        }

        let sup_extra = sup
            .entries
            .iter()
            .filter(|(k, _)| !sub.entries.iter().any(|(sk, _)| sk.matches(k)))
            .count();
        if sup_extra > 0 && (!is_capture || !sub.entries.is_empty()) {
            self.subsumption_steps = self.subsumption_steps.saturating_add(1);
        }

        true
    }

    fn expand_mrow(&self, ty: &MType, is_capture: bool) -> MRow {
        let mut out = MRow::default();
        self.expand_mrow_into(ty, is_capture, &mut out, 0);
        out
    }

    fn expand_mrow_into(&self, ty: &MType, is_capture: bool, out: &mut MRow, depth: usize) {
        if depth > 8 {
            return;
        }
        match self.resolve(ty) {
            MType::Row(row) => {
                out.entries.extend(row.entries);
                for tail in row.tails {
                    self.expand_mrow_into(&tail, is_capture, out, depth + 1);
                }
            }
            MType::CandVar(v) => out.tails.push(MType::CandVar(v)),
            MType::QueryRigid(v) => {
                if is_capture {
                    out.entries
                        .push((RowKey::Var(v.clone()), MType::QueryRigid(v)));
                } else {
                    out.tails.push(MType::QueryRigid(v));
                }
            }
            MType::QueryWild(v) => out.tails.push(MType::QueryWild(v)),
            _ => {}
        }
    }

    /// Counts non-bijective candidate value-variable instantiations.
    ///
    /// - Capture-only variables bound to an empty row for a bare query do NOT count.
    /// - A 1-to-1 renaming `CandVar -> QueryRigid` does NOT count (alpha-equivalence).
    /// - Binding a `CandVar` to a concrete type/application, or merging two distinct
    ///   `CandVar`s onto the same `QueryRigid`, counts as 1 instantiation each.
    pub(super) fn instantiation_count(&self) -> u16 {
        let mut count = 0u16;
        let mut used_rigids = HashSet::new();
        for (var, bound) in &self.cand_bindings {
            let resolved = self.resolve_deep(bound);
            if !self.value_vars.contains(var)
                && self.capture_only_vars.contains(var)
                && (is_empty_mrow(&resolved) || matches!(resolved, MType::QueryRigid(_)))
            {
                continue;
            }
            match &resolved {
                MType::QueryRigid(q) => {
                    if !used_rigids.insert(q.clone()) {
                        count = count.saturating_add(1);
                    }
                }
                MType::QueryWild(_) | MType::CandVar(_) => {}
                MType::Row(r) if r.entries.is_empty() && r.tails.len() <= 1 => {
                    if let Some(MType::QueryRigid(q)) = r.tails.first()
                        && !used_rigids.insert(q.clone())
                    {
                        count = count.saturating_add(1);
                    }
                }
                _ => {
                    count = count.saturating_add(1);
                }
            }
        }
        count
    }
}

fn is_empty_mrow(ty: &MType) -> bool {
    matches!(ty, MType::Row(r) if r.entries.is_empty() && r.tails.is_empty())
}
