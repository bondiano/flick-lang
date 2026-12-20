//! Superset row matching helper for variance-directed instance matching.

use super::{Dir, VarBounds};
use crate::types::Checker;
use crate::types::classes::matching::Match;
use crate::types::ty::{Binder, Norm, Type};

impl Checker<'_> {
    pub(super) fn match_row_sup(
        &mut self,
        head_vars: &[Binder],
        p_norm: &Norm,
        t_norm: &Norm,
        t_open: bool,
        p_head_var: Option<String>,
        bounds: &mut VarBounds,
    ) -> Match {
        let mut res = Match::Yes;
        let mut missing_entries = Vec::new();
        for (l, t_ty) in &t_norm.entries {
            match p_norm.entries.iter().find(|(pl, _)| pl == l) {
                Some((_, p_ty)) => {
                    res = res.and(|| self.collect_match(head_vars, p_ty, t_ty, Dir::Eq, bounds));
                }
                None if p_head_var.is_some() => missing_entries.push((l.clone(), t_ty.clone())),
                None => return Match::No,
            }
        }
        if t_open {
            return Match::Unknown;
        }
        let mut missing_tails = Vec::new();
        for tt in &t_norm.tails {
            if !p_norm.tails.contains(tt) {
                if p_head_var.is_some() {
                    missing_tails.push(tt.clone());
                } else {
                    return Match::No;
                }
            }
        }
        if let Some(v) = p_head_var {
            let needed = Norm {
                entries: missing_entries,
                tails: missing_tails,
            }
            .into_type();
            bounds
                .rows
                .entry(v)
                .and_modify(|existing| {
                    *existing = self
                        .store
                        .normalize(&Type::Union(
                            Box::new(existing.clone()),
                            Box::new(needed.clone()),
                        ))
                        .into_type();
                })
                .or_insert(needed);
        }
        res
    }
}
