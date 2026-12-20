//! Capture-row, effect-row, stage, and meta-presence helpers for tri-state
//! direction-aware B1 head matching.

use std::collections::HashSet;

use super::matching::{Dir, TriMatch, VarBounds, collect_match};
use super::sub::{caps_sub, live_service};
use crate::decls::Decls;
use crate::syntax::Name;
use crate::types::{Caps, Row, Stage, Type, Var};

fn caps_has_meta(c: &Caps) -> bool {
    c.atoms.iter().any(|v| matches!(v, Var::Meta(_)))
        || c.vars.iter().any(|v| matches!(v, Var::Meta(_)))
}

fn row_has_meta(r: &Row) -> bool {
    r.vars.iter().any(|v| matches!(v, Var::Meta(_)))
        || r.elems.values().any(|ts| ts.iter().any(has_meta))
}

fn stage_has_meta(s: &Stage) -> bool {
    match s {
        Stage::Pure => false,
        Stage::Runtime(r, e) => row_has_meta(r) || row_has_meta(e),
    }
}

pub(super) fn has_meta(t: &Type) -> bool {
    match t {
        Type::Var(Var::Meta(_)) => true,
        Type::Var(Var::Named(_)) | Type::Con(_) | Type::Module(_) | Type::OpenedModule(_, _) => {
            false
        }
        Type::App(a, b) => has_meta(a) || has_meta(b),
        Type::Fun(p, s, r) => has_meta(p) || stage_has_meta(s) || has_meta(r),
        Type::Eff(r, e, a) => row_has_meta(r) || row_has_meta(e) || has_meta(a),
        Type::EffOf(r, e) => row_has_meta(r) || row_has_meta(e),
        Type::Ref(x) | Type::Exists(_, _, x) | Type::OpenedExists(_, _, x) => has_meta(x),
        Type::Layer(i, e, o) => row_has_meta(i) || row_has_meta(e) || row_has_meta(o),
        Type::Record(f) => matches!(f.tail, Some(Var::Meta(_))) || f.fields.values().any(has_meta),
        Type::Tuple(ts) | Type::Dict(_, ts) => ts.iter().any(has_meta),
        Type::Errors(r) | Type::Tag(r) | Type::Env(r) => row_has_meta(r),
        Type::Impl(ri, r) => row_has_meta(ri) || row_has_meta(r),
        Type::Caps(c) => caps_has_meta(c),
        Type::Stuck(f, ts) => f.env().iter().any(has_meta) || ts.iter().any(has_meta),
        Type::Forall(s) => {
            has_meta(&s.body)
                || s.outlives
                    .iter()
                    .any(|(c, ty)| caps_has_meta(c) || has_meta(ty))
                || s.overlays.iter().flatten().any(has_meta)
        }
        Type::Captured(x, c) | Type::Bounded(x, c) => has_meta(x) || caps_has_meta(c),
    }
}

pub(super) fn match_caps(
    head_vars: &HashSet<Name>,
    pat: &Caps,
    target: &Caps,
    dir: Dir,
    bounds: &mut VarBounds,
) -> TriMatch {
    let head_cap_vars: Vec<&Name> = pat
        .vars
        .iter()
        .filter_map(|v| match v {
            Var::Named(n) if head_vars.contains(n) => Some(n),
            _ => None,
        })
        .collect();
    if head_cap_vars.is_empty() {
        if pat == target {
            return TriMatch::Yes;
        }
        let pat_meta = caps_has_meta(pat);
        let tgt_meta = caps_has_meta(target);
        if !pat_meta && !tgt_meta {
            let ok = match dir {
                Dir::Eq => pat == target,
                Dir::Sub => caps_sub(pat, target),
                Dir::Sup => caps_sub(target, pat),
            };
            return if ok { TriMatch::Yes } else { TriMatch::No };
        }
        if tgt_meta && !pat_meta {
            let concrete_target_in_pat = target
                .atoms
                .iter()
                .filter(|v| !matches!(v, Var::Meta(_)))
                .all(|a| pat.atoms.contains(a))
                && target
                    .vars
                    .iter()
                    .filter(|v| !matches!(v, Var::Meta(_)))
                    .all(|v| pat.vars.contains(v));
            return match dir {
                Dir::Sup | Dir::Eq if !concrete_target_in_pat => TriMatch::No,
                Dir::Sub if caps_sub(pat, target) => TriMatch::Yes,
                _ => TriMatch::Unknown,
            };
        }
        return TriMatch::Unknown;
    }
    if head_cap_vars.len() == 1 {
        let v = head_cap_vars[0];
        let mut remainder = target.clone();
        for a in &pat.atoms {
            remainder.atoms.remove(a);
        }
        for w in &pat.vars {
            if !matches!(w, Var::Named(n) if n == v) {
                remainder.vars.remove(w);
            }
        }
        bounds
            .caps
            .entry(v.clone())
            .and_modify(|c| *c = c.union(&remainder))
            .or_insert(remainder);
    }
    TriMatch::Yes
}

pub(super) fn match_row(
    decls: &Decls,
    head_vars: &HashSet<Name>,
    pat: &Row,
    target: &Row,
    dir: Dir,
    bounds: &mut VarBounds,
) -> TriMatch {
    let head_row_vars: Vec<&Name> = pat
        .vars
        .iter()
        .filter_map(|v| match v {
            Var::Named(n) if head_vars.contains(n) => Some(n),
            _ => None,
        })
        .collect();
    let t_open = target.vars.iter().any(|v| matches!(v, Var::Meta(_)));
    let p_open = pat.vars.iter().any(|v| matches!(v, Var::Meta(_)));
    let mut res = TriMatch::Yes;
    for (svc, p_args) in &pat.elems {
        if *svc == live_service() {
            continue;
        }
        if let Some(t_args) = target.elems.get(svc) {
            if p_args.len() != t_args.len() {
                return TriMatch::No;
            }
            for (x, y) in p_args.iter().zip(t_args.iter()) {
                res = res.and(|| collect_match(decls, head_vars, x, y, Dir::Eq, bounds));
            }
        } else if dir == Dir::Sup {
            // In `Sup` (`target <= pat`), `pat` may have extra services absent from `target`.
        } else if t_open {
            res = res.and(|| TriMatch::Unknown);
        } else {
            return TriMatch::No;
        }
    }
    if head_row_vars.is_empty() {
        let has_extra_target_elem = target
            .elems
            .keys()
            .any(|svc| *svc != live_service() && !pat.elems.contains_key(svc));
        match dir {
            Dir::Sup => {
                if has_extra_target_elem && !p_open {
                    return TriMatch::No;
                }
                if target
                    .vars
                    .iter()
                    .any(|v| matches!(v, Var::Named(_)) && !pat.vars.contains(v))
                    && !p_open
                {
                    return TriMatch::No;
                }
                if t_open || p_open {
                    res = res.and(|| TriMatch::Unknown);
                }
            }
            Dir::Eq => {
                if has_extra_target_elem && !p_open {
                    return TriMatch::No;
                }
                if pat.vars != target.vars {
                    if t_open || p_open {
                        res = res.and(|| TriMatch::Unknown);
                    } else {
                        return TriMatch::No;
                    }
                }
            }
            Dir::Sub => {
                for pv in &pat.vars {
                    if !target.vars.contains(pv) {
                        if t_open || matches!(pv, Var::Meta(_)) {
                            res = res.and(|| TriMatch::Unknown);
                        } else {
                            return TriMatch::No;
                        }
                    }
                }
            }
        }
        return res;
    }
    if t_open {
        return res.and(|| TriMatch::Unknown);
    }
    if head_row_vars.len() == 1 {
        let v = head_row_vars[0];
        let mut rem = target.clone();
        for svc in pat.elems.keys() {
            rem.elems.remove(svc);
        }
        bounds
            .rows
            .entry(v.clone())
            .and_modify(|r| {
                if let Some(s) = r.sum(&rem) {
                    *r = s;
                }
            })
            .or_insert(rem);
    }
    res
}

pub(super) fn match_stage(
    decls: &Decls,
    head_vars: &HashSet<Name>,
    pat: &Stage,
    target: &Stage,
    dir: Dir,
    bounds: &mut VarBounds,
) -> TriMatch {
    match (dir, pat, target) {
        (Dir::Eq, Stage::Pure, Stage::Pure)
        | (Dir::Sub, Stage::Pure, _)
        | (Dir::Sup, _, Stage::Pure) => TriMatch::Yes,
        (Dir::Eq, Stage::Runtime(r1, e1), Stage::Runtime(r2, e2)) => {
            match_row(decls, head_vars, r1, r2, Dir::Eq, bounds)
                .and(|| match_row(decls, head_vars, e1, e2, Dir::Eq, bounds))
        }
        (Dir::Sub, Stage::Runtime(r1, e1), Stage::Runtime(r2, e2)) => {
            match_row(decls, head_vars, r1, r2, Dir::Sub, bounds)
                .and(|| match_row(decls, head_vars, e1, e2, Dir::Sub, bounds))
        }
        (Dir::Sup, Stage::Runtime(r1, e1), Stage::Runtime(r2, e2)) => {
            match_row(decls, head_vars, r1, r2, Dir::Sup, bounds)
                .and(|| match_row(decls, head_vars, e1, e2, Dir::Sup, bounds))
        }
        _ => TriMatch::No,
    }
}
