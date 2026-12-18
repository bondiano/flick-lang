//! Atomic functional-dependency coherence/improvement, constraint projection,
//! and structural record/tuple instances supporting the main instance solver
//! (`solve.rs`).

use std::collections::{HashMap, HashSet};

use super::matching::{Match, Subst, match_type};
use super::solve::{ClosedGivens, Outcome, QuantGiven, QuantStep};
use super::{Dict, split};
use crate::types::Checker;
use crate::types::env::Fundep;
use crate::types::local_storage::{is_storage_slot, mode_name, slot_parts};
use crate::types::ty::Type;

/// Result of checking functional-dependency coherence and improvement over
/// atomic givens in scope.
pub(super) enum AtomicFdResult {
    /// Two or more atomic givens agree on determining arguments (or separate
    /// FDs target the same column) with conflicting determined arguments.
    Conflict(Vec<String>),
    /// Applied a unique, justified atomic-given improvement and re-entailed the
    /// refined constraint (rolled back on `Missing`/`Conflict`/`Budget`).
    Improved(Outcome),
    /// No atomic-given FD improvement applied.
    None,
}

#[derive(Default)]
struct AtomicFdAcc {
    conflicts: HashSet<usize>,
    column_claims: HashMap<usize, Vec<(usize, Type)>>,
    unknown_columns: HashSet<usize>,
    ready_targets: Vec<(Vec<usize>, Vec<Type>)>,
}

pub(super) enum ImproveTrial {
    /// Trial produced no structural change or failed to unify; caller falls
    /// through to `Stuck`/`Missing`.
    NoChange,
    /// Recursive entailment failed with `Missing`, `Conflict`, or `Budget`;
    /// roll back all trial mutations and propagate this outcome.
    Rollback(Outcome),
}

impl Checker<'_> {
    /// Reconstructs a class constraint when its first argument determines
    /// the other arguments. Substitution preserves higher-rank outputs.
    /// The caller still has to solve the reconstructed constraint.
    pub(in crate::types) fn project_constraint(
        &self,
        class: &Type,
        input: &Type,
        givens: &ClosedGivens,
    ) -> Option<Type> {
        let (class_name, _) = split(class)?;
        let info = self.class_info(class_name.0, class_name.1)?;
        let produces_all = info
            .fundeps
            .iter()
            .any(|fd| fd.from == [0] && (1..info.params.len()).all(|i| fd.to.contains(&i)));
        if !produces_all {
            return None;
        }
        for (given, _) in &givens.atomic {
            if let Some((name, args)) = split(given)
                && name == class_name
                && args.first().copied() == Some(input)
            {
                return Some(given.clone());
            }
        }
        let mut projections = self.env.instances().filter_map(|instance| {
            let (name, args) = split(&instance.head)?;
            let pattern = args.first()?;
            let mut subst = Subst::new();
            (name == class_name && match_type(pattern, input, &mut subst) == Match::Yes)
                .then(|| instance.head.substitute(&subst))
        });
        let projected = projections.next()?;
        projections
            .all(|other| other == projected)
            .then_some(projected)
    }

    /// Formats a quantified given in its written premise order for coherence
    /// diagnostics.
    pub(super) fn show_quant(&self, q: &QuantGiven) -> String {
        let constraints = if q.premise_perm.len() == q.premises.len() {
            let mut written = vec![Type::Error; q.premises.len()];
            for (canon_idx, &orig_idx) in q.premise_perm.iter().enumerate() {
                if let Some(slot) = written.get_mut(orig_idx) {
                    *slot = q.premises[canon_idx].clone();
                }
            }
            written
        } else {
            q.premises.clone()
        };
        let ty = Type::Forall {
            vars: q.vars.clone(),
            constraints,
            body: Box::new(q.head.clone()),
        };
        self.show(&ty)
    }

    /// Formats a quantified given together with its dictionary origin path when
    /// reporting conflicts involving explicit dynamic dictionaries or duplicate
    /// logical obligations.
    pub(super) fn show_quant_conflict_path(&self, q: &QuantGiven) -> String {
        fn describe_dict(dict: &Dict) -> String {
            match dict {
                Dict::Given(name) => format!("given `{name}`"),
                Dict::Value { module, name } | Dict::Instance { module, name, .. } => {
                    format!("{module}.{name}")
                }
                Dict::Opened { binder, field } => format!("{binder}.{field}"),
                Dict::Field(_) => "the matched value".to_owned(),
                Dict::Super { dict, class } => format!("{}.${class}", describe_dict(dict)),
                Dict::Apply { func, .. } => format!("{}(..)", describe_dict(func)),
                Dict::Lambda { .. } => "quantified dictionary".to_owned(),
                Dict::Structural { class, .. } => format!("structural `{class}`"),
                Dict::Primitive { constraint, .. } => constraint.clone(),
                Dict::Site { definition, .. } => definition.clone(),
                Dict::Error => "error".to_owned(),
            }
        }
        let mut origin = describe_dict(&q.base);
        for step in &q.steps {
            if let QuantStep::Super(class) = step {
                origin.push_str(".$");
                origin.push_str(class);
            }
        }
        format!(
            "quantified constraint `{}` (via {origin})",
            self.show_quant(q)
        )
    }

    /// Checks functional-dependency consistency across atomic givens and
    /// applies uniquely justified atomic-given improvements without depending
    /// on given order.
    pub(super) fn improve_by_atomic_givens(
        &mut self,
        c: &Type,
        class: (&str, &str),
        args: &[Type],
        givens: &ClosedGivens,
        chain: &mut Vec<Type>,
    ) -> AtomicFdResult {
        let Some(info) = self.class_info(class.0, class.1) else {
            return AtomicFdResult::None;
        };
        if info.fundeps.is_empty() {
            return AtomicFdResult::None;
        }
        let class_givens: Vec<(usize, Vec<Type>)> = givens
            .atomic
            .iter()
            .enumerate()
            .filter_map(|(idx, (g, _))| {
                let (g_class, g_args) = split(g)?;
                (g_class == class).then(|| (idx, g_args.into_iter().cloned().collect()))
            })
            .collect();
        if class_givens.is_empty() {
            return AtomicFdResult::None;
        }

        let mut acc = AtomicFdAcc::default();
        for fd in &info.fundeps {
            self.collect_atomic_fd(&class_givens, args, fd, &mut acc);
        }
        self.check_atomic_cross_fd(&mut acc);
        if !acc.conflicts.is_empty() {
            let mut paths: Vec<String> = acc
                .conflicts
                .into_iter()
                .map(|idx| format!("given `{}`", self.show(&givens.atomic[idx].0)))
                .collect();
            paths.sort();
            paths.dedup();
            return AtomicFdResult::Conflict(paths);
        }

        acc.ready_targets
            .retain(|(cols, _)| !cols.iter().any(|j| acc.unknown_columns.contains(j)));
        self.apply_atomic_fd_targets(c, args, &acc.ready_targets, givens, chain)
    }

    fn collect_atomic_fd(
        &self,
        class_givens: &[(usize, Vec<Type>)],
        args: &[Type],
        fd: &Fundep,
        acc: &mut AtomicFdAcc,
    ) {
        let mut matched: Vec<(usize, &[Type])> = Vec::new();
        let mut unknown_from: Vec<&[Type]> = Vec::new();
        for (idx, g_args) in class_givens {
            match self.match_rigid_fd_from(g_args, args, &fd.from) {
                Match::Yes => matched.push((*idx, g_args.as_slice())),
                Match::Unknown => unknown_from.push(g_args.as_slice()),
                Match::No => {}
            }
        }
        if matched.is_empty() {
            return;
        }
        let mut fd_conflict = false;
        let mut fd_unknown = false;
        for a in 0..matched.len() {
            for b in (a + 1)..matched.len() {
                match self.compare_rigid_slice(matched[a].1, matched[b].1, &fd.to) {
                    Match::No => {
                        fd_conflict = true;
                        acc.conflicts.insert(matched[a].0);
                        acc.conflicts.insert(matched[b].0);
                    }
                    Match::Unknown => fd_unknown = true,
                    Match::Yes => {}
                }
            }
        }
        for &(idx, g_args) in &matched {
            for &j in &fd.to {
                if let Some(ty) = g_args.get(j) {
                    acc.column_claims
                        .entry(j)
                        .or_default()
                        .push((idx, ty.clone()));
                }
            }
        }
        if fd_conflict {
            return;
        }
        let first_args = matched[0].1;
        if !fd_unknown
            && unknown_from
                .iter()
                .any(|u_args| self.compare_rigid_slice(u_args, first_args, &fd.to) != Match::Yes)
        {
            fd_unknown = true;
        }
        if fd_unknown {
            acc.unknown_columns.extend(fd.to.iter().copied());
            return;
        }
        if let Some(targets) = fd
            .to
            .iter()
            .map(|&j| first_args.get(j).cloned())
            .collect::<Option<Vec<_>>>()
        {
            acc.ready_targets.push((fd.to.clone(), targets));
        }
    }

    fn check_atomic_cross_fd(&self, acc: &mut AtomicFdAcc) {
        for (col, claims) in &acc.column_claims {
            for a in 0..claims.len() {
                for b in (a + 1)..claims.len() {
                    let (idx_a, ty_a) = &claims[a];
                    let (idx_b, ty_b) = &claims[b];
                    if idx_a == idx_b {
                        continue;
                    }
                    match self.match_rigid_eq(ty_a, ty_b) {
                        Match::No => {
                            acc.conflicts.insert(*idx_a);
                            acc.conflicts.insert(*idx_b);
                        }
                        Match::Unknown => {
                            acc.unknown_columns.insert(*col);
                        }
                        Match::Yes => {}
                    }
                }
            }
        }
    }

    fn apply_atomic_fd_targets(
        &mut self,
        c: &Type,
        args: &[Type],
        ready_targets: &[(Vec<usize>, Vec<Type>)],
        givens: &ClosedGivens,
        chain: &mut Vec<Type>,
    ) -> AtomicFdResult {
        let has_diff = ready_targets.iter().any(|(cols, targets)| {
            cols.iter()
                .zip(targets)
                .any(|(&j, target)| args.get(j) != Some(target))
        });
        if !has_diff {
            return AtomicFdResult::None;
        }
        match self.inference_trial(|this| {
            let mut has_error_target = false;
            for (cols, targets) in ready_targets {
                for (&j, target) in cols.iter().zip(targets) {
                    let Some(arg) = args.get(j) else {
                        return Err(ImproveTrial::NoChange);
                    };
                    has_error_target |= target.contains(&mut |t| *t == Type::Error);
                    this.unify(arg, target)
                        .map_err(|_| ImproveTrial::NoChange)?;
                }
            }
            let improved = this.canon(c);
            if improved == *c {
                return if has_error_target {
                    Ok(Outcome::Solved(Dict::Error))
                } else {
                    Err(ImproveTrial::NoChange)
                };
            }
            let outcome = this.entail(&improved, givens, chain);
            match outcome {
                Outcome::Solved(_) | Outcome::Stuck => Ok(outcome),
                Outcome::Missing(..) | Outcome::Conflict(..) | Outcome::Budget(..) => {
                    Err(ImproveTrial::Rollback(outcome))
                }
            }
        }) {
            Ok(outcome) | Err(ImproveTrial::Rollback(outcome)) => AtomicFdResult::Improved(outcome),
            Err(ImproveTrial::NoChange) => AtomicFdResult::None,
        }
    }

    pub(super) fn match_rigid_fd_from(
        &self,
        g_args: &[Type],
        args: &[Type],
        from: &[usize],
    ) -> Match {
        let mut status = Match::Yes;
        for &i in from {
            let step = match (g_args.get(i), args.get(i)) {
                (Some(g), Some(a)) => self.match_rigid_eq(g, a),
                _ => Match::No,
            };
            status = status.and(|| step);
            if status == Match::No {
                return Match::No;
            }
        }
        status
    }

    fn compare_rigid_slice(&self, a: &[Type], b: &[Type], positions: &[usize]) -> Match {
        let mut status = Match::Yes;
        for &j in positions {
            let step = match (a.get(j), b.get(j)) {
                (Some(x), Some(y)) => self.match_rigid_eq(x, y),
                _ => Match::No,
            };
            status = status.and(|| step);
            if status == Match::No {
                return Match::No;
            }
        }
        status
    }

    /// `C { a : A; b : B }` from `C A` and `C B`, `C (A, B)` likewise.
    pub(super) fn structural_instance(
        &mut self,
        c: &Type,
        givens: &ClosedGivens,
        chain: &mut Vec<Type>,
    ) -> Outcome {
        let (head, args) = c.spine();
        let class = head.clone();
        let class_name = split(c).map_or_default(|((_, n), _)| n.to_owned());
        let items: Vec<Type> = match args.first() {
            Some(Type::Tuple(items)) => items.clone(),
            Some(Type::Record(row)) => {
                if let Some((label, slot)) = row.entries.iter().find(|(_, t)| is_storage_slot(t)) {
                    let (mode, _) = slot_parts(slot);
                    return Outcome::Missing(
                        c.clone(),
                        Some(format!(
                            "field `{label}` is {}; mutable and atomic records do not have structural `{class_name}`",
                            mode_name(mode)
                        )),
                    );
                }
                match row.tail.as_deref() {
                    None => row.entries.iter().map(|(_, t)| t.clone()).collect(),
                    Some(Type::Meta(_)) => return Outcome::Stuck,
                    Some(_) => {
                        return Outcome::Missing(
                            c.clone(),
                            Some("the record is open, so its other fields are not known; require the constraint for the whole record".to_owned()),
                        );
                    }
                }
            }
            _ => return Outcome::Missing(c.clone(), None),
        };
        let mut fields = Vec::new();
        let mut stuck = false;
        for item in items {
            let c = self.settled(Type::app(class.clone(), item));
            match self.entail(&c, givens, chain) {
                Outcome::Solved(dict) => fields.push(dict),
                Outcome::Stuck => stuck = true,
                other => return other,
            }
        }
        if stuck {
            return Outcome::Stuck;
        }
        Outcome::Solved(Dict::Structural {
            class: class_name,
            fields,
        })
    }
}
