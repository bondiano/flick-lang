//! Environment pruning for suspended type-level thunks and closures.
//!
//! Capturing the full enclosing environment on every `Fun::Thunk` or
//! `Fun::Closure` retains dead pattern-matched parent structures (such as both
//! `xs` and `rest` in a list recursion), turning linear folds over stuck
//! indices into exponential DAGs. Pruning replaces unreferenced slots with
//! `Unit` and trims leading dead slots while keeping every live de Bruijn
//! index (`env.len() - 1 - i`) invariant.

use std::sync::Arc;

use crate::types::ty::{Term, Type};

/// Marks which outer `env` slots (from the end, by de Bruijn index) `term`
/// references free beneath `depth` inner binders.
fn mark_free_env(term: &Term, depth: usize, used: &mut [bool]) {
    let mut use_var = |i: u32| {
        if let Some(outer) = (i as usize).checked_sub(depth)
            && let Some(slot) = used.len().checked_sub(1 + outer)
        {
            used[slot] = true;
        }
    };
    match term {
        Term::Var(i) => use_var(*i),
        Term::Ty(_, names) => {
            for (_, i) in names {
                use_var(*i);
            }
        }
        Term::Let { .. } | Term::Builtin(_) | Term::Lit(_) => {}
        Term::List(items) | Term::Tuple(items) => {
            for item in items {
                mark_free_env(item, depth, used);
            }
        }
        Term::Lam(lam) => mark_free_env(&lam.body, depth + lam.pat.binds(), used),
        Term::App(f, a) | Term::Op(_, f, a, _) => {
            mark_free_env(f, depth, used);
            mark_free_env(a, depth, used);
        }
        Term::If(c, t, e) => {
            mark_free_env(c, depth, used);
            mark_free_env(t, depth, used);
            mark_free_env(e, depth, used);
        }
        Term::Match(scrutinee, arms) => {
            mark_free_env(scrutinee, depth, used);
            for (pat, arm) in arms {
                mark_free_env(arm, depth + pat.binds(), used);
            }
        }
        Term::Local(pat, value, rest) => {
            mark_free_env(value, depth, used);
            mark_free_env(rest, depth + pat.binds(), used);
        }
    }
}

/// Retains only the `env` slots `term` references free beneath `depth`
/// binders, dropping any leading dead prefix and replacing interior dead slots
/// with `Unit` so every surviving de Bruijn index (`env.len() - 1 - i`) is
/// unchanged.
pub(super) fn prune_env(term: &Term, depth: usize, env: &[Type]) -> Arc<[Type]> {
    if env.is_empty() {
        return Arc::from([]);
    }
    let mut used = vec![false; env.len()];
    mark_free_env(term, depth, &mut used);
    let Some(first) = used.iter().position(|&u| u) else {
        return Arc::from([]);
    };
    let pruned: Vec<Type> = env[first..]
        .iter()
        .zip(&used[first..])
        .map(|(ty, &live)| {
            if live {
                ty.clone()
            } else {
                Type::Tuple(Vec::new())
            }
        })
        .collect();
    pruned.into()
}
