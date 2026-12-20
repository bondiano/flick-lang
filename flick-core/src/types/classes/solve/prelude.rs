//! The checks `entail_one` makes before it recurses. They live apart from
//! the recursion so that its stack frame stays small: a deep derivation
//! holds one such frame per level.

use super::cache::{EntailCacheBegin, EntailCacheGuard};
use super::{ClosedGivens, Outcome};
use crate::types::Checker;
use crate::types::classes::matching::Match;
use crate::types::classes::{Dict, conversions, has_metas, predicate_parameter, split};
use crate::types::lang::{self, Lang};
use crate::types::ty::Type;

/// How `entail_one` goes on once the checks that need no recursion are done.
pub(super) enum Prepared {
    /// The constraint is settled.
    Done(Outcome),
    /// A quantified constraint, solved under its own assumptions.
    Quantified,
    /// A class constraint that no assumption or cache entry settles.
    Class(ClassGoal),
}

pub(super) struct ClassGoal {
    pub(super) module: String,
    pub(super) name: String,
    pub(super) args: Vec<Type>,
    /// The default class asked of a record or tuple, solved by its structure.
    pub(super) is_default_structural: bool,
    pub(super) cache: Option<EntailCacheGuard>,
}

impl Checker<'_> {
    #[inline(never)]
    pub(super) fn prepare_entail(
        &mut self,
        c: &Type,
        givens: &ClosedGivens,
        chain_len: usize,
        start_depth: u32,
    ) -> Prepared {
        if matches!(c, Type::Forall { .. }) {
            if self.classes.ground_class_trace.is_some() {
                self.classes.ground_trace_tainted = true;
            }
            return Prepared::Quantified;
        }
        let Some(((module, name), args)) = split(c) else {
            if self.classes.ground_class_trace.is_some() {
                self.classes.ground_trace_tainted = true;
            }
            // An abstract predicate can only be discharged by the matching
            // assumption. Inference may still discover a concrete class.
            return Prepared::Done(if !predicate_parameter(c) {
                Outcome::Solved(Dict::Error)
            } else if let Some((_, dict)) = givens.atomic.iter().find(|(given, _)| given == c) {
                Outcome::Solved(dict.clone())
            } else if has_metas(c) {
                Outcome::Stuck
            } else {
                Outcome::Missing(c.clone(), None)
            });
        };
        let (module, name) = (module.to_owned(), name.to_owned());
        let args: Vec<Type> = args.into_iter().cloned().collect();
        if c.contains(&mut |t| *t == Type::Error) {
            if self.classes.ground_class_trace.is_some() {
                self.classes.ground_trace_tainted = true;
            }
            return Prepared::Done(Outcome::Solved(Dict::Error));
        }
        let is_all_fields = lang::is(Lang::AllFields, &module, &name);
        let is_default_structural = lang::is(Lang::DefaultClass, &module, &name)
            && matches!(args.first(), Some(Type::Record(_) | Type::Tuple(_)));
        if let Some(trace) = self.classes.ground_class_trace.as_mut() {
            let class_key = (module.clone(), name.clone());
            if !trace.contains(&class_key) {
                trace.push(class_key);
            }
            if is_all_fields || is_default_structural {
                self.classes.ground_trace_tainted = true;
            }
        }
        if lang::is(Lang::Into, &module, &name)
            && let Some(result) = conversions::identity(&args)
        {
            return Prepared::Done(result);
        }
        if let Some((g, dict)) = givens
            .atomic
            .iter()
            .find(|(g, _)| g == c || self.given_serves(c, g) == Match::Yes)
        {
            if self.classes.ground_class_trace.is_some() {
                self.classes.ground_trace_tainted = true;
            }
            let dict = self.coerce_dict_if_needed(g, c, dict.clone());
            return Prepared::Done(Outcome::Solved(dict));
        }
        let cache =
            match self.begin_entail_cache(c, (&module, &name), givens, chain_len, start_depth) {
                EntailCacheBegin::Hit(outcome) => return Prepared::Done(outcome),
                EntailCacheBegin::Miss(state) => state,
            };
        Prepared::Class(ClassGoal {
            module,
            name,
            args,
            is_default_structural,
            cache,
        })
    }
}
