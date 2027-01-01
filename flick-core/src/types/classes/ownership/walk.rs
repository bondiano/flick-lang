//! The way of a check of ownership through the parts of a type.

use std::mem;

use super::super::Dict;
use super::super::solve::{Givens, Outcome};
use crate::types::lang::Lang;
use crate::types::ty::Type;
use crate::types::{Checker, ConName};

pub(super) struct Walk {
    /// The nominal types around the current one. Each is taken to have the
    /// permission while its parts are checked.
    around: Vec<(ConName, ConName)>,
    /// The outermost of them that an answer leaned on.
    leans_on: Option<usize>,
    /// Whether someone reads the evidence, and not only if there is any: it
    /// names the type, which takes longer than the check.
    evidence: bool,
}

impl Walk {
    pub(super) fn with_evidence() -> Self {
        Self {
            evidence: true,
            ..Self::answer()
        }
    }

    pub(super) fn answer() -> Self {
        Self {
            around: Vec::new(),
            leans_on: None,
            evidence: false,
        }
    }

    /// A walk through the parts of `name`, in a check of what it declares.
    pub(super) fn within(name: (ConName, ConName)) -> Self {
        Self {
            around: vec![name],
            ..Self::answer()
        }
    }

    /// Whether the check is inside of `name` already, and so leans on it.
    pub(super) fn leans_on(&mut self, name: (ConName, ConName)) -> bool {
        let at = self.around.iter().position(|around| *around == name);
        self.leans_on = match (self.leans_on, at) {
            (Some(before), Some(at)) => Some(before.min(at)),
            (before, at) => before.or(at),
        };
        at.is_some()
    }

    /// What `check` finds of the parts of `name`, and whether that holds
    /// wherever `name` stands.
    pub(super) fn inside<T>(
        &mut self,
        name: (ConName, ConName),
        check: impl FnOnce(&mut Self) -> T,
    ) -> (T, bool) {
        let at = self.around.len();
        self.around.push(name);
        let before = self.leans_on.take();
        let found = check(self);
        self.around.pop();
        let outer = self.leans_on.filter(|first| *first < at);
        self.leans_on = match (before, outer) {
            (Some(before), Some(outer)) => Some(before.min(outer)),
            (before, outer) => before.or(outer),
        };
        (found, outer.is_none())
    }
}

impl Checker<'_> {
    /// The check of a part, whose evidence nobody reads.
    pub(super) fn check_part_ownership(
        &mut self,
        part: &Type,
        givens: &Givens,
        class: Lang,
        walk: &mut Walk,
        depth: usize,
    ) -> Outcome {
        let evidence = mem::replace(&mut walk.evidence, false);
        let outcome = self.check_ownership_in(part, givens, class, walk, depth);
        walk.evidence = evidence;
        outcome
    }

    pub(super) fn solved_ownership(&self, ty: &Type, class: Lang, walk: &Walk) -> Outcome {
        let constraint = if walk.evidence {
            self.show_exact(&Type::app(Type::lang(class), ty.clone()))
        } else {
            String::new()
        };
        Outcome::Solved(Dict::Primitive {
            constraint,
            labels: Vec::new(),
        })
    }
}
