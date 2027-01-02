//! What solving reads of each deferred hold, kept until something it was read
//! from changes: every let settles the holds around it, and few of them
//! changed since the let before.

use std::collections::HashSet;
use std::ops::{Deref, DerefMut};
use std::rc::Rc;

use super::solve::Summary;
use super::{Hold, Visible};
use crate::types::Checker;
use crate::types::ty::Type;

/// A constraint together with the GADT assumptions at its creation point.
#[derive(Debug, Clone)]
pub struct DeferredHold {
    pub(super) hold: Hold,
    pub(super) givens: Vec<Type>,
    /// What the last reading of it found.
    read: Option<Rc<Read>>,
}

impl Deref for DeferredHold {
    type Target = Hold;
    fn deref(&self) -> &Hold {
        &self.hold
    }
}

impl DerefMut for DeferredHold {
    fn deref_mut(&mut self) -> &mut Hold {
        self.read = None;
        &mut self.hold
    }
}

impl DeferredHold {
    pub(super) fn new(hold: Hold, givens: Vec<Type>) -> Self {
        DeferredHold {
            hold,
            givens,
            read: None,
        }
    }
}

/// A hold as solving read it, and what it was read from.
#[derive(Debug)]
pub(super) struct Read {
    pub(super) summary: Summary,
    /// The variables open in the hold then, and the rows they stood for.
    pub(super) open: Vec<(u32, RowMarks)>,
    /// `None` when they may be taken back: such a reading is not kept.
    facts: Option<Rc<Facts>>,
}

/// Whether a variable stands for a row of captures and of errors.
pub(super) type RowMarks = (bool, bool);

/// The length of a list of rigid variables and its last one: they are numbered
/// in order, so a list cut and filled again to the same length ends in another.
type Mark = (usize, Option<u32>);

fn mark<T>(list: &[T], id: impl Fn(&T) -> u32) -> Mark {
    (list.len(), list.last().map(id))
}

/// How much is known beside a hold that reading it depends on.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Facts {
    environment: u64,
    bare_closures: usize,
    storage_blocks: Mark,
    scopes: Mark,
    lent: Mark,
    rigid_kinds: Mark,
    kinds_solved: u64,
    type_variables: Vec<String>,
}

impl Checker<'_> {
    /// Each hold as solving reads it, until a qualifier is bound; `None` for
    /// one that neither grows nor chooses which row does: its qualifier is
    /// known, and what it holds leaves no open row.
    pub(super) fn readings(&mut self, facts: Option<&Rc<Facts>>) -> Vec<Option<Rc<Read>>> {
        (0..self.cx.regions.holds.len())
            .map(|i| {
                let hold = &self.cx.regions.holds[i];
                let closed = matches!(
                    hold.visible,
                    Visible::Owner | Visible::Refined(_) | Visible::Regions
                ) && !self.is_open(&self.bound_of(hold));
                (!closed).then(|| self.read_at(i, facts))
            })
            .collect()
    }

    /// The hold at `i` as solving reads it: again only once something it
    /// was read from changed, since each let settles all holds around it.
    pub(super) fn read_at(&mut self, i: usize, facts: Option<&Rc<Facts>>) -> Rc<Read> {
        if let Some(read) = self.kept_read(i, facts) {
            debug_assert_eq!(read.summary, self.summary_at(i));
            return read;
        }
        let summary = self.summary_at(i);
        let hold = &self.cx.regions.holds[i];
        let open = (self.open_in(hold).into_iter())
            .map(|m| (m, self.row_marks(m)))
            .collect();
        let read = Rc::new(Read {
            summary,
            open,
            facts: facts.cloned(),
        });
        self.cx.regions.holds[i].read = Some(Rc::clone(&read));
        read
    }

    /// The last reading of the hold at `i`, while nothing it read changed.
    pub(super) fn kept_read(&self, i: usize, facts: Option<&Rc<Facts>>) -> Option<Rc<Read>> {
        let read = self.cx.regions.holds[i].read.as_ref()?;
        let kept = (facts?.as_ref() == read.facts.as_deref()?)
            && (read.open.iter()).all(|(m, marks)| {
                self.store.meta_level(*m).is_some() && self.row_marks(*m) == *marks
            });
        kept.then(|| Rc::clone(read))
    }

    fn row_marks(&self, m: u32) -> RowMarks {
        (self.store.is_capture_row(m), self.store.is_error_row(m))
    }

    /// What reading a hold depends on beside its own types; `None` where part
    /// of that may be taken back: in a trial, or in a branch that assumes
    /// equalities, which end with it.
    pub(super) fn facts(&self) -> Option<Facts> {
        let regions = &self.cx.regions;
        let lasting = self.store.equalities.is_empty()
            && self.store.row_equalities.is_empty()
            && !self.store.in_trial();
        lasting.then(|| Facts {
            environment: self.env.generation,
            bare_closures: regions.bare_closures.len(),
            storage_blocks: mark(&regions.storage_blocks, |(id, _)| *id),
            scopes: mark(&regions.scopes, |scope| scope.region),
            lent: mark(&regions.lent, |id| *id),
            rigid_kinds: mark(&regions.rigid_kinds, |(id, _)| *id),
            kinds_solved: self.kinds.solved(),
            type_variables: self.cx.tyvars.iter().map(|v| v.name.clone()).collect(),
        })
    }

    /// The summary of the hold at `i`, under what its place assumes.
    pub(super) fn summary_at(&mut self, i: usize) -> Summary {
        let hold = &self.cx.regions.holds[i];
        if hold.givens.is_empty()
            && self.store.equalities.is_empty()
            && self.store.row_equalities.is_empty()
        {
            self.summary(hold)
        } else {
            let hold = hold.clone();
            self.under(&hold.givens, |this| this.summary(&hold))
        }
    }

    /// The variables open in what the summary of `hold` reads: binding
    /// another one leaves it as it is.
    fn open_in(&self, hold: &DeferredHold) -> HashSet<u32> {
        let mut open = HashSet::new();
        let mut read = |t: &Type| {
            self.store.zonk(t).visit(&mut |x| {
                if let Some(m) = x.inference_meta_root() {
                    open.insert(m);
                }
            });
        };
        hold.held.iter().for_each(|(_, ty)| read(ty));
        read(&hold.bound);
        hold.expected.iter().chain(&hold.givens).for_each(&mut read);
        if let Visible::Late(ty) | Visible::Refined(ty) = &hold.visible {
            read(ty);
        }
        open
    }
}

#[cfg(test)]
mod tests {
    use super::mark;

    #[test]
    fn a_list_cut_and_filled_again_has_another_mark() {
        let id = |id: &u32| *id;
        assert_eq!(mark(&[1, 2], id), mark(&[1, 2], id));
        assert_ne!(mark(&[1, 2], id), mark(&[1, 3], id));
    }
}
