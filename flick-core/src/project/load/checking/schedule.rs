//! In which order the modules of a run are checked. What a run says does not
//! depend on it: it is what a run that checks one level of the import graph
//! after another says.

use std::sync::atomic::{AtomicBool, Ordering};

#[cfg(feature = "native-project")]
use super::clear::Clear;
use super::queries::{Lowering, Said};
use super::run::Found;
use super::{Checking, look};
use crate::diagnostics::{Diagnostic, Severity};
use crate::parallel::{parallel, parallel_after};
use crate::project::load::Loader;
#[cfg(feature = "native-project")]
use crate::project::load::Mode;
use crate::query::Engine;

fn fails(said: &[Diagnostic]) -> bool {
    said.iter().any(|d| d.severity == Severity::Error)
}

impl Loader<'_> {
    /// [`Self::found_all`], without the code of the modules as long as each of
    /// them is clear when it is asked alone.
    pub(super) fn found_clear_or_all<'a>(
        &self,
        checking: &Checking<'a>,
        engine: Option<&Engine<'_, Checking<'a>>>,
        levels: &[Vec<usize>],
        edges: &[Vec<usize>],
        said: &mut Vec<Diagnostic>,
    ) -> Option<Vec<Option<Found>>> {
        #[cfg(feature = "native-project")]
        if self.mode == Mode::Check
            && engine.is_some_and(|engine| checking.may_be_clear(engine, self.host))
        {
            let alone = &checking.known.alone;
            alone.store(true, Ordering::Relaxed);
            let before = said.clone();
            let found = self.found_all(checking, engine, levels, edges, said)?;
            if found.iter().flatten().all(|found| found.clear) {
                return Some(found);
            }
            // what a module leads to takes the code of all others
            alone.store(false, Ordering::Relaxed);
            *said = before;
        }
        self.found_all(checking, engine, levels, edges, said)
    }

    /// What the check of each module found; none when the run is to stop.
    /// Adds what is wrong to `said`.
    fn found_all<'a>(
        &self,
        checking: &Checking<'a>,
        engine: Option<&Engine<'_, Checking<'a>>>,
        levels: &[Vec<usize>],
        edges: &[Vec<usize>],
        said: &mut Vec<Diagnostic>,
    ) -> Option<Vec<Option<Found>>> {
        let failed = &checking.known.failed;
        failed.store(fails(said), Ordering::Relaxed);
        let lowering = checking.lowering();
        // a proof reads of other modules what no graph has found
        let mut ahead = match engine.filter(|_| !checking.proves()) {
            Some(engine) => self.found_ahead(checking, engine, levels, edges)?,
            None => Vec::new(),
        };
        let mut found: Vec<Option<Found>> = self.modules.iter().map(|_| None).collect();
        for level in levels {
            failed.fetch_or(fails(said), Ordering::Relaxed);
            if checking.lowering() != lowering {
                ahead.clear();
            }
            let standing: Vec<Option<Found>> = (level.iter())
                .map(|&i| match ahead.get_mut(i) {
                    Some(answer) => answer.take(),
                    None => checking.standing(engine?, i),
                })
                .collect();
            let rest: Vec<usize> = (level.iter().zip(&standing))
                .filter(|(_, standing)| standing.is_none())
                .map(|(&i, _)| i)
                .collect();
            let worked = parallel(&rest, |i| checking.found(engine, i));
            let mut worked = worked
                .into_iter()
                .collect::<Option<Vec<Found>>>()?
                .into_iter();
            for (&i, standing) in level.iter().zip(standing) {
                let mut answer = (standing.or_else(|| worked.next())).expect("one for each module");
                checking.known.keep(i, &answer);
                self.report(i, &mut answer.diagnostics, said);
                found[i] = Some(answer);
            }
        }
        Some(found)
    }

    /// The same of each module once those it imports are done, without the
    /// rest of their level: whatever else its check reads the graph finds at
    /// once. Leaves out those not to be lowered after an error.
    fn found_ahead<'a>(
        &self,
        checking: &Checking<'a>,
        engine: &Engine<'_, Checking<'a>>,
        levels: &[Vec<usize>],
        edges: &[Vec<usize>],
    ) -> Option<Vec<Option<Found>>> {
        // most answers stand after an edit, and a look at them costs less than
        // the threads for it, except for values that a store holds
        let paths: Vec<String> = self.modules.iter().map(look::path_key).collect();
        engine.settle::<Said>(checking, paths.iter().map(String::as_str));
        let alone = checking.asks_alone();
        #[cfg(feature = "native-project")]
        if alone {
            engine.settle::<Clear>(checking, paths.iter().map(String::as_str));
        }
        if checking.lowering() && !alone {
            engine.settle::<Lowering>(checking, paths.iter().map(String::as_str));
        }
        let standing = |i| checking.standing(engine, i);
        let all: Vec<usize> = (0..self.modules.len()).collect();
        let whole = self.lowered.is_some() && !alone || checking.wants_whole();
        let stores = checking.stores() && whole;
        let mut found: Vec<Option<Found>> = if stores {
            parallel(&all, standing)
        } else {
            all.into_iter().map(standing).collect()
        };
        // the modules with an error in them or in what they import
        let failed: Vec<AtomicBool> = found.iter().map(|_| AtomicBool::new(false)).collect();
        let imports_fail = |i: usize| edges[i].iter().any(|&i| failed[i].load(Ordering::Relaxed));
        let mut rest = Vec::new();
        for &i in levels.iter().flatten() {
            match &found[i] {
                Some(found) => {
                    let fails = imports_fail(i) || fails(&found.diagnostics);
                    failed[i].store(fails, Ordering::Relaxed);
                }
                None => rest.push(i),
            }
        }
        let worked = parallel_after(&rest, edges, |i| {
            if checking.lowering() && imports_fail(i) {
                failed[i].store(true, Ordering::Relaxed);
                return Some(None);
            }
            let answer = checking.found(Some(engine), i)?;
            failed[i].store(fails(&answer.diagnostics), Ordering::Relaxed);
            Some(Some(answer))
        });
        for (i, answer) in rest.into_iter().zip(worked) {
            found[i] = answer?;
        }
        Some(found)
    }
}
