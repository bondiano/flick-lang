//! What to tell of the conditions of a spec: a proof, or what a search finds
//! where there is none.

use flick_explore::{Explored, Finding, Reached, Rule, Search, Shown, Stop, search_with};
use flick_spec::{Given, Place, Reader};

use super::{Answer, Witness};
use crate::project::machine_claims::KnownSpec;

/// What to say of a step that has no proof.
const UNKNOWN: &str = "It is not known whether a run comes to that state";

/// Whether a proof would add nothing to what a search found.
const fn says_all(finding: &Finding) -> bool {
    matches!(finding, Finding::VerifiedFinite | Finding::Unsettled(_))
}

impl KnownSpec<'_> {
    /// What is known of each condition by a proof, and where that has none, by
    /// a search for a run that breaks it. Inside of [`on_deep_stack`].
    pub fn proof(&self, reader: &mut Reader<'_>) -> Search {
        let properties = &self.spec.properties;
        let answers = self.inductive(reader).map_or_else(
            |why| vec![Answer::Unsupported(why); properties.len()],
            |found| found.answers,
        );
        let is = |at: usize, answer: &Answer| answers[at] == *answer;
        let mut found = if (0..properties.len()).all(|at| is(at, &Answer::Proved)) {
            Search {
                findings: vec![Finding::Vacuous; properties.len()],
                given: Vec::new(),
                stop: Stop::Finished,
                gap: None,
                reached: Reached::default(),
            }
        } else {
            // what breaks a step may break a run as well
            let broken = answers.iter().filter_map(|answer| match answer {
                Answer::Step(witness) | Answer::Range(witness, _) => {
                    Some((witness.channel, witness.input.clone()))
                }
                _ => None,
            });
            let broken: Vec<_> = broken.collect();
            let model = Explored::of(self.machine, &self.spec);
            search_with(model, reader, &self.spec, &broken)
        };
        for (at, finding) in found.findings.iter_mut().enumerate() {
            let on_a_state = |rule: &Rule| matches!(rule, Rule::Always(_));
            if !on_a_state(&properties[at].rule) && !matches!(properties[at].rule, Rule::Each(_)) {
                continue;
            }
            match &answers[at] {
                _ if matches!(finding, Finding::Counterexample(_)) => {}
                Answer::Proved => {
                    let others = (0..properties.len())
                        .filter(|i| *i != at && on_a_state(&properties[*i].rule))
                        .filter(|i| is(*i, &Answer::Proved));
                    let names = others.map(|i| properties[i].name.clone());
                    *finding = Finding::Proved(names.collect());
                }
                // the run that shows it has no step
                Answer::Broken => *finding = Finding::Counterexample(Vec::new()),
                answer if !says_all(finding) => *finding = self.unproved(answer),
                _ => {}
            }
        }
        found
    }

    /// Why there is no proof.
    fn unproved(&self, answer: &Answer) -> Finding {
        let step = |witness: &Witness| {
            let shown = self.machine.observe.clone();
            let shown = shown.given(Given::State, &witness.state);
            format!("from `{}` the input `{}`", Shown(&shown), witness.input)
        };
        let (why, at) = match answer {
            Answer::Step(witness) => {
                let step = step(witness);
                let why = format!("{step} leads to where it does not hold. {UNKNOWN}");
                (why, Place::default())
            }
            Answer::Range(witness, span) => {
                let step = step(witness);
                let why = format!("{step} makes a number that is no `Int`. {UNKNOWN}");
                (why, Place(Some(*span)))
            }
            Answer::Needs(name) => {
                let why = format!("it follows only with `{name}`, which has no proof");
                (why, Place::default())
            }
            Answer::Unsupported(why) => (format!("the prover does not read {}", why.what), why.at),
            _ => {
                let why = "the search for a proof took too long";
                (why.to_owned(), Place::default())
            }
        };
        Finding::Unproved(why, at)
    }
}
