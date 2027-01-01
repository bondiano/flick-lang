//! Histories of edits, each step compared with a graph that knows nothing.
//! A history that shows a difference is cut to the fewest steps that do.

use super::{
    Files, Fingerprint, Graph, Label, Number, Odd, Providers, Query, Reads, Shelf, Stopped, Text,
    Words, providers,
};

/// One step of a history: an edit, or something that happens to the graph.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Step {
    Write(String, String),
    Remove(String),
    /// The files as they were so many steps ago.
    Undo(usize),
    /// The next steps are of another process.
    Reopen,
    /// Values another process evicted.
    Evict,
}

/// A generator of numbers from a seed, the same on every host.
struct Dice(u64);

impl Dice {
    fn below(&mut self, sides: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % sides as u64).expect("a small number")
    }

    fn file(&mut self) -> String {
        format!("f{}", self.below(7))
    }

    fn step(&mut self) -> Step {
        match self.below(12) {
            0 => Step::Remove(self.file()),
            1 | 2 => Step::Undo(1 + self.below(4)),
            3 => Step::Reopen,
            4 => Step::Evict,
            5..=7 => Step::Write(self.file(), self.below(4).to_string()),
            8 => Step::Write(self.file(), format!(" {}  ", self.below(4))),
            9 => {
                let (flag, zero, other) = (self.file(), self.file(), self.file());
                Step::Write(self.file(), format!("? {flag} {zero} {other}"))
            }
            _ => Step::Write(self.file(), format!("+ {} {}", self.file(), self.file())),
        }
    }
}

/// What a request for the label of a file says. Where files read each other
/// in a circle only that is compared: which of them closes it depends on
/// where the request came in. With `ahead` every label is settled before.
fn said(
    graph: &mut Graph,
    shelf: Option<&Shelf>,
    all: Providers<Files>,
    files: &Files,
    key: &str,
    ahead: bool,
) -> (String, i64) {
    let engine = graph.begin(all);
    let engine = match shelf {
        Some(shelf) => engine.keep_in(shelf),
        None => engine,
    };
    if ahead {
        let all: Vec<String> = (0..7).map(|n| format!("f{n}")).collect();
        engine.settle::<Label>(files, all.iter().map(String::as_str));
    }
    let reads = engine.ask(files, None);
    let circle = |stopped| match stopped {
        Stopped::Cycle(_) => "a circle".to_owned(),
        Stopped::Cancelled | Stopped::Unsettled => panic!("an answer was wanted"),
    };
    let standing = engine.ask(files, None).standing().get::<Label>(key);
    let label = reads
        .get::<Label>(key)
        .map_or_else(circle, |label| label.to_string());
    if let Ok(standing) = standing {
        assert_eq!(standing.to_string(), label, "it stood without a run");
    }
    (label, reads.get::<Number>(key).map_or(0, |number| *number))
}

/// The first step after which the graph kept through `steps` says something
/// else than a new one, with what they say.
fn differs(steps: &[Step], all: fn() -> Providers<Files>) -> Option<(usize, String)> {
    let mut history = vec![Files::default()];
    let (mut graph, shelf) = (Graph::default(), Shelf::default());
    for (at, step) in steps.iter().enumerate() {
        let now = history.last().expect("the start");
        let next = match step {
            Step::Write(file, text) => now.with(file, text),
            Step::Remove(file) => now.without(file),
            Step::Undo(back) => history[history.len().saturating_sub(1 + back)].clone(),
            Step::Reopen => {
                #[cfg(feature = "native-project")]
                {
                    graph = Graph::restore(&graph.save()).expect("a saved graph");
                }
                now.clone()
            }
            Step::Evict => {
                shelf.0.lock().expect("a shelf").clear();
                now.clone()
            }
        };
        // the last file is asked about at every third step only: a revision
        // that does not ask leaves its answer as it is
        for n in (0..7).filter(|n| *n != 6 || at % 3 == 0) {
            let key = format!("f{n}");
            let ahead = (at + n) % 2 == 0;
            let kept = said(&mut graph, Some(&shelf), all(), &next, &key, ahead);
            let new = said(&mut Graph::default(), None, all(), &next, &key, false);
            if kept != new {
                return Some((
                    at,
                    format!("{key}: kept {kept:?}, new {new:?}, files {next:?}"),
                ));
            }
        }
        history.push(next);
    }
    None
}

/// `steps` with the edits that each [`Step::Undo`] amounts to in its place, so
/// that a step means the same without those before it.
fn spelled_out(steps: &[Step]) -> Vec<Step> {
    let mut history = vec![Files::default()];
    let mut out = Vec::new();
    for step in steps {
        let now = history.last().expect("the start").clone();
        let mut next = now.clone();
        match step {
            Step::Write(file, text) => next = now.with(file, text),
            Step::Remove(file) => next = now.without(file),
            Step::Undo(back) => {
                next.clone_from(&history[history.len().saturating_sub(1 + back)]);
                let gone = now.0.keys().filter(|file| !next.0.contains_key(*file));
                out.extend(gone.map(|file| Step::Remove(file.clone())));
                let written = next
                    .0
                    .iter()
                    .filter(|(file, text)| now.0.get(*file) != Some(text));
                out.extend(written.map(|(file, text)| Step::Write(file.clone(), text.clone())));
            }
            Step::Reopen | Step::Evict => {}
        }
        if !matches!(step, Step::Undo(_)) {
            out.push(step.clone());
        }
        history.push(next);
    }
    out
}

/// The fewest of `steps` that still show a difference.
fn shortest(steps: &[Step], all: fn() -> Providers<Files>) -> Vec<Step> {
    let mut steps = spelled_out(steps);
    if let Some((last, _)) = differs(&steps, all) {
        steps.truncate(last + 1);
    }
    let mut at = 0;
    while at < steps.len() {
        let mut fewer = steps.clone();
        fewer.remove(at);
        if differs(&fewer, all).is_some() {
            (steps, at) = (fewer, 0);
        } else {
            at += 1;
        }
    }
    steps
}

fn history(seed: u64) -> Vec<Step> {
    let mut dice = Dice(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    (0..60).map(|_| dice.step()).collect()
}

#[test]
fn a_kept_graph_says_what_a_new_one_says_through_any_history() {
    for seed in 1..=150 {
        let steps = history(seed);
        if differs(&steps, providers).is_some() {
            let steps = shortest(&steps, providers);
            let (at, why) = differs(&steps, providers).expect("it still differs");
            panic!("seed {seed}, step {at} of {steps:#?}\n{why}");
        }
    }
}

/// [`Number`] with a read the graph does not see: of the file that a sum
/// names first.
struct Blind;

impl Query<Files> for Blind {
    type Value = i64;
    const NAME: &'static str = Number::NAME;
    const VERSION: u32 = 1;

    fn run(reads: &Reads<'_, Files>, key: &str) -> Result<i64, Stopped> {
        let words = reads.get::<Words>(key)?;
        let unseen = |file: &String| {
            let text = reads.context.0.get(file);
            text.and_then(|text| text.trim().parse::<i64>().ok())
                .unwrap_or(0)
        };
        Ok(match &words[..] {
            [plus, first, ..] if plus == "+" => unseen(first),
            [written] => written.parse().unwrap_or(0),
            _ => 0,
        })
    }

    fn fingerprint(value: &i64) -> Option<Fingerprint> {
        Number::fingerprint(value)
    }
}

/// [`Label`] and what it reads, of [`Blind`] numbers.
fn blind() -> Providers<Files> {
    (Providers::new().with::<Text>().with::<Words>())
        .with::<Blind>()
        .with::<Odd>()
        .with::<Label>()
}

#[test]
fn a_read_no_one_records_is_found_and_the_history_cut_to_what_shows_it() {
    let found = (1..=20).find(|&seed| differs(&history(seed), blind).is_some());
    let steps = shortest(&history(found.expect("a history that shows it")), blind);
    let (at, why) = differs(&steps, blind).expect("it still differs");
    // a sum, and an edit of the file it names: nothing else is needed
    assert_eq!((steps.len(), at), (2, 1), "{steps:?} {why}");
    let [Step::Write(_, sum), Step::Write(named, _)] = &steps[..] else {
        panic!("{steps:?}");
    };
    assert!(sum.starts_with(&format!("+ {named}")), "{steps:?}");
}
