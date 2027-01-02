//! Several requests at a time: one run for all that ask, circles, requests
//! that stop, and revisions beside each other.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Barrier};
use std::thread;

use super::{
    Files, Fingerprint, Graph, Number, Odd, Providers, Query, Reads, Stopped, Text, Words, asked,
    providers, ran,
};
use crate::parallel::parallel;
use crate::query::Engine;

/// Files, and what to do inside [`Held`] while it runs.
struct Watched {
    files: Files,
    runs: AtomicUsize,
    inside: Box<dyn Fn(usize) + Sync>,
}

/// The answers of `keys` in their order, asked for from as many threads as
/// there are cores.
fn at_once(
    engine: &Engine<'_, Files>,
    files: &Files,
    keys: &[&str],
) -> Vec<Result<Arc<i64>, Stopped>> {
    let places: Vec<usize> = (0..keys.len()).collect();
    parallel(&places, |at| {
        engine.ask(files, None).get::<Number>(keys[at])
    })
}

impl Watched {
    fn new(files: Files, inside: impl Fn(usize) + Sync + 'static) -> Self {
        Self {
            files,
            runs: AtomicUsize::new(0),
            inside: Box::new(inside),
        }
    }
}

/// A slow query of a file, that reads its text before and after the pause.
struct Held;

impl Query<Watched> for Held {
    type Value = String;
    const NAME: &'static str = "held";
    const VERSION: u32 = 1;

    fn run(reads: &Reads<'_, Watched>, key: &str) -> Result<String, Stopped> {
        let before = reads.get::<Source>(key)?;
        (reads.context.inside)(reads.context.runs.fetch_add(1, Ordering::SeqCst));
        let after = reads.get::<Source>("other")?;
        Ok(format!("{before} {after}"))
    }

    fn fingerprint(value: &String) -> Option<Fingerprint> {
        Some(Fingerprint::of(value.as_bytes()))
    }
}

struct Source;

impl Query<Watched> for Source {
    type Value = String;
    const NAME: &'static str = "source";
    const VERSION: u32 = 1;
    const KIND: super::Kind = super::Kind::Input;

    fn run(reads: &Reads<'_, Watched>, key: &str) -> Result<String, Stopped> {
        Ok(reads.context.files.0.get(key).cloned().unwrap_or_default())
    }

    fn fingerprint(value: &String) -> Option<Fingerprint> {
        Some(Fingerprint::of(value.as_bytes()))
    }
}

fn held() -> Providers<Watched> {
    Providers::new().with::<Source>().with::<Held>()
}

#[test]
fn threads_that_ask_at_once_share_one_run() {
    const ASKING: usize = 8;
    let files = Files::of(&[("a", "one"), ("other", "two")]);
    let watched = Watched::new(files, |_| thread::yield_now());
    let mut graph = Graph::default();
    let engine = graph.begin(held());
    let start = Barrier::new(ASKING);
    let answers: Vec<Arc<String>> = thread::scope(|scope| {
        let asking: Vec<_> = (0..ASKING)
            .map(|_| {
                scope.spawn(|| {
                    start.wait();
                    engine
                        .ask(&watched, None)
                        .get::<Held>("a")
                        .expect("an answer")
                })
            })
            .collect();
        asking
            .into_iter()
            .map(|asked| asked.join().expect("no panic"))
            .collect()
    });
    assert_eq!(watched.runs.load(Ordering::SeqCst), 1);
    assert!(
        answers
            .iter()
            .all(|answer| Arc::ptr_eq(answer, &answers[0]))
    );
}

#[test]
fn a_thread_sleeps_until_the_query_it_waits_for_settles() {
    let files = Files::of(&[("a", "one"), ("other", "two")]);
    let (reached, go) = (Arc::new(Barrier::new(2)), Arc::new(Barrier::new(2)));
    let watched = {
        let (reached, go) = (Arc::clone(&reached), Arc::clone(&go));
        Watched::new(files, move |_| {
            reached.wait();
            go.wait();
        })
    };
    let mut graph = Graph::default();
    let engine = graph.begin(held());
    let ask = || engine.ask(&watched, None).get::<Held>("a");
    thread::scope(|scope| {
        let runs = scope.spawn(ask);
        reached.wait();
        let waits = scope.spawn(ask);
        while engine.graph.lock().settles.is_empty() {
            thread::yield_now();
        }
        for n in 0..100 {
            let other = engine.ask(&watched, None).get::<Source>(&format!("{n}"));
            assert!(other.is_ok());
        }
        go.wait();
        for asked in [runs, waits] {
            assert!(asked.join().expect("no panic").is_ok());
        }
    });
    let state = engine.graph.lock();
    // the system may wake a thread for nothing now and then
    assert!(state.woken < 10, "woken {} times", state.woken);
    assert!(state.settles.is_empty());
}

#[test]
fn queries_that_read_each_other_say_so_on_one_thread_and_on_two() {
    let circle = Files::of(&[("a", "+ b"), ("b", "+ a"), ("self", "+ self"), ("c", "3")]);
    let mut graph = Graph::default();
    let engine = graph.begin(providers());
    let names = |stopped: Stopped| match stopped {
        Stopped::Cycle(path) => path.into_iter().map(|(_, key)| key).collect::<Vec<_>>(),
        Stopped::Cancelled | Stopped::Unsettled => panic!("an answer was wanted"),
    };
    let one = engine
        .ask(&circle, None)
        .get::<Number>("self")
        .expect_err("a circle");
    assert_eq!(names(one), ["self"]);
    for _ in 0..200 {
        for (key, answer) in ["a", "b"]
            .into_iter()
            .zip(at_once(&engine, &circle, &["a", "b"]))
        {
            // which one closes the circle depends on the threads; both are in it
            let mut met = names(answer.expect_err("a circle"));
            met.sort();
            assert_eq!(met, ["a", "b"], "asked for {key}");
        }
        // the same threads and nodes serve what is no circle
        assert_eq!(engine.ask(&circle, None).get::<Number>("c"), Ok(3.into()));
    }
    // nothing of the circle was kept
    let files = circle.with("b", "2");
    assert_eq!(asked::<Number>(&mut graph, &files, "a"), 2);
}

#[test]
fn a_cancelled_request_leaves_the_answer_to_the_others() {
    let files = Files::of(&[("a", "one"), ("other", "two")]);
    let stop = Arc::new(AtomicBool::new(false));
    let (reached, go) = (Arc::new(Barrier::new(2)), Arc::new(Barrier::new(2)));
    let watched = {
        let (reached, go) = (Arc::clone(&reached), Arc::clone(&go));
        // the first run pauses; the request that takes over does not
        Watched::new(files, move |run| {
            if run == 0 {
                reached.wait();
                go.wait();
            }
        })
    };
    let mut graph = Graph::default();
    let engine = graph.begin(held());
    thread::scope(|scope| {
        let cancelled = scope.spawn(|| engine.ask(&watched, Some(&stop)).get::<Held>("a"));
        reached.wait();
        let other = scope.spawn(|| engine.ask(&watched, None).get::<Held>("a"));
        stop.store(true, Ordering::Relaxed);
        go.wait();
        assert_eq!(cancelled.join().expect("no panic"), Err(Stopped::Cancelled));
        assert_eq!(
            *other.join().expect("no panic").expect("an answer"),
            "one two"
        );
    });
    assert_eq!(watched.runs.load(Ordering::SeqCst), 2);
    // a request that is stopped before it starts asks for nothing
    assert_eq!(
        engine.ask(&watched, Some(&stop)).get::<Held>("b"),
        Err(Stopped::Cancelled)
    );
    assert_eq!(watched.runs.load(Ordering::SeqCst), 2);
}

#[test]
fn a_provider_that_panics_leaves_its_query_open() {
    let files = Files::of(&[("a", "one"), ("other", "two")]);
    let watched = Watched::new(files, |run| assert!(run > 0, "the first run fails"));
    let mut graph = Graph::default();
    let engine = graph.begin(held());
    let ask = || engine.ask(&watched, None).get::<Held>("a");
    assert!(catch_unwind(AssertUnwindSafe(ask)).is_err());
    assert_eq!(*ask().expect("an answer"), "one two");
}

#[test]
fn any_order_of_the_threads_gives_the_answers_of_one() {
    // a fork and a join over a chain, asked for from the leaves and the top
    let mut files = Files::of(&[("n0", "1")]);
    for n in 1..60 {
        let text = format!("+ n{} n{}", n - 1, n / 2);
        files = files.with(
            &format!("n{n}"),
            &if n % 7 == 0 { format!("{n}") } else { text },
        );
    }
    let keys: Vec<String> = (0..60).map(|n| format!("n{n}")).collect();
    let (mut up, mut down): (Vec<&str>, Vec<&str>) = (
        keys.iter().map(String::as_str).collect(),
        keys.iter().rev().map(String::as_str).collect(),
    );
    let one: Vec<i64> = up
        .iter()
        .map(|key| asked::<Number>(&mut Graph::default(), &files, key))
        .collect();
    for round in 0..40 {
        up.rotate_left(round);
        down.rotate_left(round);
        for order in [&up, &down] {
            let mut graph = Graph::default();
            let engine = graph.begin(providers());
            for (key, answer) in order.iter().zip(at_once(&engine, &files, order)) {
                let n: usize = key[1..].parse().expect("a number");
                assert_eq!(*answer.expect("an answer"), one[n], "{key}");
            }
            let mut names = ran(&graph);
            names.sort();
            names.dedup();
            assert_eq!(names.len(), graph.ran().len() - 60, "each ran once");
        }
    }
    let _ = (Text::NAME, Words::NAME, Odd::NAME);
}
