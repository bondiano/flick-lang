//! What runs again after an edit and what does not.

use std::cell::Cell;

use super::{
    Files, Fingerprint, Graph, Kind, Label, Number, Odd, Providers, Query, Reads, Shelf, Stopped,
    Text, Words, asked, providers, ran,
};

#[test]
fn an_unchanged_revision_runs_nothing_and_an_edit_runs_its_readers() {
    let files = Files::of(&[("a", "1"), ("b", "2"), ("c", "3"), ("sum", "+ a b")]);
    let mut graph = Graph::default();
    assert_eq!(asked::<Number>(&mut graph, &files, "sum"), 3);
    assert_eq!(
        ran(&graph),
        [
            "words sum",
            "words a",
            "number a",
            "words b",
            "number b",
            "number sum"
        ]
    );
    assert_eq!(asked::<Number>(&mut graph, &files, "sum"), 3);
    assert_eq!(ran(&graph), [""; 0]);
    // no one asked about `c`, before or after its edit
    let files = files.with("c", "5").with("b", "4");
    assert_eq!(asked::<Number>(&mut graph, &files, "sum"), 5);
    assert_eq!(ran(&graph), ["words b", "number b", "number sum"]);
    let because = graph.ran().pop().expect("the sum ran").because;
    assert_eq!(because, Some(("number".into(), "b".into())));
}

#[test]
fn an_equal_answer_stops_the_change_and_keeps_its_revision() {
    let files = Files::of(&[("a", "1"), ("sum", "+ a")]);
    let mut graph = Graph::default();
    assert_eq!(asked::<Label>(&mut graph, &files, "sum"), "sum is odd");
    // the text is another, its words are the same
    let files = files.with("a", " 1 ");
    assert_eq!(asked::<Label>(&mut graph, &files, "sum"), "sum is odd");
    assert_eq!(ran(&graph), ["words a"]);
    // the number is another, whether it is odd is the same
    let files = files.with("a", "3");
    assert_eq!(asked::<Label>(&mut graph, &files, "sum"), "sum is odd");
    assert_eq!(
        ran(&graph),
        ["words a", "number a", "number sum", "odd sum"]
    );
    let changed = |query: &str| {
        let state = graph.lock();
        let node = (state.nodes.iter())
            .find(|node| *node.key == *"sum" && *state.kinds[usize::from(node.kind)].0 == *query)
            .expect("an asked query");
        let answer = node.answer.as_ref().expect("an answer");
        (answer.changed, answer.verified)
    };
    assert_eq!(changed("number"), (3, 3));
    assert_eq!(changed("odd"), (1, 3), "it ran and said the same");
    assert_eq!(changed("label"), (1, 3));
}

#[test]
fn the_reads_after_the_first_change_are_not_looked_at() {
    let files = Files::of(&[
        ("flag", "0"),
        ("a", "10"),
        ("b", "20"),
        ("pick", "? flag a b"),
    ]);
    let mut graph = Graph::default();
    assert_eq!(asked::<Number>(&mut graph, &files, "pick"), 10);
    let of = |graph: &Graph| {
        (graph
            .reads_of(Number::NAME, "pick")
            .expect("an answer")
            .into_iter())
        .map(|(query, key)| format!("{query} {key}"))
        .collect::<Vec<_>>()
    };
    assert_eq!(of(&graph), ["words pick", "number flag", "number a"]);
    // the old branch is gone: reading it would show in what ran
    let files = files.with("flag", "1").without("a");
    assert_eq!(asked::<Number>(&mut graph, &files, "pick"), 20);
    assert_eq!(
        ran(&graph),
        [
            "words flag",
            "number flag",
            "words b",
            "number b",
            "number pick"
        ]
    );
    assert_eq!(of(&graph), ["words pick", "number flag", "number b"]);
    // it is no longer read, and the new branch is
    let files = files.with("a", "11");
    assert_eq!(asked::<Number>(&mut graph, &files, "pick"), 20);
    assert_eq!(ran(&graph), [""; 0]);
    let files = files.with("b", "21");
    assert_eq!(asked::<Number>(&mut graph, &files, "pick"), 21);
}

#[test]
fn branches_of_one_value_replace_the_reads_and_not_the_revision() {
    let files = Files::of(&[
        ("flag", "0"),
        ("a", "7"),
        ("b", "7"),
        ("pick", "? flag a b"),
    ]);
    let mut graph = Graph::default();
    assert!(asked::<Odd>(&mut graph, &files, "pick"));
    let files = files.with("flag", "1");
    assert!(asked::<Odd>(&mut graph, &files, "pick"));
    assert!(!ran(&graph).contains(&"odd pick".to_owned()));
    // an edit of the branch taken now is seen
    assert!(!asked::<Odd>(&mut graph, &files.with("b", "8"), "pick"));
}

#[test]
fn an_absent_file_is_an_answer_that_its_appearance_changes() {
    let files = Files::of(&[("sum", "+ a")]);
    let mut graph = Graph::default();
    assert_eq!(asked::<Number>(&mut graph, &files, "sum"), 0);
    assert_eq!(asked::<Number>(&mut graph, &files, "sum"), 0);
    assert_eq!(ran(&graph), [""; 0]);
    assert_eq!(asked::<Number>(&mut graph, &files.with("a", "4"), "sum"), 4);
    // an empty file is not an absent one
    let empty = Text::fingerprint(&Some(String::new()));
    assert_ne!(empty, Text::fingerprint(&None));
}

#[test]
fn a_query_wants_the_fingerprint_of_a_read_without_its_value() {
    struct Same;
    impl Query<Files> for Same {
        type Value = bool;
        const NAME: &'static str = "same";
        const VERSION: u32 = 1;
        fn run(reads: &Reads<'_, Files>, _: &str) -> Result<bool, Stopped> {
            Ok(reads.fingerprint::<Number>("a")? == reads.fingerprint::<Number>("b")?)
        }
        fn fingerprint(value: &bool) -> Option<Fingerprint> {
            Some(Fingerprint::of(&[u8::from(*value)]))
        }
    }
    let files = Files::of(&[("a", "1"), ("b", "1")]);
    let mut graph = Graph::default();
    let engine = graph.begin(providers().with::<Same>());
    assert_eq!(engine.ask(&files, None).get::<Same>(""), Ok(true.into()));
    let files = files.with("b", "2");
    let engine = graph.begin(providers().with::<Same>());
    assert_eq!(engine.ask(&files, None).get::<Same>(""), Ok(false.into()));
}

#[cfg(feature = "native-project")]
mod saved {
    use super::*;

    /// The graph a later process starts from.
    fn reopened(graph: &Graph) -> Graph {
        Graph::restore(&graph.save()).expect("a saved graph")
    }

    fn kept<Q: Query<Files, Value: Clone>>(
        graph: &mut Graph,
        shelf: &Shelf,
        providers: Providers<Files>,
        files: &Files,
        key: &str,
    ) -> Q::Value {
        let engine = graph.begin(providers).keep_in(shelf);
        let value = engine.ask(files, None).get::<Q>(key).expect("an answer");
        Q::Value::clone(&value)
    }

    #[test]
    fn another_process_validates_by_reads_and_loads_only_what_it_wants() {
        let files = Files::of(&[("a", "1"), ("b", "2"), ("sum", "+ a b"), ("top", "+ sum")]);
        let shelf = Shelf::default();
        let mut graph = Graph::default();
        assert_eq!(
            kept::<Number>(&mut graph, &shelf, providers(), &files, "top"),
            3
        );
        let mut graph = reopened(&graph);
        assert_eq!(
            kept::<Number>(&mut graph, &shelf, providers(), &files, "top"),
            3
        );
        assert_eq!(ran(&graph), [""; 0]);
        let values = graph
            .lock()
            .nodes
            .iter()
            .filter(|node| node.value.is_some())
            .count();
        assert_eq!(values, 4 + 1, "the texts and the one number asked for");
        // no event said that a file changed: its text does
        let mut graph = reopened(&graph);
        assert_eq!(
            kept::<Number>(
                &mut graph,
                &shelf,
                providers(),
                &files.with("a", "5"),
                "top"
            ),
            7
        );
        assert_eq!(
            ran(&graph),
            ["words a", "number a", "number sum", "number top"]
        );
    }

    #[test]
    fn a_lost_value_is_made_again_from_the_same_reads() {
        let files = Files::of(&[("a", "1"), ("sum", "+ a")]);
        let shelf = Shelf::default();
        let mut graph = Graph::default();
        kept::<Label>(&mut graph, &shelf, providers(), &files, "sum");
        shelf.0.lock().expect("a shelf").clear();
        let mut graph = reopened(&graph);
        assert_eq!(
            kept::<Number>(&mut graph, &shelf, providers(), &files, "sum"),
            1
        );
        assert_eq!(ran(&graph), ["number a", "number sum"]);
        // `Label` keeps no value for another process, its reader's or its own
        assert_eq!(
            kept::<Label>(&mut graph, &shelf, providers(), &files, "sum"),
            "sum is odd"
        );
        assert_eq!(ran(&graph), ["odd sum", "label sum"]);
    }

    #[test]
    fn a_provider_of_another_version_answers_again() {
        /// [`Number`] of a later compiler, which counts from one.
        struct Later;
        impl Query<Files> for Later {
            type Value = i64;
            const NAME: &'static str = Number::NAME;
            const VERSION: u32 = Number::VERSION + 1;
            fn run(reads: &Reads<'_, Files>, key: &str) -> Result<i64, Stopped> {
                let words = reads.get::<Words>(key)?;
                Ok(words[0].parse::<i64>().expect("a number") + 1)
            }
            fn fingerprint(value: &i64) -> Option<Fingerprint> {
                Number::fingerprint(value)
            }
        }
        let files = Files::of(&[("a", "1")]);
        let shelf = Shelf::default();
        let later = || {
            Providers::new()
                .with::<Text>()
                .with::<Words>()
                .with::<Later>()
        };
        let mut graph = Graph::default();
        assert_eq!(
            kept::<Number>(&mut graph, &shelf, providers(), &files, "a"),
            1
        );
        let mut graph = reopened(&graph);
        assert_eq!(kept::<Later>(&mut graph, &shelf, later(), &files, "a"), 2);
        assert_eq!(ran(&graph), ["number a"]);
        // and back: neither takes what the other answered
        let mut graph = reopened(&graph);
        assert_eq!(
            kept::<Number>(&mut graph, &shelf, providers(), &files, "a"),
            1
        );
        assert_eq!(ran(&graph), ["number a"]);
    }

    #[test]
    fn what_reads_a_volatile_query_stays_in_its_process() {
        struct Clock;
        impl Query<Files> for Clock {
            type Value = usize;
            const NAME: &'static str = "clock";
            const VERSION: u32 = 1;
            const KIND: Kind = Kind::Volatile;
            fn run(_: &Reads<'_, Files>, _: &str) -> Result<usize, Stopped> {
                thread_local!(static NOW: Cell<usize> = const { Cell::new(0) });
                Ok(NOW.replace(NOW.get() + 1) / 2)
            }
            fn fingerprint(value: &usize) -> Option<Fingerprint> {
                Some(Fingerprint::of(&value.to_le_bytes()))
            }
        }
        struct Dated;
        impl Query<Files> for Dated {
            type Value = usize;
            const NAME: &'static str = "dated";
            const VERSION: u32 = 1;
            fn run(reads: &Reads<'_, Files>, key: &str) -> Result<usize, Stopped> {
                reads.get::<Words>(key)?;
                reads.get::<Clock>("").map(|now| *now)
            }
            fn fingerprint(value: &usize) -> Option<Fingerprint> {
                Clock::fingerprint(value)
            }
        }
        let all = || providers().with::<Clock>().with::<Dated>();
        let (files, shelf) = (Files::of(&[("a", "1")]), Shelf::default());
        let mut graph = Graph::default();
        assert_eq!(kept::<Dated>(&mut graph, &shelf, all(), &files, "a"), 0);
        assert_eq!(kept::<Dated>(&mut graph, &shelf, all(), &files, "a"), 0);
        assert_eq!(ran(&graph), ["clock "], "the same time: its reader stays");
        assert_eq!(kept::<Dated>(&mut graph, &shelf, all(), &files, "a"), 1);
        let graph = reopened(&graph);
        assert_eq!(graph.reads_of("dated", "a"), None);
        assert_eq!(
            graph.reads_of("words", "a").map(|reads| reads.len()),
            Some(1)
        );
    }

    #[test]
    fn a_query_no_one_asks_for_leaves_after_a_while() {
        let files = Files::of(&[("a", "1"), ("b", "2")]);
        let mut graph = Graph::default();
        asked::<Number>(&mut graph, &files, "b");
        let mut graph = reopened(&graph);
        for _ in 0..15 {
            asked::<Number>(&mut graph, &files, "a");
            graph = reopened(&graph);
        }
        assert!(graph.reads_of("number", "b").is_some());
        asked::<Number>(&mut graph, &files, "a");
        let graph = reopened(&graph);
        assert_eq!(graph.reads_of("number", "b"), None);
        assert!(graph.reads_of("number", "a").is_some());
    }

    #[test]
    fn bytes_that_are_not_a_whole_graph_are_none() {
        let files = Files::of(&[("flag", "1"), ("a", "1"), ("pick", "? flag a flag")]);
        let mut graph = Graph::default();
        kept::<Number>(&mut graph, &Shelf::default(), providers(), &files, "pick");
        let bytes = graph.save();
        assert!(Graph::restore(&bytes).is_some());
        for len in 0..bytes.len() {
            assert!(Graph::restore(&bytes[..len]).is_none(), "cut at {len}");
        }
        let mut longer = bytes;
        longer.push(0);
        assert!(Graph::restore(&longer).is_none());
    }
}
