//! What runs again after an edit and what does not.

use super::{
    Files, Fingerprint, Graph, Label, Number, Odd, Query, Reads, Stopped, Text, Words, asked,
    providers, ran,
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

/// The words of a file, told apart by comparing them, for a reader that
/// looks at them once more unrecorded.
struct Compared;

impl Query<Files> for Compared {
    type Value = Vec<String>;
    const NAME: &'static str = "compared";
    const VERSION: u32 = 1;
    const COMPARED: bool = true;

    fn run(reads: &Reads<'_, Files>, key: &str) -> Result<Vec<String>, Stopped> {
        reads.get::<Words>(key).map(|words| words.to_vec())
    }

    // the order of the words does not count
    fn same(before: &Vec<String>, now: &Vec<String>) -> bool {
        let sorted = |words: &Vec<String>| {
            let mut words = words.clone();
            words.sort();
            words
        };
        sorted(before) == sorted(now)
    }

    fn fingerprint(_: &Vec<String>) -> Option<Fingerprint> {
        panic!("a graph in memory hashes no value that it compares")
    }
}

struct Count;

impl Query<Files> for Count {
    type Value = (usize, String);
    const NAME: &'static str = "count";
    const VERSION: u32 = 1;

    fn run(reads: &Reads<'_, Files>, key: &str) -> Result<(usize, String), Stopped> {
        let count = reads.get::<Compared>(key)?.len();
        Ok((count, reads.peek::<Compared>("other")?.join(" ")))
    }

    fn fingerprint((count, _): &(usize, String)) -> Option<Fingerprint> {
        Some(Fingerprint::of(&count.to_le_bytes()))
    }
}

#[test]
fn compared_values_stop_a_change_and_a_peek_is_no_read() {
    let ask = |graph: &mut Graph, files: &Files| {
        let all = providers().with::<Compared>().with::<Count>();
        let engine = graph.begin(all);
        let count = engine.ask(files, None).get::<Count>("a");
        (count.expect("an answer").0, ran(graph))
    };
    let mut graph = Graph::default();
    let files = Files::of(&[("a", "one two"), ("other", "x")]);
    let first = [
        "words a",
        "compared a",
        "words other",
        "compared other",
        "count a",
    ];
    assert_eq!(ask(&mut graph, &files), (2, first.map(String::from).into()));
    let files = files.with("a", "two one");
    assert_eq!(ask(&mut graph, &files).1, ["words a", "compared a"]);
    assert_eq!(
        graph.reads_of("count", "a").map(|reads| reads.len()),
        Some(1)
    );
    assert_eq!(ask(&mut graph, &files.with("other", "y")).1, [""; 0]);
    let files = files.with("a", "two one three");
    assert_eq!(ask(&mut graph, &files).0, 3);
}

#[test]
fn a_graph_forgets_the_answers_it_is_told_to() {
    let files = Files::of(&[("a", "1"), ("b", "2")]);
    let mut graph = Graph::default();
    asked::<Number>(&mut graph, &files, "a");
    asked::<Number>(&mut graph, &files, "b");
    graph.retain(|_, key| key == "a");
    assert_eq!(graph.keys_of("number"), ["a"]);
    asked::<Number>(&mut graph, &files, "a");
    assert_eq!(ran(&graph), [""; 0]);
    asked::<Number>(&mut graph, &files, "b");
    assert_eq!(ran(&graph), ["words b", "number b"]);
}

#[cfg(feature = "native-project")]
mod saved {
    use super::super::{Providers, Shelf};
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
    fn a_text_that_comes_back_takes_its_earlier_answers() {
        let shelf = Shelf::default();
        let of = |a: &str| Files::of(&[("a", a), ("sum", "+ a")]);
        let mut graph = Graph::default();
        let mut ask = |a: &str| {
            graph = reopened(&graph);
            let answer = kept::<Number>(&mut graph, &shelf, providers(), &of(a), "sum");
            (answer, ran(&graph))
        };
        let all = ["words a", "number a", "number sum"];
        assert_eq!(ask("1").0, 1);
        for text in ["2", "3", "4"] {
            assert_eq!(ask(text).1, all, "a new text");
        }
        // the last answer and the three before it stay, whichever comes back
        for text in ["1", "3", "2", "4", "4"] {
            assert_eq!(ask(text), (text.parse().expect("a number"), Vec::new()));
        }
        // a fifth takes the place of the one longest unused
        ask("5");
        assert_eq!(ask("3").1, Vec::<String>::new());
        assert_eq!(ask("1").1, all);
        shelf.0.lock().expect("a shelf").clear();
        assert_eq!(ask("3"), (3, vec!["number a".into(), "number sum".into()]));
    }

    #[test]
    fn a_graph_starts_from_the_answers_of_two_others() {
        let one = Files::of(&[("lib", "1"), ("main", "+ lib")]);
        let two = Files::of(&[("own", "2"), ("lib", "1"), ("main", "+ own lib")]);
        let shelf = Shelf::default();
        let of = |files: &Files| {
            let mut graph = Graph::default();
            kept::<Number>(&mut graph, &shelf, providers(), files, "main");
            reopened(&graph)
        };
        let mut both = of(&two);
        both.adopt(of(&one));
        for (files, number) in [(&two, 3), (&one, 1), (&two, 3)] {
            let found = kept::<Number>(&mut both, &shelf, providers(), files, "main");
            assert_eq!((found, ran(&both)), (number, Vec::<String>::new()));
            both = reopened(&both);
        }
    }

    #[test]
    fn an_answer_that_both_graphs_have_takes_one_place() {
        let shelf = Shelf::default();
        let ask = |graph: &mut Graph, text: &str| {
            let files = Files::of(&[("a", text)]);
            let found = kept::<Number>(graph, &shelf, providers(), &files, "a");
            assert_eq!(found.to_string(), text);
        };
        let of = |texts: [&str; 3]| {
            let mut graph = Graph::default();
            for text in texts {
                ask(&mut graph, text);
            }
            reopened(&graph)
        };
        let mut both = of(["3", "2", "1"]);
        both.adopt(of(["4", "3", "2"]));
        for text in ["4", "3", "2", "1"] {
            ask(&mut both, text);
            assert_eq!(ran(&both), [""; 0], "{text}");
        }
    }

    /// Parts of two graphs joined again and again: an answer that no one asks
    /// for is a step older each time, and one that is asked for is not.
    #[test]
    fn joined_graphs_keep_what_one_of_them_asks_for() {
        let files = Files::of(&[("a", "1"), ("b", "2")]);
        let mut first = Graph::default();
        asked::<Number>(&mut first, &files, "b");
        let mut joined = first.save();
        for step in 0..=15 {
            let mut graph = Graph::default();
            asked::<Number>(&mut graph, &files, "a");
            let mut all = Graph::restore(&graph.save()).expect("a saved graph");
            all.adopt(Graph::restore(&joined).expect("a saved graph"));
            joined = all.save();
            let all = Graph::restore(&joined).expect("a saved graph");
            assert_eq!(all.reads_of(Number::NAME, "b").is_some(), step < 15);
            assert!(all.reads_of(Number::NAME, "a").is_some());
        }
    }

    #[test]
    fn a_part_of_a_graph_is_what_its_queries_read() {
        let files =
            Files::of(&[("own", "2"), ("lib", "+ deep"), ("deep", "1")]).with("main", "+ own lib");
        let mut graph = Graph::default();
        asked::<Number>(&mut graph, &files, "main");
        let part = graph.save_of(|query, key| query == Number::NAME && key == "lib");
        let part = Graph::restore(&part).expect("a saved graph");
        for (key, kept) in [
            ("lib", true),
            ("deep", true),
            ("own", false),
            ("main", false),
        ] {
            assert_eq!(part.reads_of(Number::NAME, key).is_some(), kept, "{key}");
        }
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

#[test]
fn only_an_answer_that_stands_is_given_without_work() {
    let files = Files::of(&[("a", "+ b c"), ("b", "1"), ("c", "2")]);
    let mut graph = Graph::default();
    let engine = graph.begin(providers());
    let first = engine.ask(&files, None).get::<Number>("a");
    assert_eq!(first.map(|sum| *sum), Ok(3));
    let standing = |graph: &mut Graph, files: &Files| {
        let engine = graph.begin(providers());
        let answer = engine.ask(files, None).standing().get::<Number>("a");
        let answer = answer.map(|sum| *sum);
        let worked = engine.ask(files, None).get::<Number>("a").map(|sum| *sum);
        (answer, worked)
    };
    assert_eq!(standing(&mut graph, &files), (Ok(3), Ok(3)));
    let other = files.with("c", "5");
    assert_eq!(
        standing(&mut graph, &other),
        (Err(Stopped::Unsettled), Ok(6)),
        "what is refused is asked again and worked out"
    );
    assert_eq!(standing(&mut graph, &other), (Ok(6), Ok(6)));
}
