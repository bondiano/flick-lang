//! Settling many answers at once, before they are asked for.

use super::{Files, Gave, Graph, Label, Number, Odd, Query, Text, ran};

/// Settles the labels of `keys` in a new revision of `graph`, and gives
/// those that stand.
fn standing(graph: &mut Graph, files: &Files, keys: &[&str]) -> Vec<String> {
    let engine = graph.begin(super::providers());
    engine.settle::<Label>(files, keys.iter().copied());
    (keys.iter())
        .filter_map(|key| engine.ask(files, None).standing().get::<Label>(key).ok())
        .map(|label| label.to_string())
        .collect()
}

/// The files that the last revision read and found as they were.
fn same_files(graph: &Graph) -> Vec<String> {
    let mut same: Vec<String> = (graph.ran().iter())
        .filter(|ran| ran.query == Text::NAME && ran.gave == Gave::Same)
        .map(|ran| ran.key.clone())
        .collect();
    same.sort();
    same
}

#[test]
fn what_an_edit_does_not_reach_stands_and_the_rest_does_not() {
    let files = Files::of(&[("a", "1"), ("b", "2"), ("sum", "+ a b"), ("c", "3")]);
    let mut graph = Graph::default();
    let all = ["sum", "b", "c", "absent"];
    assert!(standing(&mut graph, &files, &all).is_empty(), "no answers");
    for key in ["sum", "b", "c"] {
        super::asked::<Label>(&mut graph, &files, key);
    }
    let now = standing(&mut graph, &files.with("a", "4"), &all);
    assert_eq!(now, ["b is even", "c is odd"]);
    assert!(ran(&graph).is_empty(), "settling runs nothing");
}

#[test]
fn nothing_is_read_after_the_first_change() {
    let files = Files::of(&[("flag", "0"), ("f", "? flag a b"), ("a", "1"), ("b", "2")]);
    let mut graph = Graph::default();
    super::asked::<Label>(&mut graph, &files, "f");
    let now = standing(&mut graph, &files.with("flag", "1"), &["f"]);
    assert!(now.is_empty());
    assert_eq!(same_files(&graph), ["f"], "`a` is of the branch of before");
}

/// An answer whose value came back is found by a run, not by settling: what
/// it read is another answer for now.
#[test]
fn a_change_that_ends_on_the_way_is_left_to_a_request() {
    let files = Files::of(&[("a", "1")]);
    let mut graph = Graph::default();
    super::asked::<Label>(&mut graph, &files, "a");
    let files = files.with("a", "3");
    assert!(standing(&mut graph, &files, &["a"]).is_empty());
    assert_eq!(super::asked::<Label>(&mut graph, &files, "a"), "a is odd");
    assert_eq!(ran(&graph), ["words a", "number a", "odd a"]);
    assert!(super::asked::<Odd>(&mut graph, &files, "a"));
    assert_eq!(super::asked::<Number>(&mut graph, &files, "a"), 3);
}
