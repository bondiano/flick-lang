//! Names that a machine may give its parts, and what its graph calls them.

use flick_core::project::{FoundMachine, MachineSource, Range};
use flick_core::source::SourceMap;
use flick_spec::Graph;

use crate::machines::{interface, only};

const HEAD: &str = "import Machine exposing (plugin machine)\n\nmachine Door {\n";

/// The machine with these clauses in `App.Door`, which exposes `names`.
fn door(names: &str, before: &str, clauses: &str) -> String {
    format!("module App.Door exposing ({names})\n\n{before}{HEAD}{clauses}\n}}\n")
}

fn read(source: &str) -> FoundMachine {
    let found = only(&[("Door", source)], &mut SourceMap::default());
    let machine = found.machine.as_ref().expect("a description");
    if let Some(why) = machine.unsupported() {
        panic!("{}: {source}", why.what);
    }
    found
}

/// The code of the plugin has names of its own, and those of a block may be
/// the same.
#[test]
fn the_parts_of_a_machine_may_have_the_names_of_the_library() {
    const ENDLESS: &str = "  internal Tick\n  limits { queue = 1; microsteps = 2 }";
    for clauses in [
        // a completion, and a start with work
        "  initial On\n  state On {\n    initial Low\n    entry emit Beep\n    state Low\n  } | Off
  event Push\n  command Beep\n  completion Beep = Ok | Err\n  on On + Push -> Off\n  otherwise reject"
            .to_owned(),
        "  initial List\n  state List {\n    initial Some\n    state Some | None\n  } | Off
  event Push\n  command Beep\n  on Some + Push -> None emit Beep\n  otherwise reject"
            .to_owned(),
        format!(
            "  initial Result\n  state Result {{\n    initial Low\n    state Low\n  }}\n{ENDLESS}
  event Push\n  on Low + Push -> stay raise Tick\n  on Low + Tick -> stay raise Tick\n  otherwise reject"
        ),
        // a variable called as the record of the machine
        "  data { count : Int }\n  initial On { count = 0 }\n  state On {\n    initial Low\n    state Low
  }\n  event Push Int\n  on Low + Push data when data > 0 -> stay { count = data }\n  otherwise reject"
            .to_owned(),
        // a word of a clause that this machine has no use for
        "  data { raise : Int }\n  initial On { raise = 0 }\n  state On\n  event Push Int
  on On + Push raise -> stay { raise = raise }\n  otherwise reject"
            .to_owned(),
    ] {
        read(&door("..", "", &clauses));
    }
}

const NESTED: &str = "  initial Open
  state Open {
    initial Clean
    state Clean | Dirty
    on Clean + Edit -> Dirty emit Save
    on Dirty + Edit -> reject Busy
  } | Closed
  event Edit | Close
  command Save
  reason Busy
  on Open + Close -> Closed
  otherwise reject";

/// Each part of the path of a state is told or hidden by itself.
#[test]
fn an_interface_tells_the_states_inside_that_the_module_exports() {
    let graph = |names: &str| -> Graph {
        let source = door(names, "", NESTED);
        interface(&[("Door", &source)], "App.Door").machines[0]
            .graph
            .clone()
    };
    let ids = |graph: &Graph| -> Vec<String> {
        let all = graph.transitions.iter();
        all.map(|one| one.id.clone()).collect()
    };
    let shown = graph("Phase(..), Open(..), Event(..)");
    assert!(
        ids(&shown).contains(&"Open.Dirty+Close".to_owned()),
        "{shown:?}"
    );
    let inside = graph("Phase(..), Event(..)");
    assert!(
        ids(&inside).contains(&"Open._2+Close".to_owned()),
        "{inside:?}"
    );
    for (graph, names) in [
        (shown, &["Save", "Busy"][..]),
        (inside, &["Dirty", "Clean"]),
    ] {
        let text = serde_json::to_string(&graph).expect("JSON");
        for name in names {
            assert!(!text.contains(name), "`{name}` in {text}");
        }
    }
}

/// A state may hold a type with its own name, which is no state inside it.
#[test]
fn a_state_with_a_value_of_its_name_holds_no_states() {
    let found = read(&door(
        "..",
        "type Failed = Timeout | Lost deriving Eq, Show\n\n",
        "  initial Running\n  state Running | Failed Failed\n  event Fail Failed
  on Running + Fail why -> Failed why\n  otherwise reject",
    ));
    let machine = found.machine.expect("a description");
    assert_eq!(machine.phases, ["Running", "Failed"]);
}

/// The places are for the text that was read, in units of UTF-16; the graph
/// does not change with the layout.
#[test]
fn a_source_map_has_the_places_of_states_and_rules() {
    let source = door(
        "..",
        "",
        "  data { name : String }
  initial Open { name = \"\" }
  state Open {
    initial Clean
    state Clean | Dirty
    on Clean + Edit when data.name != \"é😀\" -> Dirty // 😀
  } | Closed
  event Edit | Close
  on Open + Close -> Closed
  otherwise reject",
    );
    let map = |text: &str| {
        let mut sources = SourceMap::default();
        let found = only(&[("Door", text)], &mut sources);
        let machine = found.machine.expect("a description");
        let map = MachineSource::new(&machine, &sources).expect("a map");
        (machine.graph(&|_| true), map)
    };
    let taken = |text: &str, range: &Range| -> String {
        let lines: Vec<Vec<u16>> = text.lines().map(|l| l.encode_utf16().collect()).collect();
        let (from, to) = (range.start, range.end);
        assert_eq!(from.line, to.line);
        let line = &lines[from.line as usize];
        String::from_utf16_lossy(&line[from.character as usize..to.character as usize])
    };
    let spaced = source.replace("    on Clean", "\n    // moved\n      on Clean");
    let (graph, before) = map(&source);
    let (same, after) = map(&spaced);
    assert_eq!(graph, same);
    assert_ne!(before.digest, after.digest);
    for (text, map) in [(&source, &before), (&spaced, &after)] {
        let rule = &map.rules["Open.Clean+Edit"];
        assert_eq!(
            taken(text, &rule.all),
            "on Clean + Edit when data.name != \"é😀\" -> Dirty"
        );
        let when = rule.when.as_ref().expect("a condition");
        assert_eq!(taken(text, when), "data.name != \"é😀\"");
        assert_eq!(map.rules["Open+Close"].when, None);
        let states = map.states.iter();
        let states: Vec<_> = states
            .map(|(name, at)| (&**name, taken(text, at)))
            .collect();
        let expected = [
            ("Closed", "Closed"),
            ("Open", "Open"),
            ("Open.Clean", "Clean"),
            ("Open.Dirty", "Dirty"),
        ];
        assert_eq!(states, expected.map(|(name, text)| (name, text.to_owned())));
    }
}
