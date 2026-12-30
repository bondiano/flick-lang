//! What an editor shows of a `machine` block and of the names it gives.

use flick_core::ide::Ide;
use flick_core::project;
use flick_core::source::SourceMap;

use crate::machines::project_of;

const LAMP: &str =
    "module App.Lamp exposing (Event(..), Phase(..), State, initial, observe, paths, step)

import Machine exposing (plugin machine)

machine Lamp {
  data { hours : Int; colour : String }
  initial Off { hours = 0; colour = \"white\" }
  state Off | On
  event Toggle | Wait { long : Int }

  on Off + Toggle -> On
  on On + Toggle -> Off { hours = data.hours + 1 }
  on On + Wait { long } when long > data.hours -> stay
  otherwise reject
}
";

const ROOM: &str = "module App.Room exposing (lit)

import App.Lamp as Lamp

let lit = Lamp.step Lamp.initial Lamp.Toggle
";

#[test]
fn a_block_and_the_names_it_gives_are_explained() {
    let mut sources = SourceMap::default();
    let (host, project, roots) = project_of(&[("Lamp", LAMP), ("Room", ROOM)], &mut sources);
    let analysis = project::analyze(&host, &mut sources, Some(&project), &roots);
    let ide = Ide {
        analysis: &analysis,
        sources: &sources,
    };
    let at = |module: &str, needle: &str, nth: usize| {
        let file = analysis.module(module).expect("a module").file;
        let text = &sources.get(file).text;
        let found = text.match_indices(needle).nth(nth).expect("the place").0;
        (file, u32::try_from(found).expect("an offset"))
    };
    let hover = |module: &str, needle: &str, nth: usize| {
        let (file, offset) = at(module, needle, nth);
        ide.hover(file, offset).map_or_else(String::new, |h| h.0)
    };

    // a state in a rule: its declaration and where it leads
    let state = hover("App.Lamp", "On +", 0);
    assert!(state.contains("state On"), "{state}");
    assert!(state.contains("`Wait` → `On`"), "{state}");
    // the user's own code keeps its types
    let field = hover("App.Lamp", "hours + 1", 0);
    assert!(field.contains("hours : Int"), "{field}");
    let bound = hover("App.Lamp", "long > ", 0);
    assert!(bound.contains("long : Int"), "{bound}");
    // names another module takes from the block
    let step = hover("App.Room", "step", 0);
    assert!(
        step.contains("Machine.Decision") || step.contains("Decision State"),
        "{step}"
    );
    let event = hover("App.Room", "Toggle", 0);
    assert!(event.contains("Toggle : Event"), "{event}");

    let labels = |needle: &str, nth: usize, dotted: bool| {
        let (file, offset) = at("App.Lamp", needle, nth);
        let end = offset + u32::try_from(needle.len()).expect("short");
        let found = ide.complete(file, end, dotted).into_iter();
        let mut labels: Vec<String> = found.map(|c| c.label).collect();
        labels.sort();
        labels.join(" ")
    };
    assert_eq!(labels("Off + ", 0, false), "Toggle Wait");
    assert_eq!(labels("= data", 0, true), "colour hours");
}
