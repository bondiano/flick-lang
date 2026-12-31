//! What a module of TLA+ keeps of the graph that Flick walked: states that
//! look alike, steps to the same state and what a step asks for.

use flick_core::project::{Descriptions, KnownSpec};
use flick_core::source::SourceMap;
use flick_explore::tla::{Exported, Map};

use crate::charts::changed;
use crate::machines::compiled;

/// `Left` and `Right` do the same. The number that they count does not show,
/// and `Report` leaves the state as it is.
pub const BELL: &str = "module App.Upload exposing (..)

import Machine exposing (Decision(..))

type Phase = Quiet | Loud
type State = Make Phase Int
type Event = Left | Right | Report | Set { on : Bool }
type Command = Told Int | Rang

next : Phase -> Int -> State
let next phase n = if n >= 2 then Make Loud 0 else Make phase n

step : State -> Event -> Decision State Command Never
let step state event = match (state, event) with
  | (Make phase n, Left) -> Accepted (next phase (n + 1)) []
  | (Make phase n, Right) -> Accepted (next phase (n + 1)) []
  | (_, Report) -> Accepted state [Told 1, Told 1, Rang]
  | (Make phase _, Set { on }) -> Accepted (next phase (if on then 1 else 0)) []

let model = Machine.make { initial = Make Quiet 0; step; observe = fun (Make phase _) -> { phase } }
let machine = Machine.checked { model; publish = true }
";

pub const RULES: &str = "module App.Rules exposing (..)

import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

spec Rules for Upload {
  invariant \"told twice\" on before, event, after, commands =
    commands == [] || before.phase == after.phase

  temporal \"it rings\" = eventually state.phase == Upload.Loud

  fairness weak Left

  explore bounded { max_depth 9 }
}
";

fn exported(machine: &str, rules: &str) -> Result<Exported, String> {
    let mut sources = SourceMap::default();
    let compilation = compiled(&[("Upload", machine), ("Rules", rules)], &mut sources);
    let code = Descriptions::new(&compilation.modules);
    let (machines, specs) = (code.machines(), code.specs());
    let mut reader = code.reader();
    let known = KnownSpec::new(&machines, &mut reader, &specs[0]).map_err(|why| why.what)?;
    let (described, exported) = known.exported(&mut reader, &sources)?;
    assert_eq!(exported.map.system, described.digest);
    Ok(exported)
}

#[test]
fn a_module_keeps_what_a_state_does_not_show() {
    let first = exported(BELL, RULES).expect("a module");
    insta::assert_snapshot!(format!("{}\n{}", first.module, first.config));
    let map = &first.map;
    assert_eq!((map.states, map.steps, map.max_depth), (4, 20, None));
    assert!(map.sampled.is_empty() && map.left.is_empty());

    let text = serde_json::to_string(map).expect("JSON");
    assert_eq!(serde_json::from_str::<Map>(&text).ok(), Some(map.clone()));
    let again = exported(BELL, RULES).expect("a module");
    assert_eq!((&again.module, &again.map), (&first.module, map));
}

/// The commands of a step are a sequence.
#[test]
fn another_order_of_the_commands_is_another_module() {
    let first = exported(BELL, RULES).expect("a module").map;
    let turned = changed(BELL, "[Told 1, Told 1, Rang]", "[Told 1, Rang, Told 1]");
    let turned = exported(&turned, RULES).expect("a module").map;
    assert_eq!((turned.states, turned.steps), (first.states, first.steps));
    assert_ne!(turned.graph, first.graph);
    assert_ne!(turned.text, first.text);
}

fn left(map: &Map) -> Vec<&str> {
    map.left.iter().map(|one| &*one.property).collect()
}

#[test]
fn a_part_of_the_graph_says_so_or_is_refused() {
    let short = changed(RULES, "max_depth 9", "max_depth 1");
    let short = exported(BELL, &short).expect("a module").map;
    assert_eq!(short.max_depth, Some(1));
    assert_eq!(left(&short), ["it rings"]);

    let number = changed(BELL, "on : Bool", "on : Int");
    let number = changed(&number, "(if on then 1 else 0)", "on");
    let domain = "max_depth 9\n    event_domain Set.on = [0, 1]\n ";
    let some = changed(RULES, "{ max_depth 9", &format!("{{\n    {domain}"));
    let some = exported(&number, &some).expect("a module").map;
    assert_eq!(some.sampled[0].field, "Set.on");
    assert_eq!(left(&some), ["it rings"]);

    let few = changed(RULES, "max_depth 9", "max_states 2");
    let why = exported(BELL, &few).map(|_| ()).expect_err("a part");
    assert!(why.contains("max_states"), "{why}");
}
