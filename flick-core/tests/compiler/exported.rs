//! What a module of TLA+ keeps of the graph that Flick walked: states that
//! look alike, steps to the same state and what a step asks for.

use flick_core::project::{Descriptions, KnownSpec};
use flick_core::source::SourceMap;
use flick_explore::tla::{BEYOND, Exported, Map};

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
    exported_with(&[], machine, rules)
}

/// The same of a program with more modules.
fn exported_with(more: &[(&str, &str)], machine: &str, rules: &str) -> Result<Exported, String> {
    let mut sources = SourceMap::default();
    let modules = [more, &[("Upload", machine), ("Rules", rules)]].concat();
    let compilation = compiled(&modules, &mut sources);
    let code = Descriptions::new(&compilation.modules);
    let (machines, specs) = (code.machines(), code.specs());
    let mut reader = code.reader();
    let known = KnownSpec::new(&machines, &mut reader, &specs[0]).map_err(|why| why.what)?;
    let (described, exported, _) = known
        .exported(&mut reader, &sources)
        .map_err(|why| why.what)?;
    assert_eq!(exported.map.system, described.digest);
    Ok(exported)
}

/// The states and the steps in a module.
fn size(map: &Map) -> (usize, usize) {
    let table = map.table.as_ref().expect("a table");
    (table.states, table.steps)
}

#[test]
fn a_module_keeps_what_a_state_does_not_show() {
    let first = exported(BELL, RULES).expect("a module");
    insta::assert_snapshot!(format!("{}\n{}", first.module, first.config));
    let map = &first.map;
    assert_eq!((size(map), map.max_depth), ((4, 20), None));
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
    assert_eq!(size(&turned), size(&first));
    assert_ne!(turned.table, first.table);
    assert_ne!(turned.text, first.text);
}

/// `Left` and `Right` join the same states. A run that has to be fair to one of
/// them says which of them it took.
#[test]
fn a_step_that_has_to_be_fair_keeps_its_input() {
    let rules = "  invariant \"told twice\" on before, event, after, commands =
    commands == [] || before.phase == after.phase\n";
    let fair = changed(RULES, rules, "");
    let free = changed(&fair, "  fairness weak Left\n", "");
    let keeps = |rules: &str| {
        let of = exported(BELL, rules).expect("a module");
        of.module
            .contains("VARIABLES at, state, shown, turn, last\n")
    };
    assert!(keeps(&fair) && !keeps(&free));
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

/// A machine whose number and text a condition can ask of.
pub const COUNT: &str = "module App.Upload exposing (..)

import Machine exposing (Decision(..))

type Phase = Only
type State = Make Phase Int String
type Event = Low | High | Put { text : String }
type Command = Told

step : State -> Event -> Decision State Command Never
let step state event = match (state, event) with
  | (Make p n _, Low) -> Accepted (Make p (-n) \"a\") []
  | (Make p _ s, High) -> Accepted (Make p 2000000000 s) []
  | (Make p n _, Put { text }) -> Accepted (Make p n text) []

let model = Machine.make { initial = Make Only 1 \"a\"; step; observe = fun (Make phase n s) -> { phase; n; s } }
let machine = Machine.checked { model; publish = true }
";

pub fn count(clauses: &str) -> String {
    format!(
        "module App.Rules exposing (..)

import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

spec Rules for Upload {{
{clauses}
}}
"
    )
}

/// TLC stops at a number beyond 32 bits and at an order of texts, and then no
/// other condition of the module has an answer.
#[test]
fn what_tlc_cannot_compute_is_a_list_of_states() {
    let rules = "  invariant \"twice\" on state = state.n * 2 > 0
  invariant \"order\" on state = state.s < \"b\"
  invariant \"a step\" on before, event, after = after.n - before.n < 2147483647
  invariant \"small\" on state = state.n < 2000000001
  explore bounded { event_domain Put.text = [\"a\"] }";
    let of = exported(COUNT, &count(rules)).expect("a module");
    let listed: Vec<_> = (of.map.properties.iter())
        .map(|one| (&*one.property, one.listed.as_deref() == Some(BEYOND)))
        .collect();
    let all = [
        ("twice", true),
        ("order", true),
        ("a step", true),
        ("small", false),
    ];
    assert_eq!(listed[..4], all);
}

/// A product of two numbers with a size is computed without one, as the
/// condition is.
#[test]
fn a_product_beyond_32_bits_is_found_in_every_state() {
    let machine = COUNT.replace("Phase Int String", "Phase UInt32 String");
    let machine = changed(&machine, "(Make p (-n) \"a\")", "(Make p 65536 \"a\")");
    let machine = changed(&machine, "2000000000", "65536");
    let rules = "  invariant \"square\" on state = state.n * state.n >= 0
  explore bounded { event_domain Put.text = [\"a\"] }";
    let of = exported(&machine, &count(rules)).expect("a module");
    assert_eq!(of.map.properties[0].listed.as_deref(), Some(BEYOND));
}

/// Two errors of the same name are two values.
#[test]
fn errors_of_two_modules_stay_apart() {
    let machine = changed(
        COUNT,
        "import Machine",
        "import App.Other as Other\nimport Machine",
    );
    let machine = changed(
        &machine,
        "type Phase = Only",
        "type Phase = Only\ntype error Busy = Busy Int",
    );
    let machine = machine
        .replace(
            "Phase Int String",
            "Phase (Errors {Busy, Other.Busy}) String",
        )
        .replace("(Make p (-n) \"a\")", "(Make p (Busy 1) \"a\")")
        .replace("2000000000", "(Other.Busy 1)")
        .replace("Make Only 1", "Make Only (Busy 1)")
        .replace("{ phase; n; s }", "{ phase; n = number n; s }");
    let number = "number : Errors {Busy, Other.Busy} -> Int
let number = fun
  | Busy n -> n
  | Other.Busy n -> 10 + n

step : State";
    let machine = changed(&machine, "step : State", number);
    let rules = "  invariant \"small\" on state = state.n < 6
  explore bounded { event_domain Put.text = [\"a\"] }";
    let other = "module App.Other exposing (..)\n\ntype error Busy = Busy Int\n";
    let of = exported_with(&[("Other", other)], &machine, &count(rules)).expect("a module");
    for name in ["<<\"App.Upload.Busy\", 1>>", "<<\"App.Other.Busy\", 1>>"] {
        assert!(of.module.contains(name), "{}", of.module);
    }
}

/// "No error" is not said of a condition that says nothing, and what no state
/// was given is in the head of the module.
#[test]
fn a_module_does_not_say_more_than_the_check() {
    let rules = "  temporal \"never begins\" = state.n == 9 leads_to state.n == 1
  invariant \"small\" on state = state.n < 2000000001
  fairness weak Low";
    let of = exported(COUNT, &count(rules)).expect("a module");
    assert_eq!(left(&of.map)[0], "never begins");
    assert!(of.map.left[0].why.contains("vacuous"));
    assert_eq!(of.map.untried, ["Put.text"]);
    let head = "\\* `Put.text` was never given.\nEXTENDS";
    assert!(of.module.contains(head), "{}", of.module);
}

/// A machine whose only event has a text that nobody gave does nothing.
#[test]
fn a_module_without_a_step_is_one() {
    let machine = changed(COUNT, "Low | High | Put", "Put");
    let machine = changed(
        &machine,
        "  | (Make p n _, Low) -> Accepted (Make p (-n) \"a\") []\n",
        "",
    );
    let machine = changed(
        &machine,
        "  | (Make p _ s, High) -> Accepted (Make p 2000000000 s) []\n",
        "",
    );
    let rules = "  invariant \"small\" on state = state.n < 2";
    let of = exported(&machine, &count(rules)).expect("a module");
    assert_eq!(size(&of.map), (1, 0));
    let next = "Next == FALSE /\\ UNCHANGED <<at, state, shown>>\n";
    assert!(of.module.contains(next), "{}", of.module);
}
