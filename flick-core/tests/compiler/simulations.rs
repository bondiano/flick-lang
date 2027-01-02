//! That one machine decides as another one does although it keeps its states in
//! another form, and every way in which it may not.

use flick_core::ir::identity::ArtifactHash;
use flick_core::ir::region::run::{Outcome, Outdated, Report, Request, Run};
use flick_core::project::{Descriptions, MachineSim, NotSimulated};
use flick_core::source::SourceMap;
use flick_explore::sim::{Pair, Unlike};

use crate::machines::compiled;

pub const UPLOAD: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

type Size = One | Two

bytes_of : Size -> Int
let bytes_of = fun
  | One -> 1
  | Two -> 2

machine Upload {
  data { bytes : Int }
  initial Writing { bytes = 0 }
  state Writing | Sealed
  terminal Published | Aborted

  event Append { size : Size } | Report | Seal | Publish | Cancel
  command Progress Int | Audit | Commit Int

  on Writing + Append { size } when bytes_of size <= 4 - data.bytes
    -> stay { bytes = data.bytes + bytes_of size }
  on Writing + Report -> stay emit Progress data.bytes
  on Writing + Seal when data.bytes > 0 -> Sealed
  on Writing + Cancel -> Aborted
  on Sealed + Publish -> Published emit Audit emit Commit data.bytes
  on Sealed + Cancel -> Aborted
  otherwise reject
}
";

/// The same rules over one number: the phase times five, and the bytes.
const PACKED: &str = "module App.Packed exposing (..)

import App.Upload exposing (Command(..), Event(..), Phase(..), Reason, View, bytes_of)
import Machine exposing (Decision(..), Model, Refusal(..))

type Packed = Packed Int

packed : Model Packed Event Command Reason View
let packed = Machine.make { initial = Packed 0; step; observe }

observe : Packed -> View
let observe (Packed code) = { phase = phase_of (code / 5); bytes = code % 5 }

phase_of : Int -> Phase
let phase_of = fun
  | 0 -> Writing
  | 1 -> Sealed
  | 2 -> Published
  | _ -> Aborted

step : Packed -> Event -> Decision Packed Command Reason
let step (Packed code) event =
  match phase_of (code / 5) with
  | Writing -> writing code event
  | Sealed -> sealed code event
  | _ -> Rejected Terminal

writing : Int -> Event -> Decision Packed Command Reason
let writing code = fun
  | Append { size } when bytes_of size <= 4 - code -> Accepted (Packed (code + bytes_of size)) []
  | Append _ -> Rejected GuardFailed
  | Report -> Accepted (Packed code) [Progress code]
  | Seal when code > 0 -> Accepted (Packed (code + 5)) []
  | Seal -> Rejected GuardFailed
  | Cancel -> Accepted (Packed (code + 15)) []
  | Publish -> Rejected Unhandled

sealed : Int -> Event -> Decision Packed Command Reason
let sealed code = fun
  | Publish -> Accepted (Packed (code + 5)) [Audit, Commit (code - 5)]
  | Cancel -> Accepted (Packed (code + 10)) []
  | _ -> Rejected Unhandled
";

const BLOCK: (&str, &str) = ("App.Upload", "State$machine");
const MODEL: (&str, &str) = ("App.Upload", "model");
const OTHER: (&str, &str) = ("App.Packed", "packed");

fn with<T>(upload: &str, packed: &str, ask: impl FnOnce(&Descriptions<'_>) -> T) -> T {
    let mut sources = SourceMap::default();
    let compilation = compiled(&[("Upload", upload), ("Packed", packed)], &mut sources);
    ask(&Descriptions::new(&compilation.modules))
}

/// What comes of the packed machine after a change of its text.
fn changed(from: &str, to: &str) -> String {
    let packed = PACKED.replace(from, to);
    assert_ne!(packed, PACKED, "{from}");
    let found = with(UPLOAD, &packed, |code| code.simulation(BLOCK, OTHER));
    found.expect_err("another machine").to_string()
}

fn simulation() -> MachineSim {
    with(UPLOAD, PACKED, |code| code.simulation(BLOCK, OTHER)).expect("the same machine")
}

#[test]
fn a_machine_with_packed_states_decides_as_the_block() {
    let found = simulation();
    // five of writing, four sealed, four published and five aborted
    assert_eq!(found.simulation.pairs.len(), 18);
    assert_eq!(found.simulation.inputs, 6);
    with(UPLOAD, PACKED, |code| {
        // from its file, in both directions, and for the bare model
        let file = serde_json::to_string(&found).expect("JSON");
        let read: MachineSim = serde_json::from_str(&file).expect("the same");
        assert_eq!(code.simulates(&read), Ok(()));
        assert!(code.simulation(OTHER, BLOCK).is_ok());
        let bare = code.simulation(MODEL, OTHER).expect("the model");
        assert_eq!(bare.simulation, found.simulation);
    });
}

/// The file of a search for another machine says the same to whoever has the
/// program, and is no program for a build.
#[test]
fn a_run_keeps_two_machines() {
    let claim = simulation();
    let run = Run {
        request: Request {
            plugin: "packing".into(),
            component: ArtifactHash::from_payload(b"packing"),
            input: claim.input(),
        },
        outcome: Outcome::Machines(claim.clone()),
        report: Report::default(),
    };
    let read = |run: &Run| Run::decode(&run.encode().expect("bytes")).expect("a run");
    assert_eq!(read(&run), run);
    let replayed = |run: &Run, upload: &str| {
        let check = |claim: &MachineSim| with(upload, PACKED, |code| code.simulates(claim));
        run.machines(check).cloned()
    };
    assert_eq!(replayed(&read(&run), UPLOAD), Ok(claim.clone()));
    let other = UPLOAD.replace("data.bytes > 0", "data.bytes > 1");
    let why = replayed(&run, &other).expect_err("another rule");
    assert!(matches!(why, Outdated::Refused(_)), "{why}");
    let mut another = run.clone();
    another.request.input = ArtifactHash::from_payload(b"another");
    assert_eq!(replayed(&another, UPLOAD), Err(Outdated::Input));
    let built = run.replay(&run.request, |_| Err("never asked".into()));
    assert!(built.is_err());
}

#[test]
fn a_wrong_step_is_shown_with_the_way_to_it() {
    let answers = [
        // another refusal, a refusal in place of a step, and no refusal
        changed(
            "| Append _ -> Rejected GuardFailed",
            "| Append _ -> Rejected Unhandled",
        ),
        changed(
            "| Report -> Accepted (Packed code) [Progress code]",
            "| Report -> Rejected Unhandled",
        ),
        changed(
            "| _ -> Rejected Terminal",
            "| _ -> Accepted (Packed code) []",
        ),
        // commands in another order, twice, and with other data
        changed("[Audit, Commit (code - 5)]", "[Commit (code - 5), Audit]"),
        changed(
            "[Audit, Commit (code - 5)]",
            "[Audit, Audit, Commit (code - 5)]",
        ),
        changed("[Audit, Commit (code - 5)]", "[Audit, Commit code]"),
        // the next state shows something else, or only hides it
        changed(
            "Accepted (Packed (code + 10)) []",
            "Accepted (Packed 15) []",
        ),
        changed("initial = Packed 0", "initial = Packed 1"),
    ];
    insta::assert_snapshot!(answers.join("\n"));
}

/// A wrong next state that looks right is found by the state itself: it stands
/// for another one already.
#[test]
fn a_state_that_forgets_what_is_not_shown_is_refused() {
    let hides = "{ phase = phase_of (code / 5); bytes = 0 }";
    let packed = PACKED.replace("{ phase = phase_of (code / 5); bytes = code % 5 }", hides);
    let lost = packed
        .replace("module App.Packed", "module App.Lost")
        .replace(
            "Accepted (Packed (code + bytes_of size)) []",
            "Accepted (Packed 1) []",
        );
    let mut sources = SourceMap::default();
    let files = [("Upload", UPLOAD), ("Packed", &*packed), ("Lost", &*lost)];
    let compilation = compiled(&files, &mut sources);
    let code = Descriptions::new(&compilation.modules);
    let found = code.simulation(OTHER, ("App.Lost", "packed"));
    assert_eq!(
        found.expect_err("a lost byte").to_string(),
        "one state stands for two of the other machine after Append { size = Two }"
    );
}

#[test]
fn a_claim_is_about_this_code_and_all_its_states() {
    let found = simulation();
    with(UPLOAD, PACKED, |code| {
        let refused = |claim: &MachineSim| code.simulates(claim).expect_err("a false claim");
        let mut fewer = found.clone();
        let gone = fewer.simulation.pairs.remove(3);
        let claim = |missing, unreached| NotSimulated::Unlike(Unlike::Claim { missing, unreached });
        assert_eq!(refused(&fewer), claim(1, 0));
        let mut more = found.clone();
        more.simulation.pairs.push(Pair {
            reference: gone.candidate,
            candidate: gone.reference,
        });
        assert_eq!(refused(&more), claim(0, 1));
        let mut inputs = found.clone();
        inputs.simulation.inputs += 1;
        assert_eq!(refused(&inputs), claim(0, 0));
        let mut other = found.clone();
        other.candidate.name = "packing".into();
        assert!(matches!(refused(&other), NotSimulated::Unknown(_)));
    });
    // a helper of the rules, a new case of an event, and a comment
    let stale = |upload: &str, packed: &str| {
        with(upload, packed, |code| code.simulates(&found)).map_err(|why| why.to_string())
    };
    let helper = UPLOAD.replace("| Two -> 2", "| Two -> 1 + 1");
    let of_block = Err("`App.Upload.State$machine` changed since then".to_owned());
    assert_eq!(stale(&helper, PACKED), of_block);
    let packed = PACKED.replace("initial = Packed 0", "initial = Packed (5 - 5)");
    let of_packed = Err("`App.Packed.packed` changed since then".to_owned());
    assert_eq!(stale(UPLOAD, &packed), of_packed);
    let spaced = UPLOAD.replace("type Size", "// one or two\n\ntype Size");
    assert_eq!(stale(&spaced, PACKED), Ok(()));
}

#[test]
fn what_cannot_be_tried_whole_has_no_answer() {
    let endless = UPLOAD.replace("type Size = One | Two", "type Size = One | Two | Of Int");
    let endless = endless.replace("| Two -> 2", "| Two -> 2\n  | Of size -> size");
    let found = with(&endless, PACKED, |code| code.simulation(BLOCK, OTHER));
    assert_eq!(
        found.expect_err("no end").to_string(),
        "not every value can be tried of Append.size"
    );
    with(UPLOAD, PACKED, |code| {
        // a function is no machine
        let found = code.simulation(BLOCK, ("App.Packed", "step"));
        assert!(matches!(found, Err(NotSimulated::Unknown(_))), "{found:?}");
    });
}
