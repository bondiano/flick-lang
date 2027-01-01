//! An upload client that stores a turn before its commands run, with the
//! journal of `Machine.Journal`: it ends at any moment, loses an answer, meets
//! the turn of another, and sends a command twice at most by name.

use crate::handled::gives;
use crate::specs::upload;
use crate::systems::checked;

const CLIENT: &str = include_str!("journals/Client.fl");

/// What has to be so after each step.
const INVARIANTS: &str = include_str!("journals/invariants.txt");

/// What a check finds of the client with a journal of these limits.
fn found(client: &str, limits: &str, clauses: &str) -> String {
    let modules = [("Upload", upload()), ("Client", CLIENT.to_owned())];
    let rules = format!(
        "import App.Client as Client exposing (Note(..))
import App.Upload as Upload exposing (Command(..))
import List
import Machine.Journal as Journal exposing (Choice(..), Place(..))

spec UploadSafety for Upload {{
  adapter Client.{client}
  model Store = Journal.atomic {{ turns = 2; {limits} }}
{clauses}
}}
"
    );
    checked(&modules, &rules)
}

/// The program prints the same on every target: `tests/run/machine/journal.fl`.
#[test]
fn a_journal_answers_a_check_as_it_does_the_program() {
    gives(
        include_str!("../../../tests/run/machine/journal.fl"),
        include_str!("../../../tests/run/machine/journal.stdout"),
    );
}

/// A turn without an encoding, a turn of another, an answer that is lost
/// before and after the store took the turn, and an end before and after a
/// command was sent.
#[test]
fn a_turn_is_stored_whole_or_not_at_all() {
    let clauses = include_str!("journals/scenarios.txt").to_owned() + INVARIANTS;
    let limits = "crashes = 1; rivals = 1; failures = true";
    insta::assert_snapshot!(found("durable", limits, &clauses));
}

/// One client sends before the turn is stored, one forgets the outbox when it
/// ends, and one stores the commands in the other order.
#[test]
fn a_check_tells_the_careless_clients_from_the_careful_one() {
    let clauses = "  scenario \"the audit goes first\" {
    start
    send Load
    send Publish
    send Store (Decide First)
    send Store Answer
    send Send
    expect commands [Ran Audit]
  }
"
    .to_owned()
        + INVARIANTS;
    let limits = "crashes = 1; rivals = 0; failures = false";
    let found = ["eager", "forgetful", "swapped"]
        .map(|client| format!("{client}\n{}", found(client, limits, &clauses)));
    insta::assert_snapshot!(found.join("\n\n"));
}

/// A stored turn comes to its end when the client begins anew after its end,
/// sends, and the store answers. Without any of these it does not.
#[test]
fn a_stored_turn_comes_to_its_end_when_somebody_goes_on() {
    let all = [
        "Load",
        "Send",
        "Mark",
        "Confirm",
        "Store.decide",
        "Store.answer",
    ];
    let found = [("all goes on", &all[..]), ("nobody starts it", &all[1..])].map(|(name, fair)| {
        let fair = fair.iter().map(|kind| format!("\n  fairness weak {kind}"));
        let clauses = "  temporal \"it ends\" = phase Publishing leads_to phase Published"
            .to_owned()
            + &fair.collect::<String>();
        let limits = "crashes = 1; rivals = 0; failures = false";
        format!("{name}\n{}", found("durable", limits, &clauses))
    });
    insta::assert_snapshot!(found.join("\n\n"));
}

/// The machine alone goes to `Publishing` and runs both commands in one step.
/// With a journal that is so only when no stored command is left to send: a
/// client in `Publishing` may not have sent any.
#[test]
fn the_journal_shows_the_states_that_one_step_hides() {
    let clauses = "  invariant \"with nothing left to send it is as in memory\" on state =
    state.unsent != []
      || state.received == (if List.any (== 1) state.stored then [(1, 0), (1, 1)] else [])

  invariant \"both commands run in the step\" on state =
    state.phase == Upload.Sealed || List.length state.received == 2";
    let limits = "crashes = 1; rivals = 1; failures = true";
    insta::assert_snapshot!(found("durable", limits, clauses));
}
