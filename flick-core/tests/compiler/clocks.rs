//! An upload client that waits for an answer only so long, with the clock of
//! `Machine.Clock`: a deadline and an answer at once, a timer that went off
//! before it was cancelled, one that is late, and time that ends.

use crate::handled::gives;
use crate::specs::upload;
use crate::systems::checked;

const CLIENT: &str = include_str!("clocks/Client.fl");

const PUNCTUAL: &str = "moments = []; horizon = 1000; timers = 2; late = false";

/// What a check finds of the client when the clock is set so.
fn found(client: &str, settings: &str, clauses: &str) -> String {
    let modules = [("Upload", upload()), ("Client", CLIENT.to_owned())];
    let rules = format!(
        "import App.Client as Client exposing (Answer(..))
import Machine.Channel as Channel
import Machine.Clock as Clock

spec UploadSafety for Upload {{
  adapter Client.{client}
  model Wire = Channel.bounded {{ capacity = 2; attempts = 2; duplicates = false }}
  model Host.Clock = Clock.virtual {{ epoch = 0; {settings} }}
{clauses}
}}
"
    );
    checked(&modules, &rules)
}

/// The program prints the same on every target: `tests/run/machine/clock.fl`.
#[test]
fn a_clock_answers_a_check_as_it_does_the_program() {
    gives(
        include_str!("../../../tests/run/machine/clock.fl"),
        include_str!("../../../tests/run/machine/clock.stdout"),
    );
}

/// The deadline comes at the moment when the answer does, in both orders.
#[test]
fn an_answer_and_a_deadline_at_once_come_in_either_order() {
    let published = "    start
    send Publish
    send Clock Clock.Advance
    expect state.now == 100
    send Clock Clock.Advance expect rejected Unhandled
    send Wire (Channel.Create Channel.First Refused)";
    let clauses = format!(
        "  scenario \"the answer is first\" {{
{published}
    send Wire (Channel.Deliver Channel.First)
    expect phase Sealed
    expect state.waiting == 0
    send Clock (Clock.Fire Clock.First) expect rejected Unhandled
  }}
  scenario \"the deadline is first\" {{
{published}
    send Clock (Clock.Fire Clock.First)
    send Wake
    expect commands [TimedOut 100000000n]
    expect phase Uncertain
    send Wire (Channel.Deliver Channel.First)
    expect phase Sealed
  }}"
    );
    insta::assert_snapshot!(found("patient", PUNCTUAL, &clauses));
}

/// The timer of the first attempt goes off, and then the answer comes. The
/// client that does not look which timer it was gives up the second attempt at
/// once.
#[test]
fn a_timer_that_was_cancelled_too_late_is_not_that_of_the_next_attempt() {
    let clauses = "  invariant \"an attempt has its time\" on before, _, after =
    before.phase != Upload.Publishing || after.phase != Upload.Uncertain || before.waiting == 0";
    let both = ["patient", "hasty"].map(|client| found(client, PUNCTUAL, clauses));
    insta::assert_snapshot!(both.join("\n\n"));
}

/// Nobody has to answer. The client comes to an end when time goes on, the
/// timer goes off and the client looks, and when the deadline is not after the
/// horizon.
#[test]
fn a_client_whose_service_is_silent_needs_time_to_go_on() {
    let all = ["Host.Clock.advance", "Host.Clock.fire", "Wake"];
    let short = "moments = [50]; horizon = 99; timers = 2; late = false";
    let tardy = "moments = [140]; horizon = 1000; timers = 2; late = true";
    let ways = [
        ("punctual", PUNCTUAL, &all[..]),
        ("nobody looks", PUNCTUAL, &all[..2]),
        ("time stands still", PUNCTUAL, &all[1..]),
        ("the horizon is before the deadline", short, &all[..]),
        ("timers may be late", tardy, &all[..]),
    ];
    let found = ways.map(|(name, settings, fair)| {
        let fair = fair.iter().map(|kind| format!("\n  fairness weak {kind}"));
        let clauses = "  temporal \"it does not wait for ever\" =
    phase Publishing leads_to (phase Uncertain or phase Sealed or phase Published)";
        let clauses = clauses.to_owned() + &fair.collect::<String>();
        format!("{name}\n{}", found("patient", settings, &clauses))
    });
    insta::assert_snapshot!(found.join("\n\n"));
}
