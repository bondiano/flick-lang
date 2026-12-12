//! `pass` of `WriterT`, native and lifted through `ReaderT`: a modifier or
//! log of pure callbacks over a scoped handle may be held; one that keeps
//! the handle's region stays inside its scope.

use flick_core::diagnostics::codes;

use super::{accepts, rejects};

#[test]
fn native_pass_keeps_a_stored_modifier() {
    // the log holds pure callbacks over the handle, which use nothing of it
    for (result, observation) in [("Float", "consume_log output"), ("Log", "output")] {
        accepts(&format!(
            r"observe : Unit ->{{Files; OpenError}} {result}
let observe () =
  scope resource {{
    let handle = Files.open_scoped ()
    modify : Log -> Log
    let modify output = [fun () -> touch handle] ++ output
    action : WriterT Log Identity (Unit, Log -> Log)
    let action = writer (((), modify), [])
    let (_, output) = Identity.run (WriterT.run (pass action))
    {observation}
  }}
"
        ));
    }
}

#[test]
fn lifted_pass_takes_a_modifier_supplied_by_a_later_reader_environment() {
    // the log holds pure callbacks over the handle, which use nothing of it
    for (result, observation) in [("Float", "consume_log output"), ("Log", "output")] {
        accepts(&format!(
            r"from_environment :
  forall c d. ReaderT ((HeldLog c -> HeldLog c)^d) (WriterT (HeldLog c) Identity)
    (Unit, (HeldLog c -> HeldLog c)^d)
let from_environment = do {{ modify <- ask; pure ((), modify) }}
observe : Unit ->{{Files; OpenError}} {result}
let observe () =
  scope resource {{
    let action = from_environment
    let handle = Files.open_scoped ()
    modify : Log -> Log
    let modify output = [fun () -> touch handle] ++ output
    let (_, output) = Identity.run (WriterT.run (ReaderT.run (pass action) modify))
    {observation}
  }}
"
        ));
    }
}

#[test]
fn lifted_pass_tracks_a_log_supplied_by_a_later_reader_environment() {
    for (result, observation, escapes) in [
        ("Float", "consume_log output", false),
        ("Log", "output", true),
    ] {
        let source = format!(
            r"from_environment :
  forall c. ReaderT (HeldLog c) (WriterT (HeldLog c) Identity)
    (Unit, (HeldLog c -> HeldLog c)^{{}})
let from_environment =
  unchanged : (HeldLog c -> HeldLog c)^{{}}
  let unchanged output = output
  do {{ output <- ask; tell output; pure ((), unchanged) }}
observe : Unit ->{{Files; OpenError}} {result}
let observe () =
  scope resource {{
    action :
      ReaderT (HeldLog {{resource}}) (WriterT (HeldLog {{resource}}) Identity)
        (Unit, (HeldLog {{resource}} -> HeldLog {{resource}})^{{}})
    let action = from_environment
    let handle = Files.open_scoped ()
    let (_, output) = Identity.run (WriterT.run (ReaderT.run (pass action) [fun () -> touch handle]))
    {observation}
  }}
"
        );
        if escapes {
            let diagnostics = rejects(&source, &[codes::G001, codes::G002, codes::T003]);
            assert!(
                diagnostics
                    .iter()
                    .any(|d| [codes::G001, codes::G002].contains(&d.code)),
                "{source}\n{diagnostics:?}"
            );
        } else {
            accepts(&source);
        }
    }
}
