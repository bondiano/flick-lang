//! One server execution processes a stream of requests. A fresh request-local
//! Ref lives in the root arena, even after its request handler has returned.
//! Compare counter growth within each tier, independent of allocator and RSS.

use super::{CaptureSink, Heap, HostMode, Name, Program, ProgramOutcome, engine, lower_program};
use flick_vm::reference;

#[derive(Clone, Copy, Debug)]
enum Handler {
    Fresh,
    Reused,
    Local,
}

impl Handler {
    fn program(self, requests: usize) -> (Program, Name, Name) {
        let (imports, effects, setup, body, read) = match self {
            Self::Fresh => (
                "import Ref",
                "State, ",
                "",
                "let cell = Ref.make payload",
                "Ref.get cell",
            ),
            Self::Reused => (
                "import Ref",
                "State, ",
                "let cell = Ref.make \"\"",
                "Ref.set cell payload",
                "Ref.get cell",
            ),
            Self::Local => ("", "", "let mut last = \"\"", "last = payload", "last"),
        };
        // Constant length, dynamically allocated, distinct payloads.
        lower_program(&format!(
            r#"
module StatsBench exposing (main)

import Host
import Platform
{imports}

main : Unit ->{{{effects}Host.Console}} Unit
let main () =
  let mut i = 0
  let mut ok = 0
  {setup}
  while i < {requests} do
    let payload = "per-request response body for request " ++ show (1000000 + i)
    {body}
    if {read} == payload then ok = ok + 1
    i = i + 1
  Platform.stdout_line (show ok)
"#
        ))
    }
}

#[derive(Clone, Copy, Debug)]
enum Tier {
    Reference,
    Engine,
}

#[derive(Clone, Copy, Debug)]
struct Peak {
    bytes: usize,
    objects: usize,
}

fn measure(tier: Tier, handler: Handler, requests: usize, program: &(Program, Name, Name)) -> Peak {
    let (program, entry, root) = program;
    let mut heap = Heap::new();
    let mut sink = CaptureSink::default();
    let fuel = 100_000_000;
    let mode = HostMode::Deterministic;
    let report = match tier {
        Tier::Reference => reference::execute_rooted_main_program_outcome_with_sink(
            &mut heap,
            program,
            entry,
            root,
            fuel,
            mode,
            vec![],
            &mut sink,
        ),
        Tier::Engine => engine::execute_rooted_main_program_outcome_with_sink(
            &mut heap,
            program,
            entry,
            root,
            fuel,
            mode,
            vec![],
            &mut sink,
        )
        .expect("prepare server"),
    };
    assert!(
        matches!(report.outcome, ProgramOutcome::Returned(_)),
        "{:?}",
        report.outcome
    );
    report
        .outcome
        .release(&mut heap)
        .expect("release return value");
    assert_eq!(sink.stdout, format!("{requests}\n"));
    assert!(sink.stderr.is_empty());
    let stats = heap
        .finish()
        .expect("server teardown releases every object");
    assert_eq!(stats.allocations, stats.frees);
    assert_eq!(heap.live_bytes(), 0);
    let peak = Peak {
        bytes: heap.peak_live_bytes(),
        objects: stats.peak_live_objects,
    };
    let detached = stats.cells_detached_on_teardown;
    eprintln!(
        "{tier:?} {handler:?} {requests} requests: {peak:?}, {detached} cells holding objects at teardown"
    );
    let expected = match handler {
        Handler::Fresh => requests,
        Handler::Reused => 1,
        Handler::Local => 0,
    };
    assert_eq!(detached, expected);
    peak
}

#[test]
fn server_request_retention_is_bounded_only_for_reused_or_local_state() {
    for handler in [Handler::Fresh, Handler::Reused, Handler::Local] {
        let short = handler.program(1_000);
        let long = handler.program(10_000);
        for tier in [Tier::Reference, Tier::Engine] {
            let a = measure(tier, handler, 1_000, &short);
            let b = measure(tier, handler, 10_000, &long);
            match handler {
                Handler::Fresh => {
                    assert!(b.objects >= a.objects + 9_000);
                    assert!(b.bytes > a.bytes);
                }
                Handler::Reused | Handler::Local => {
                    assert!(
                        b.objects <= a.objects + 1,
                        "{tier:?} {handler:?}: {a:?} to {b:?}"
                    );
                    // The final decimal count is one digit longer.
                    assert!(
                        b.bytes <= a.bytes + 64,
                        "{tier:?} {handler:?}: {a:?} to {b:?}"
                    );
                }
            }
        }
    }
}
