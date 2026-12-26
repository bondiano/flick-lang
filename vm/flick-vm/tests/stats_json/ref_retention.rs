//! One server execution processes a stream of requests. Fresh request-local
//! cells should be reclaimed while the server is still running.
//! Compare counter growth within each tier, independent of allocator and RSS.

use super::{CaptureSink, Heap, HostMode, Name, Program, ProgramOutcome, engine, lower_program};
use flick_vm::image::{
    build_static_image, execute_sandboxed_image_main_engine_with_sink,
    execute_sandboxed_image_main_native_with_sink, execute_sandboxed_image_main_with_sink,
};
use flick_vm::reference::{self, Error};
use flick_vm::sandbox::{LimitKind, SandboxConfig};

#[derive(Clone, Copy, Debug)]
enum Handler {
    Fresh,
    Cyclic,
    Reused,
    Local,
}

impl Handler {
    fn program(self, requests: usize) -> (Program, Name, Name) {
        let (imports, effects, setup, body, read) = match self {
            Self::Cyclic => return cyclic_program(requests),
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

// A request abandons a self-cycle, a mutual cycle and a recursive closure.
// Keep another copy of each graph alive across the entire stream.
fn cyclic_program(requests: usize) -> (Program, Name, Name) {
    lower_program(&format!(
        r"
module StatsBench exposing (main)

import Host
import Platform
import Ref

type Node = Node Int (Ref (Option Node))

ring : Int ->{{State}} Ref (Option Node)
let ring n =
  let a : Ref (Option Node) = Ref.make None
  let b : Ref (Option Node) = Ref.make None
  Ref.set a (Some (Node n b))
  Ref.set b (Some (Node (n + 1) a))
  a

single : Int ->{{State}} Ref (Option Node)
let single n =
  let a : Ref (Option Node) = Ref.make None
  Ref.set a (Some (Node n a))
  a

init_fn : Int ->{{State}} Int
let init_fn _ = -1

recursive : Int ->{{State}} (Int ->{{State}} Int)
let recursive base =
  let cell : Ref (Int ->{{State}} Int) = Ref.make init_fn
  Ref.set cell (fun n -> if n <= 0 then base else 1 + (Ref.get cell) (n - 1))
  Ref.get cell

check : Ref (Option Node) -> Ref (Option Node) -> Int ->{{State}} Bool
let check one two n =
  match Ref.get one with
  | Some (Node x alias) ->
      match Ref.get two with
      | Some (Node y peer) ->
          match Ref.get peer with
          | Some (Node z back) ->
              x == n && y == n && z == n + 1 && Ref.same one alias
                && Ref.same two back && peer != two && one != two
          | None -> false
      | None -> false
  | None -> false

main : Unit ->{{State, Host.Console}} Unit
let main () =
  let one = single 41
  let two = ring 41
  let step = recursive 40
  let mut i = 0
  let mut ok = 0
  while i < {requests} do
    let f = recursive i
    if check (single i) (ring i) i && f 1 == i + 1 then ok = ok + 1
    i = i + 1
  if check one two 41 then Platform.stdout_line (show ok)
  Platform.stdout_line (show (step 2))
"
    ))
}

#[derive(Clone, Copy, Debug)]
enum Tier {
    Reference,
    Engine,
    Native,
}

const TIERS: [Tier; 3] = [Tier::Reference, Tier::Engine, Tier::Native];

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
        Tier::Engine | Tier::Native => {
            let run = if matches!(tier, Tier::Native) {
                engine::native::execute_rooted_main_program_outcome_with_sink
            } else {
                engine::execute_rooted_main_program_outcome_with_sink
            };
            run(
                &mut heap,
                program,
                entry,
                root,
                fuel,
                mode,
                vec![],
                &mut sink,
            )
            .expect("prepare server")
        }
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
    let expected = match handler {
        Handler::Cyclic => format!("{requests}\n42\n"),
        _ => format!("{requests}\n"),
    };
    assert_eq!(sink.stdout, expected, "{tier:?} {handler:?}");
    assert!(sink.stderr.is_empty());
    let stats = heap
        .finish()
        .expect("server teardown releases every object");
    assert_eq!(stats.allocations, stats.frees);
    assert_eq!(stats.cells_allocated, stats.cells_freed);
    assert_eq!(heap.live_bytes(), 0);
    let peak = Peak {
        bytes: heap.peak_live_bytes(),
        objects: stats.peak_live_objects,
    };
    let detached = stats.cells_detached_on_teardown;
    eprintln!(
        "{tier:?} {handler:?} {requests} requests: {peak:?}, {detached} cells holding objects at teardown"
    );
    match handler {
        Handler::Fresh | Handler::Cyclic => {
            let per_request = if matches!(handler, Handler::Cyclic) {
                4
            } else {
                1
            };
            // native code makes and frees them without the heap
            if !matches!(tier, Tier::Native) {
                assert!(stats.cells_allocated >= per_request * requests);
            }
            assert!(detached <= 128, "{tier:?}: {detached} cells at teardown");
        }
        Handler::Reused => assert_eq!(detached, 1),
        Handler::Local => assert_eq!(detached, 0),
    }
    peak
}

fn assert_bounded(handler: Handler) {
    let short = handler.program(1_000);
    let long = handler.program(10_000);
    for tier in TIERS {
        let a = measure(tier, handler, 1_000, &short);
        let b = measure(tier, handler, 10_000, &long);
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

#[test]
fn server_request_retention_is_bounded() {
    for handler in [Handler::Fresh, Handler::Reused, Handler::Local] {
        assert_bounded(handler);
    }
}

#[test]
fn abandoned_cycles_are_reclaimed_while_live_cycles_keep_their_identity() {
    assert_bounded(Handler::Cyclic);
}

fn check_budget((program, entry, root): (Program, Name, Name), expected_stdout: Option<&str>) {
    let sandbox = SandboxConfig::unrestricted().with_heap_bytes(64 * 1024);
    let image =
        build_static_image(program, vec![], Some(entry.clone()), Some(root)).expect("server image");
    for tier in TIERS {
        let run = match tier {
            Tier::Reference => execute_sandboxed_image_main_with_sink,
            Tier::Engine => execute_sandboxed_image_main_engine_with_sink,
            Tier::Native => execute_sandboxed_image_main_native_with_sink,
        };
        let mut heap = Heap::new();
        let mut sink = CaptureSink::default();
        let report = run(
            &mut heap,
            &image,
            &entry,
            HostMode::Deterministic,
            vec![],
            &mut sink,
            &sandbox,
        )
        .expect("sandboxed server");
        let expected = match expected_stdout {
            Some(_) => matches!(report.outcome, ProgramOutcome::Returned(_)),
            None => matches!(
                report.outcome,
                ProgramOutcome::Fault(Error::LimitExceeded(LimitKind::HeapMemory))
            ),
        };
        assert!(expected, "{tier:?}: {:?}", report.outcome);
        assert_eq!(sink.stdout, expected_stdout.unwrap_or_default());
        report.outcome.release(&mut heap).expect("release outcome");
        let stats = heap.finish().expect("teardown after a bounded run");
        assert_eq!(stats.allocations, stats.frees);
        assert_eq!(stats.cells_allocated, stats.cells_freed);
        assert_eq!(heap.live_bytes(), 0);
    }
}

#[test]
fn request_local_state_fits_in_a_fixed_heap_budget() {
    for handler in [Handler::Fresh, Handler::Reused, Handler::Local] {
        check_budget(handler.program(10_000), Some("10000\n"));
    }
    check_budget(Handler::Cyclic.program(10_000), Some("10000\n42\n"));
}

#[test]
fn a_growing_live_chain_exhausts_the_heap_budget_and_unwinds_cleanly() {
    let program = lower_program(
        r"
module StatsBench exposing (main)

import Host
import Platform
import Ref

type Chain = End | Next (Ref Chain)

main : Unit ->{State, Host.Console} Unit
let main () =
  let mut head = End
  let mut i = 0
  while i < 10000 do
    head = Next (Ref.make head)
    i = i + 1
  let mut count = 0
  while count < i do
    match head with
    | Next cell -> head = Ref.get cell
    | End -> head = End
    count = count + 1
  Platform.stdout_line (show count)
",
    );
    check_budget(program, None);
}
