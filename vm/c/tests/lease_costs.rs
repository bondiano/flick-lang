//! What a leased slot costs on its way to a host function and back, for a host
//! that embeds the VM. This crate may hold a counting allocator; the C API
//! itself takes no leases.

#[path = "../../flick-vm/tests/embed_rust_support/mod.rs"]
mod embed_rust_support;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::rc::Rc;

use embed_rust_support::compile_library_image;
use flick_vm::embed::{
    CallOutcome, EmbedStepOutcome, EmbedValue, EmbeddedVm, HostCallOutcome, HostLease, HostTaskId,
};
use flick_vm::image::VmImage;
use flick_vm::sandbox::SandboxConfig;

/// The bytes of a slot. Nothing else a turn asks for is as large, not even the
/// saved state of a waiting call, so a request of this size is a new backing
/// block or a copy of a slot.
const SLOT: usize = 16384;

struct Counting;

thread_local! {
    static REQUESTS: Cell<usize> = const { Cell::new(0) };
    static SLOT_SIZED: Cell<usize> = const { Cell::new(0) };
}

// SAFETY: every call is forwarded to `System` with the same arguments.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = REQUESTS.try_with(|count| count.set(count.get() + 1));
        if layout.size() >= SLOT {
            let _ = SLOT_SIZED.try_with(|count| count.set(count.get() + 1));
        }
        // SAFETY: the caller's contract for `alloc` is passed on unchanged.
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: `ptr` came from `System.alloc` with this layout.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

const SOURCE: &str = r#"
module App.Main exposing (idle, called, taken, sent, received, refused)

import Arena
import Buffer
import BufferPool exposing (BufferPool, Lease)
import Result
import UInt8

type alias Pool s = BufferPool s Buffer.Managed 16384 UInt8

ping : Unit ->{Async, IO} Unit
foreign effect ping from "host:radio" "ping"

pause : Unit ->{Async, IO} Unit
foreign effect pause from "host:radio" "pause"

exchange : Lease t m n UInt8 ->{Async, IO} Unit
foreign effect exchange from "host:radio" "exchange"
  retention call
  reviewed "radio@1"

size : Buffer.Size 16384
let size =
  let sixteen = Buffer.double (Buffer.double (Buffer.double (Buffer.double Buffer.one)))
  let more = Buffer.double (Buffer.double (Buffer.double (Buffer.double sixteen)))
  let most = Buffer.double (Buffer.double (Buffer.double (Buffer.double more)))
  Buffer.double (Buffer.double most)

// a record for the pool, and one for its slot of 16384 bytes
one : Unit ->{State, Scope s} Option (Pool s)
let one () =
  match (Arena.allocator Arena.managed_memory, Arena.budget 16416) with
  | (Ok source, Some limit) ->
    match Arena.make_in source limit with
    | Ok arena ->
      let layout = { element = Arena.u8; align = 1; capacity = size }
      Result.to_option (BufferPool.make_in arena layout 1 0)
    | Err _ -> None
  | _ -> None

last : Lease t Buffer.Managed 16384 UInt8 ->{State} Int
let last lease =
  let byte =
    BufferPool.borrow lease (fun slot ->
      match Buffer.fin size 16383 with
      | Some at -> UInt8.to_int (BufferPool.read at slot)
      | None -> -1
    )
  BufferPool.release lease
  byte

type Turn = Idle | Call | Take | Send

// the turns, and the last byte of the slot after them
turns : Turn -> Int ->{Async, IO, State} (Int, Int)
let turns turn n = scope {
  match one () with
  | None -> (-1, -1)
  | Some pool ->
    let found = loop pool turn n
    match BufferPool.acquire pool with
    | Err BufferPool.Exhausted -> (found, -2)
    | Ok lease -> (found, last lease)
}

loop : Pool s -> Turn -> Int ->{Async, IO, State, Scope s} Int
let loop pool turn n =
  let mut found = 0
  let mut left = n
  while left > 0 do
    match turn with
    | Idle -> ()
    | Call -> ping ()
    | Take ->
      match BufferPool.acquire pool with
      | Ok lease ->
        BufferPool.release lease
        found = found + 1
      | Err BufferPool.Exhausted -> ()
    | Send ->
      match BufferPool.acquire pool with
      | Ok lease ->
        exchange lease
        BufferPool.release lease
        found = found + 1
      | Err BufferPool.Exhausted -> ()
    left = left - 1
  found

idle : Int ->{Async, IO, State} (Int, Int)
let idle n = turns Idle n

called : Int ->{Async, IO, State} (Int, Int)
let called n = turns Call n

taken : Int ->{Async, IO, State} (Int, Int)
let taken n = turns Take n

sent : Int ->{Async, IO, State} (Int, Int)
let sent n = turns Send n

received : Int ->{Async, IO, State} (Int, Int)
let received n = turns Send n

quiet : Failure e -> Unit
let quiet _ = ()

// the only slot is with the host
refused : Int ->{Async, IO, State} (Int, Int)
let refused n = scope {
  match one () with
  | None -> (-1, -1)
  | Some pool ->
    let found =
      scope owner {
        let _child =
          Fiber.spawn
            owner
            quiet
            (task {
              scope {
                match BufferPool.acquire pool with
                | Ok lease ->
                  exchange lease
                  BufferPool.release lease
                | Err BufferPool.Exhausted -> ()
              }
            })
        pause ()
        loop pool Take n
      }
    (found, BufferPool.free pool)
}
"#;

type Asked = (HostTaskId, Option<HostLease>);

/// What the host was asked for and has not ended.
#[derive(Clone, Default)]
struct Radio(Rc<RefCell<Vec<Asked>>>);

/// A machine whose radio answers an exchange at once, or only when told to.
fn vm(image: &VmImage, waits: bool) -> (EmbeddedVm, Radio) {
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
    let radio = Radio::default();
    let calls = radio.clone();
    let exchange = "forall t m n. Lease t m n UInt8 ->{Async, IO} Unit";
    vm.register_host_fn("host:radio", "exchange", exchange, move |context, args| {
        if !waits {
            return Ok(HostCallOutcome::Ready(EmbedValue::Unit));
        }
        let task = context.next_task_id();
        calls
            .0
            .borrow_mut()
            .push((task, args[0].as_lease().cloned()));
        Ok(HostCallOutcome::Suspend(task))
    })
    .expect("register exchange");
    let calls = radio.clone();
    vm.register_host_fn(
        "host:radio",
        "pause",
        "Unit ->{Async, IO} Unit",
        move |context, _| {
            let task = context.next_task_id();
            calls.0.borrow_mut().push((task, None));
            Ok(HostCallOutcome::Suspend(task))
        },
    )
    .expect("register pause");
    vm.register_host_fn("host:radio", "ping", "Unit ->{Async, IO} Unit", |_, _| {
        Ok(HostCallOutcome::Ready(EmbedValue::Unit))
    })
    .expect("register ping");
    vm.load_image(image).expect("load");
    (vm, radio)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Cost {
    /// Requests to the system for memory.
    requests: usize,
    /// Those of them that a slot would fit in.
    slot_sized: usize,
}

const fn cost(requests: usize, slot_sized: usize) -> Cost {
    Cost {
        requests,
        slot_sized,
    }
}

fn counted() -> Cost {
    cost(REQUESTS.with(Cell::get), SLOT_SIZED.with(Cell::get))
}

/// Runs `name` for `turns`: its answer, and what the process asked for from the
/// call to the answer.
fn run(image: &VmImage, name: &str, turns: i32) -> (EmbedValue, Cost) {
    let (mut vm, radio) = vm(image, matches!(name, "received" | "refused"));
    let export = vm.lookup_export("App.Main", name).expect(name);
    let received = [9; SLOT];
    let mut kept = None;
    let before = counted();
    vm.start_call(&export, &[EmbedValue::Int(turns)])
        .expect("start");
    let value = loop {
        match vm.run_until_idle().expect("step") {
            EmbedStepOutcome::Completed(CallOutcome::Returned(value)) => break value,
            EmbedStepOutcome::Idle { .. } => {}
            other => panic!("{name}: {other:?}"),
        }
        for (task, lease) in radio.0.take() {
            match lease {
                Some(lease) if name == "refused" => {
                    kept = Some(lease);
                    continue;
                }
                Some(lease) => vm.complete_lease(&lease, &received).expect("complete"),
                None => {}
            }
            vm.wake_host_task(task, &EmbedValue::Unit).expect("wake");
        }
    };
    let after = counted();
    if let Some(lease) = kept {
        vm.complete_lease(&lease, &[]).expect("the late end");
    }
    vm.shutdown().expect("nothing is left");
    let spent = cost(
        after.requests - before.requests,
        after.slot_sized - before.slot_sized,
    );
    (value, spent)
}

/// Each entry, what its turns find and leave, and the cost of one turn. The
/// numbers are exact, not limits: a change of the VM may move them.
const TURNS: [(&str, bool, i32, Cost); 6] = [
    // the loop alone, a host call without a lease, a slot that stays at home
    ("idle", false, 0, cost(29, 0)),
    ("called", false, 0, cost(42, 0)),
    ("taken", true, 0, cost(95, 0)),
    // the host gets a copy of the slot, and answers at once
    ("sent", true, 0, cost(113, 1)),
    // it keeps the lease, a second copy, and what it received goes in place
    ("received", true, 9, cost(119, 2)),
    // the only slot is with the host: refused without a copy or a block
    ("refused", false, 0, cost(94, 0)),
];

#[test]
fn a_lease_crosses_to_the_host_in_one_copy_and_back_in_place() {
    let image = compile_library_image(&[("/App/Main.fl", SOURCE)]);
    for (name, finds, last, expected) in TURNS {
        let [start, one, many] = [10, 11, 110].map(|turns| {
            let (value, spent) = run(&image, name, turns);
            let found = EmbedValue::Int(if finds { turns } else { 0 });
            let answer = EmbedValue::Tuple(vec![found, EmbedValue::Int(last)]);
            assert_eq!(value, answer, "{name}");
            spent
        });
        let turn = cost(
            one.requests - start.requests,
            one.slot_sized - start.slot_sized,
        );
        let hundred = cost(
            many.requests - start.requests,
            many.slot_sized - start.slot_sized,
        );
        assert_eq!(turn, expected, "{name}");
        assert_eq!(
            hundred,
            cost(100 * turn.requests, 100 * turn.slot_sized),
            "{name}: each turn takes the same"
        );
    }
}
