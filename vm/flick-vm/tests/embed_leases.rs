//! A pool slot in the hands of a host operation. The scripted radio below
//! works by itself: it starts when the program calls it and ends when a test
//! says so, not when the program stops waiting for it.

mod embed_rust_support;

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::LazyLock;

use embed_rust_support::compile_library_image;
use flick_vm::embed::{
    CallOutcome, EmbedError, EmbedStepOutcome, EmbedValue, EmbeddedVm, HostCallOutcome, HostLease,
    HostTaskId,
};
use flick_vm::image::VmImage;
use flick_vm::sandbox::SandboxConfig;

const SOURCE: &str = r#"
module App.Main exposing (filled, two_pools, cancelled, closed, sample)

import Arena
import Buffer
import BufferPool exposing (BufferPool, Lease)
import List
import Result
import Static exposing (Area)
import UInt8

exchange : Lease t m n UInt8 ->{Async, IO} Unit
foreign effect exchange from "host:radio" "exchange"
  retention call
  reviewed "radio@1"

pause : Unit ->{Async, IO} Unit
foreign effect pause from "host:radio" "pause"

quiet : Failure e -> Unit
let quiet _ = ()

pool : Int -> Int ->{State, Scope s} Option (BufferPool s Buffer.Managed 2 UInt8)
let pool budget count =
  match (Arena.allocator Arena.managed_memory, Arena.budget budget) with
  | (Ok source, Some limit) ->
    match Arena.make_in source limit with
    | Ok arena ->
      let layout = { element = Arena.u8; align = 1; capacity = Buffer.next Buffer.one }
      Result.to_option (BufferPool.make_in arena layout count 0)
    | Err _ -> None
  | _ -> None

contents : Lease t m 2 UInt8 ->{State} List Int
let contents lease =
  let bytes = BufferPool.borrow lease (BufferPool.copy_out _)
  BufferPool.release lease
  List.map UInt8.to_int bytes

/// The bytes of the slot the program gets next.
next : BufferPool s Buffer.Managed 2 UInt8 ->{State} List Int
let next slots = scope {
  match BufferPool.acquire slots with
  | Ok lease -> contents lease
  | Err BufferPool.Exhausted -> []
}

filled : Unit ->{Async, IO, State} (List Int, Int)
let filled () = scope {
  match pool 64 1 with
  | None -> ([], -1)
  | Some slots ->
    match BufferPool.acquire slots with
    | Err BufferPool.Exhausted -> ([], -2)
    | Ok lease ->
      BufferPool.borrow lease (BufferPool.fill 5 _)
      exchange lease
      let bytes = contents lease
      (bytes, BufferPool.free slots)
}

two_pools : Unit ->{Async, IO, State} List Int
let two_pools () = scope {
  match (pool 64 1, pool 64 1) with
  | (Some a, Some b) ->
    match (BufferPool.acquire a, BufferPool.acquire b) with
    | (Ok first, Ok second) ->
      exchange first
      exchange second
      contents first ++ contents second
    | (Ok lease, Err _) -> contents lease
    | (Err _, Ok lease) -> contents lease
    | (Err _, Err _) -> []
  | _ -> []
}

/// Starts an exchange and stops waiting for it.
give_up : BufferPool s Buffer.Managed 2 UInt8 ->{Async, IO, State} Unit
let give_up slots =
  scope owner {
    let _child =
      Fiber.spawn
        owner
        quiet
        (task {
          scope {
            match BufferPool.acquire slots with
            | Ok lease ->
              BufferPool.borrow lease (BufferPool.fill 5 _)
              exchange lease
              BufferPool.release lease
            | Err BufferPool.Exhausted -> ()
          }
        })
    pause ()
  }

cancelled : Unit ->{Async, IO, State} (Int, List Int, Int, List Int)
let cancelled () = scope {
  match pool 64 1 with
  | None -> (-1, [], -1, [])
  | Some slots ->
    give_up slots
    let kept = BufferPool.free slots
    let refused = next slots
    pause ()
    (kept, refused, BufferPool.free slots, next slots)
}

closed : Unit ->{Async, IO, State} List Int
let closed () =
  scope {
    match pool 4096 1 with
    | None -> ()
    | Some slots -> give_up slots
  }
  pause ()
  scope {
    match pool 4096 1 with
    | None -> []
    | Some slots -> next slots
  }

area : Area Buffer.Managed 2 UInt8
let area =
  Static.area Arena.managed_memory { element = Arena.u8; align = 1; capacity = Buffer.next Buffer.one } 3

/// One exchange on storage that outlives the call.
sample : Unit ->{Async, IO, State} List Int
let sample () = scope {
  match Static.claim area with
  | Err Static.Claimed -> []
  | Ok lease ->
    exchange lease
    contents lease
}
"#;

/// What the program asked the radio for, oldest first.
#[derive(Clone, Default)]
struct Radio(Rc<RefCell<Vec<(HostTaskId, HostLease)>>>);

impl Radio {
    fn last(&self) -> (HostTaskId, HostLease) {
        self.0.borrow().last().expect("an exchange").clone()
    }
}

static IMAGE: LazyLock<VmImage> =
    LazyLock::new(|| compile_library_image(&[("/App/Main.fl", SOURCE)]));

/// `answers` exchanges end within their call, and every later one goes on.
fn vm(answers: usize) -> (EmbeddedVm, Radio) {
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
    let radio = Radio::default();
    let calls = radio.clone();
    let exchange = "forall t m n. Lease t m n UInt8 ->{Async, IO} Unit";
    vm.register_host_fn("host:radio", "exchange", exchange, move |ctx, args| {
        let lease = args[0].as_lease().expect("a lease").clone();
        let task = ctx.next_task_id();
        calls.0.borrow_mut().push((task, lease));
        Ok(if calls.0.borrow().len() > answers {
            HostCallOutcome::Suspend(task)
        } else {
            HostCallOutcome::Ready(EmbedValue::Unit)
        })
    })
    .expect("register exchange");
    vm.register_host_fn(
        "host:radio",
        "pause",
        "Unit ->{Async, IO} Unit",
        |ctx, _| Ok(HostCallOutcome::Suspend(ctx.next_task_id())),
    )
    .expect("register pause");
    vm.load_image(&IMAGE).expect("load");
    (vm, radio)
}

fn start(vm: &mut EmbeddedVm, name: &str) {
    let export = vm.lookup_export("App.Main", name).expect(name);
    vm.start_call(&export, &[EmbedValue::Unit]).expect("start");
}

fn idle(vm: &mut EmbeddedVm) -> Vec<HostTaskId> {
    match vm.run_until_idle().expect("step") {
        EmbedStepOutcome::Idle {
            pending_host_tasks, ..
        } => pending_host_tasks,
        other => panic!("the program waits for the radio, not {other:?}"),
    }
}

fn wake(vm: &mut EmbeddedVm, task: HostTaskId) {
    vm.wake_host_task(task, &EmbedValue::Unit).expect("wake");
}

fn end(vm: &mut EmbeddedVm) -> EmbedValue {
    match vm.run_until_idle().expect("step") {
        EmbedStepOutcome::Completed(CallOutcome::Returned(value)) => value,
        other => panic!("the program returns, not {other:?}"),
    }
}

fn ints(items: &[i32]) -> EmbedValue {
    EmbedValue::List(items.iter().copied().map(EmbedValue::Int).collect())
}

/// Lets the program give up its exchange; the task it waits for now.
fn give_up(vm: &mut EmbeddedVm, radio: &Radio) -> HostTaskId {
    let tasks = idle(vm);
    let (exchange, _) = radio.last();
    assert_eq!(tasks.len(), 2, "the exchange and the pause");
    let pause = tasks.into_iter().find(|task| *task != exchange);
    wake(vm, pause.expect("a pause"));
    let tasks = idle(vm);
    assert!(!tasks.contains(&exchange), "nobody waits for the exchange");
    assert_eq!(
        vm.wake_host_task(exchange, &EmbedValue::Unit),
        Err(EmbedError::UnknownHostTask(exchange))
    );
    tasks[0]
}

#[test]
fn a_program_goes_on_with_its_slot_only_after_the_operation_ended() {
    let (mut vm, radio) = vm(0);
    start(&mut vm, "filled");
    let tasks = idle(&mut vm);
    let (task, lease) = radio.last();
    assert_eq!(tasks, [task]);
    assert_eq!(lease.bytes(), [5, 5]);
    // an answer before the end, and more bytes than the slot has
    let early = vm.wake_host_task(task, &EmbedValue::Unit);
    assert!(matches!(early, Err(EmbedError::HostError(_))), "{early:?}");
    let early = vm.fail_host_task(task, &EmbedValue::Unit);
    assert!(matches!(early, Err(EmbedError::HostError(_))), "{early:?}");
    let long = vm.complete_lease(&lease, &[1, 2, 3]);
    assert!(matches!(long, Err(EmbedError::HostError(_))), "{long:?}");
    assert_eq!(idle(&mut vm), [task]);
    assert_eq!(vm.complete_lease(&lease, &[7]), Ok(()));
    assert_eq!(vm.complete_lease(&lease, &[8]), Err(EmbedError::StaleLease));
    wake(&mut vm, task);
    let result = EmbedValue::Tuple(vec![ints(&[7, 5]), EmbedValue::Int(1)]);
    assert_eq!(end(&mut vm), result);
    assert_eq!(vm.complete_lease(&lease, &[]), Err(EmbedError::StaleLease));
}

#[test]
fn an_ended_operation_does_not_end_one_on_another_pool() {
    let (mut vm, radio) = vm(1);
    start(&mut vm, "two_pools");
    let tasks = idle(&mut vm);
    let (task, second) = radio.last();
    let (_, first) = radio.0.borrow()[0].clone();
    assert_eq!(tasks, [task], "the first exchange ended within its call");
    assert_eq!(
        vm.complete_lease(&first, &[9, 9]),
        Err(EmbedError::StaleLease)
    );
    assert!(vm.wake_host_task(task, &EmbedValue::Unit).is_err());
    assert_eq!(vm.complete_lease(&second, &[1, 2]), Ok(()));
    wake(&mut vm, task);
    assert_eq!(end(&mut vm), ints(&[0, 0, 1, 2]));
}

#[test]
fn a_cancelled_operation_keeps_its_slot_until_it_ends() {
    let (mut vm, radio) = vm(0);
    start(&mut vm, "cancelled");
    let pause = give_up(&mut vm, &radio);
    let (_, lease) = radio.last();
    assert_eq!(vm.complete_lease(&lease, &[9, 9]), Ok(()));
    assert_eq!(
        vm.complete_lease(&lease, &[8, 8]),
        Err(EmbedError::StaleLease)
    );
    wake(&mut vm, pause);
    // the bytes that came too late are nowhere in the slot
    let result = [
        EmbedValue::Int(0),
        ints(&[]),
        EmbedValue::Int(1),
        ints(&[5, 5]),
    ];
    assert_eq!(end(&mut vm), EmbedValue::Tuple(result.to_vec()));
}

#[test]
fn a_closed_arena_goes_back_once_when_its_operation_ends() {
    let (mut vm, radio) = vm(0);
    start(&mut vm, "closed");
    let pause = give_up(&mut vm, &radio);
    let (_, lease) = radio.last();
    let kept = vm.heap_live_bytes();
    assert_eq!(vm.complete_lease(&lease, &[9, 9]), Ok(()));
    let freed = kept - vm.heap_live_bytes();
    assert!(freed >= 4096, "{freed} bytes went back");
    let left = vm.heap_live_bytes();
    assert_eq!(vm.complete_lease(&lease, &[]), Err(EmbedError::StaleLease));
    assert_eq!(vm.heap_live_bytes(), left);
    wake(&mut vm, pause);
    assert_eq!(end(&mut vm), ints(&[0, 0]));
}

#[test]
fn an_area_stays_claimed_after_the_call_until_the_operation_ends() {
    let (mut vm, radio) = vm(0);
    start(&mut vm, "sample");
    idle(&mut vm);
    let (_, lease) = radio.last();
    vm.abandon_call().expect("abandon");
    start(&mut vm, "sample");
    assert_eq!(end(&mut vm), ints(&[]), "claimed by the operation");
    assert_eq!(vm.complete_lease(&lease, &[9, 9]), Ok(()));
    start(&mut vm, "sample");
    let task = idle(&mut vm)[0];
    let (_, next) = radio.last();
    assert_eq!(next.bytes(), [3, 3]);
    // the same slot, but not the same operation
    assert_eq!(vm.complete_lease(&lease, &[]), Err(EmbedError::StaleLease));
    assert_eq!(vm.complete_lease(&next, &[4, 4]), Ok(()));
    wake(&mut vm, task);
    assert_eq!(end(&mut vm), ints(&[4, 4]));
}

/// The number of a host task starts at 1 in every VM, so an answer to a task
/// of the VM before a reset fits one after it. The lease does not.
#[test]
fn an_operation_from_before_a_reset_ends_nothing_in_the_new_vm() {
    let (mut old, old_radio) = vm(0);
    start(&mut old, "sample");
    idle(&mut old);
    let (old_task, old_lease) = old_radio.last();
    old.shutdown().expect("shutdown");
    drop(old);

    let (mut vm, radio) = vm(0);
    start(&mut vm, "sample");
    let task = idle(&mut vm)[0];
    let (_, lease) = radio.last();
    assert_eq!(old_task, task, "both VMs give their first task one number");
    assert_eq!(
        vm.complete_lease(&old_lease, &[9, 9]),
        Err(EmbedError::StaleLease)
    );
    let late = vm.wake_host_task(old_task, &EmbedValue::Unit);
    assert!(matches!(late, Err(EmbedError::HostError(_))), "{late:?}");
    assert_eq!(vm.complete_lease(&lease, &[4, 4]), Ok(()));
    wake(&mut vm, task);
    assert_eq!(end(&mut vm), ints(&[4, 4]));
}
