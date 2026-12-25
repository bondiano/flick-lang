//! A `Static.area` belongs to the session: each evaluation finds what the last
//! one wrote, on every tier, and closing the session gives its storage back.

mod embed_rust_support;

use embed_rust_support::compile_library_image;
use flick_core::ir::memory::Name;
use flick_vm::reference::HostMode;
use flick_vm::session::{EvalOutcome, ExecutionTier, StepEvalOutcome, VmSession};

const SOURCE: &str = r"
module App.Main exposing (first, second, third, visit)

import Arena
import Buffer
import BufferPool
import Static exposing (Area, Claimed(..))
import UInt8

visited : Area Buffer.Managed 1 UInt8
let visited =
  Static.area Arena.managed_memory { element = Arena.u8; align = 1; capacity = Buffer.one } 0

visit : Unit ->{State} Int
let visit () = scope {
  match Static.claim visited with
  | Err Claimed -> -1
  | Ok lease ->
    let seen =
      BufferPool.borrow lease (fun slot ->
        match Buffer.fin Buffer.one 0 with
        | None -> -2
        | Some at ->
          let seen = UInt8.to_int (BufferPool.read at slot) + 1
          BufferPool.write at (UInt8.wrapping_from_int seen) slot
          seen
      )
    BufferPool.release lease
    seen
}

let first = task { visit () }
let second = task { visit () }
let third = task { visit () }
";

fn name(name: &str) -> Name {
    Name::new("App.Main", name)
}

fn seen(count: usize) -> EvalOutcome {
    EvalOutcome::Value {
        rendered: count.to_string(),
        stdout: String::new(),
    }
}

/// Evaluates on each of `tiers` in turn, in one session.
fn visits(tiers: [ExecutionTier; 3]) {
    let program = compile_library_image(&[("/App/Main.fl", SOURCE)]);
    let program = program.program();
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    let entries = ["first", "second", "third"];
    for (at, (tier, entry)) in tiers.into_iter().zip(entries).enumerate() {
        session.set_tier(tier);
        let outcome = session.eval_phrase(program, &name(entry), None, true, None);
        assert_eq!(outcome, seen(at + 1), "phrase {at} of {tiers:?}");
    }
    // a stepped call syncs its state on another path
    for (at, tier) in tiers.into_iter().enumerate() {
        let task = session.start_step_call(&name("visit"), tier);
        let outcome = session.finish_step_eval(task.expect("start")).expect("end");
        assert_eq!(outcome, seen(at + 4), "stepped call {at} of {tiers:?}");
    }
    assert_eq!(session.shutdown(), Ok(()), "zero leaks on {tiers:?}");
}

#[test]
fn a_session_keeps_a_static_area_on_every_tier() {
    use ExecutionTier::{Engine, EngineNative, Reference};
    for tiers in [
        [Reference; 3],
        [Engine; 3],
        [EngineNative; 3],
        [Reference, Engine, EngineNative],
        [EngineNative, Reference, Engine],
    ] {
        visits(tiers);
    }
}

/// Saves after every step of a call, so also while the call holds the lease.
#[test]
fn an_image_saves_neither_an_area_nor_its_lease() {
    use ExecutionTier::{Engine, Reference};
    let program = compile_library_image(&[("/App/Main.fl", SOURCE)]);
    for tier in [Reference, Engine] {
        let mut session = VmSession::with_host_mode(HostMode::Deterministic);
        let first = session.eval_phrase(program.program(), &name("first"), None, true, None);
        assert_eq!(first, seen(1));
        let task = session
            .start_step_call(&name("visit"), tier)
            .expect("start");
        let mut steps = 0;
        loop {
            let saved = session.save_image(None).map(|_| ());
            let error = saved.expect_err("a handle").to_string();
            assert!(
                error.contains("App.Main.visited") && error.contains("scoped arena handle"),
                "step {steps} on {tier:?}: {error}"
            );
            if let StepEvalOutcome::Finished(outcome) = session.step_eval(task, 1).expect("step") {
                assert_eq!(outcome, seen(2));
                break;
            }
            steps += 1;
        }
        assert!(steps > 10, "{steps} steps on {tier:?}");
        assert_eq!(session.shutdown(), Ok(()));
    }
}
