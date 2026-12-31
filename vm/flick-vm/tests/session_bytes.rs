//! Slices of `Bytes` share storage in a session, and an image keeps each of
//! them as bytes of its own.

mod embed_rust_support;

use embed_rust_support::compile_library_image;
use flick_core::ir::memory::Name;
use flick_vm::reference::HostMode;
use flick_vm::session::{EvalOutcome, ExecutionTier, VmSession};

/// `half` is all that is left of a value of twice its size.
const SOURCE: &str = r#"
module App.Main exposing (half, nested, ends)

import Bytes exposing (Bytes)
import Option
import String

let part = Option.with_default Bytes.empty _

let half =
  part (Bytes.slice 32768 65536 (Bytes.encode_utf8 (String.repeat 32768 "a" ++ String.repeat 32768 "b")))

let nested = part (Bytes.slice 1 32767 half)

ends : Unit -> List (Int, Option Int, Option Int, Option Int)
let ends () =
  let of bytes = (Bytes.length bytes, Bytes.at 0 bytes, Bytes.at 32765 bytes, Bytes.at 32767 bytes)
  [of half, of nested]
"#;

const ENDS: &str = "[(32768, Some 98, Some 98, Some 98), (32766, Some 98, Some 98, None)]";

fn name(name: &str) -> Name {
    Name::new("App.Main", name)
}

fn sees_the_ends(session: &mut VmSession, tier: ExecutionTier) {
    let task = session.start_step_call(&name("ends"), tier);
    let outcome = session.finish_step_eval(task.expect("start")).expect("end");
    let EvalOutcome::Value { rendered, .. } = outcome else {
        panic!("{outcome:?} on {tier:?}");
    };
    assert_eq!(rendered, ENDS, "{tier:?}");
}

#[test]
fn an_image_keeps_the_bytes_of_a_slice_and_not_of_the_whole() {
    use ExecutionTier::{Engine, EngineNative, Reference};
    let program = compile_library_image(&[("/App/Main.fl", SOURCE)]);
    for tier in [Reference, Engine, EngineNative] {
        let mut session = VmSession::with_host_mode(HostMode::Deterministic);
        session.set_tier(tier);
        session.eval_phrase(program.program(), &name("nested"), None, true, None);
        sees_the_ends(&mut session, tier);
        let image = session.save_image_bytes(None).expect("saved");
        assert_eq!(session.shutdown(), Ok(()), "zero leaks on {tier:?}");
        // two slices of 32 KiB at two bytes each, and the program
        assert!(image.len() < 3 * 65_536, "{} bytes", image.len());

        let mut restored = VmSession::with_host_mode(HostMode::Deterministic);
        restored.load_image_bytes(&image).expect("loaded");
        sees_the_ends(&mut restored, tier);
        assert_eq!(restored.shutdown(), Ok(()), "zero leaks on {tier:?}");
    }
}
