//! A lent pool slot and an arena buffer hold numbers with no pointers. A
//! module that knows the element type reads and writes them in Go's own type,
//! and an index of `Fin` is Go's `int32`; one that takes any type sees the
//! same elements.

use super::specialize_tests::{build_go_with, find_go_file, run_emitted_go};
use crate::codegen::go::specialize::SpecializeConfig;

const LIB: &str = r"module App.Lib exposing (last, sum)

import Buffer exposing (Size)
import BufferPool exposing (Slot)

@inline never
last : Size n -> Slot u n a ->{mut u} Option a
let last size slot =
  match Buffer.fin size (BufferPool.capacity slot - 1) with
  | Some at -> Some (BufferPool.read at slot)
  | None -> None

@inline never
sum : Size n -> Int -> Int -> Slot u n Int ->{mut u} Int
let sum size i total slot =
  match Buffer.fin size i with
  | Some at -> sum size (i + 1) (total + BufferPool.read at slot) slot
  | None -> total
";

const MAIN: &str = r#"module App.Main exposing (main)

import App.Lib as Lib
import Arena exposing (Element, Failure, Placed)
import Buffer exposing (Fin, Managed, Size)
import BufferPool exposing (Slot)
import Host
import List
import Platform

three : Size 3
let three = Buffer.next (Buffer.next Buffer.one)

wide : Size 512
let wide =
  let sixteen = Buffer.double (Buffer.double (Buffer.double (Buffer.double Buffer.one)))
  Buffer.double (Buffer.double (Buffer.double (Buffer.double (Buffer.double sixteen))))

placed : Unit ->{Scope s} Result Failure (Placed s Managed)
let placed () =
  match (Arena.allocator Arena.managed_memory, Arena.budget 8192) with
  | (Ok source, Some limit) -> Arena.make_in source limit
  | (Err failure, _) -> Err failure
  | (_, None) -> Err Arena.InvalidLayout

lent :
  Element a -> a -> Size n -> (forall (u : Region). Slot u n a ->{mut u} String) ->{State} String
let lent element fill capacity body = scope {
  match placed () with
  | Err _ -> "no arena"
  | Ok arena ->
    match BufferPool.make_in arena { element; align = 8; capacity } 1 fill with
    | Err _ -> "no pool"
    | Ok pool ->
      match BufferPool.acquire pool with
      | Err _ -> "no slot"
      | Ok lease ->
        let shown = BufferPool.borrow lease body
        BufferPool.release lease
        shown
}

at : Int -> Fin 3
let at i =
  match Buffer.fin three i with
  | Some x -> x
  | None -> at 0

kinds : Unit ->{State} List String
let kinds () = [
  lent Arena.u8 250u8 three (fun slot ->
    BufferPool.write (at 1) (BufferPool.read (at 0) slot + 9u8) slot
    show (BufferPool.copy_out slot, Lib.last three slot)
  ),
  lent Arena.u16 65535u16 three (fun slot ->
    BufferPool.write (at 2) (BufferPool.read (at 0) slot - 1u16) slot
    show (BufferPool.copy_out slot, Lib.last three slot)
  ),
  lent Arena.u32 4294967295u32 three (fun slot ->
    BufferPool.write (at 2) (BufferPool.read (at 0) slot - 1u32) slot
    show (BufferPool.copy_out slot, Lib.last three slot)
  ),
  lent Arena.i64 1i64 three (fun slot ->
    BufferPool.write (at 2) (BufferPool.read (at 0) slot - 3i64) slot
    show (BufferPool.copy_out slot, Lib.last three slot)
  ),
  lent Arena.f32 0.1f32 three (fun slot ->
    BufferPool.write (at 2) (BufferPool.read (at 0) slot + 1.0f32) slot
    show (BufferPool.copy_out slot, Lib.last three slot)
  ),
  lent Arena.f64 (-0.0) three (fun slot ->
    BufferPool.write (at 2) (BufferPool.read (at 0) slot + 0.5) slot
    show (BufferPool.copy_out slot, Lib.last three slot)
  ),
  lent Arena.i32 1000 wide (fun slot ->
    BufferPool.fill 3 slot
    match Buffer.fin wide 511 with
    | Some last -> slot |> BufferPool.write last 100000
    | None -> ()
    show (Lib.sum wide 0 0 slot, Lib.last wide slot)
  ),
]

scoped : Unit ->{State} String
let scoped () = scope {
  match placed () with
  | Err _ -> "no arena"
  | Ok arena ->
    match Arena.buffer_in arena { element = Arena.i32; align = 4; capacity = three } 300 with
    | Err _ -> "no buffer"
    | Ok buffer ->
      Arena.write (at 1) (Arena.read (at 0) buffer + 1) buffer
      show (Arena.copy_out buffer)
}

main : Unit ->{State, Host.Console} Unit
let main () =
  List.each Platform.stdout_line (kinds ())
  Platform.stdout_line (scoped ())
"#;

const WANT: &str = "\
([250, 3, 250], Some 250)
([65535, 65535, 65534], Some 65534)
([4294967295, 4294967295, 4294967294], Some 4294967294)
([1, 1, -2], Some -2)
([0.10000000149011612, 0.10000000149011612, 1.100000023841858], Some 1.100000023841858)
([-0, -0, 0.5], Some 0.5)
(101533, Some 100000)
[300, 301, 300]
";

#[test]
fn slots_and_arena_buffers_are_typed_in_debug_and_release() {
    for release in [false, true] {
        let (go, diags, _) = build_go_with(
            MAIN,
            &[("src/App/Lib.fl", LIB)],
            release,
            &SpecializeConfig::default(),
        );
        assert!(diags.is_empty(), "release {release}: {diags:?}");
        let main = find_go_file(&go, "m_App_Main.go");
        for elem in [
            "uint8", "uint16", "uint32", "int32", "int64", "float32", "float64",
        ] {
            assert!(
                main.contains(&format!("*flickrt.ArenaSlot[{elem}](")),
                "release {release}: an element of `{elem}` is boxed:\n{main}"
            );
        }
        let lib = find_go_file(&go, "m_App_Lib.go");
        assert!(
            lib.contains("flickrt.ArenaSlot[int32](") && lib.contains("flickrt.Opt[int32]"),
            "release {release}: an index of `Fin` is boxed:\n{lib}"
        );
        assert_eq!(run_emitted_go(&go), WANT, "release {release}");
    }
}
