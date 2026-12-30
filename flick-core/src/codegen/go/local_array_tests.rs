//! A local array of numbers or `Bool` keeps them in Go's own types: a module
//! that knows the element type reaches the packed slot with no boxes, one that
//! takes any type sees the same array, and any other element stays a `Value`.

use super::specialize_tests::{build_go_with, find_go_file, run_emitted_go};
use crate::codegen::go::specialize::SpecializeConfig;

/// Functions of elements of any type and of one, compiled as a module of
/// their own.
const LIB: &str = r"module App.Lib exposing (first, put, total)

@inline never
first : Local.Array.Array s a ->{mut s} Option a
let first a = a[0]

@inline never
put : Local.Array.Array s a -> Int -> a ->{mut s} Bool
let put a i x = Local.Array.try_set a i x

@inline never
total : Local.Array.Array s UInt8 ->{mut s} UInt8
let total a =
  let mut i = 0
  let mut sum = 0u8
  while i < Local.Array.length a do
    match a[i] with
    | Some x -> sum = sum + x
    | None -> ()
    i = i + 1
  sum
";

const MAIN: &str = r#"module App.Main exposing (main)

import App.Lib as Lib
import Codec
import Host
import Platform
import Result
import Schema

bytes : Int -> (Option UInt8, List Bool, UInt8, List UInt8)
let bytes n = mut {
  let a = Local.Array.make n 250u8
  let done = [Lib.put a 0 3u8, Local.Array.try_set a 1 4u8, Lib.put a n 5u8]
  (Lib.first a, done, Lib.total a, Local.Array.to_list a)
}

kinds : Int -> String
let kinds n = mut {
  let shorts = Local.Array.make n 65535u16
  let ints = Local.Array.make n (-1)
  let singles = Local.Array.make n 0.1f32
  let texts = Local.Array.make n "a"
  try
    Local.Array.set shorts 0 (Local.Array.get shorts 1 - 1u16)
    Local.Array.set ints 0 (Local.Array.get ints 1 - 1)
    Local.Array.set singles 0 (Local.Array.get singles 1 + 1.0f32)
    Local.Array.set texts 0 (Local.Array.get texts 1 ++ "b")
    show (Lib.first shorts, Lib.first ints, Lib.first singles, Lib.first texts)
  with
  | Local.Array.IndexError e -> show e.index
}

// An `Unknown` has any type of Go's: one array holds several of them
mixed : Unit -> List Bool
let mixed () = mut {
  let a = Local.Array.make 2 (Codec.value_to_unknown 1)
  let alias = a
  ignore (Lib.put a 1 (Codec.value_to_unknown "one"))
  match (alias[0], Lib.first alias, a[1]) with
  | (Some x, Some y, Some z) -> [
    Result.is_ok (Schema.validate Schema.int x),
    Result.is_ok (Schema.validate Schema.int y),
    Result.is_ok (Schema.validate Schema.string z),
  ]
  | _ -> []
}

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line (show (bytes 3))
  Platform.stdout_line (kinds 2)
  Platform.stdout_line (kinds 1)
  Platform.stdout_line (show (mixed ()))
"#;

const WANT: &str = "\
(Some 3, [true, true, false], 1, [3, 4, 250])
(Some 65534, Some -2, Some 1.100000023841858, Some \"ab\")
1
[true, true, true]
";

#[test]
fn numbers_are_packed_across_modules_in_debug_and_release() {
    for release in [false, true] {
        let (go, diags, _) = build_go_with(
            MAIN,
            &[("src/App/Lib.fl", LIB)],
            release,
            &SpecializeConfig::default(),
        );
        assert!(diags.is_empty(), "release {release}: {diags:?}");
        let lib = find_go_file(&go, "m_App_Lib.go");
        // release puts the element straight into the arm of the match
        let read = if release { "Slot" } else { "Read" };
        assert!(
            lib.contains(&format!("flickrt.LocalArray{read}[uint8](")),
            "release {release}: a read of `UInt8` boxes the element:\n{lib}"
        );
        let main = find_go_file(&go, "m_App_Main.go");
        for elem in ["uint8", "uint16", "int32", "float32"] {
            assert!(
                main.contains(&format!("flickrt.LocalArraySlot[{elem}](")),
                "release {release}: an access of `{elem}` boxes:\n{main}"
            );
        }
        assert!(
            !main.contains("flickrt.LocalArraySlot[string]("),
            "release {release}: a string has no packed slot:\n{main}"
        );
        assert_eq!(run_emitted_go(&go), WANT, "release {release}");
    }
}
