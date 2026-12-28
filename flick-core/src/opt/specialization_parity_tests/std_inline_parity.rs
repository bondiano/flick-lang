//! Parity tests comparing `std`'s `@inline`-hinted `Option` and `Result`
//! combinators against separately compiled user-library equivalents and
//! unannotated same-named ordinary functions (#2095).

use super::{build_project, find_artifact, run_emitted_go};

fn js_export<'a>(src: &'a str, name: &str) -> &'a str {
    let marker = format!("export const {name}");
    let start = src
        .find(&marker)
        .unwrap_or_else(|| panic!("missing `{marker}` in:\n{src}"));
    let rest = &src[start..];
    let end = rest[marker.len()..]
        .find("\nexport ")
        .map_or(rest.len(), |idx| marker.len() + idx);
    &rest[..end]
}

fn go_fn<'a>(src: &'a str, name: &str) -> &'a str {
    let marker = format!("func F_Main__{name}(");
    let start = src
        .find(&marker)
        .unwrap_or_else(|| panic!("missing `{marker}` in:\n{src}"));
    let rest = &src[start..];
    let end = rest
        .find("\n}\n")
        .map_or(rest.len(), |idx| idx + "\n}\n".len());
    &rest[..end]
}

const USER_OPT: &str = "\
module UserOpt exposing (Maybe(..), Outcome(..), map_maybe, bind_maybe, with_default_maybe, is_some_maybe, is_none_maybe, map_outcome, map_err_outcome, bind_outcome, with_default_outcome)

type Maybe a = Nothing | Just a

type Outcome e a = Fail e | Good a

@inline
map_maybe : (a -> b) -> Maybe a -> Maybe b
let map_maybe f m =
  match m with
  | Nothing -> Nothing
  | Just x -> Just (f x)

@inline
bind_maybe : (a -> Maybe b) -> Maybe a -> Maybe b
let bind_maybe f m =
  match m with
  | Nothing -> Nothing
  | Just x -> f x

@inline
with_default_maybe : a -> Maybe a -> a
let with_default_maybe fallback m =
  match m with
  | Nothing -> fallback
  | Just x -> x

@inline
is_some_maybe : Maybe a -> Bool
let is_some_maybe m =
  match m with
  | Nothing -> false
  | Just _ -> true

@inline
is_none_maybe : Maybe a -> Bool
let is_none_maybe m = not (is_some_maybe m)

@inline
map_outcome : (a -> b) -> Outcome e a -> Outcome e b
let map_outcome f r =
  match r with
  | Fail e -> Fail e
  | Good x -> Good (f x)

@inline
map_err_outcome : (e -> e2) -> Outcome e a -> Outcome e2 a
let map_err_outcome f r =
  match r with
  | Fail e -> Fail (f e)
  | Good x -> Good x

@inline
bind_outcome : (a -> Outcome e b) -> Outcome e a -> Outcome e b
let bind_outcome f r =
  match r with
  | Fail e -> Fail e
  | Good x -> f x

@inline
with_default_outcome : a -> Outcome e a -> a
let with_default_outcome fallback r =
  match r with
  | Fail _ -> fallback
  | Good x -> x
";

const SHADOW: &str = "\
module Shadow exposing (with_default, head, is_empty)

with_default : Int -> Option Int -> Int
let with_default fallback value =
  match value with
  | None -> fallback + 100
  | Some x -> x + 1000

head : List Int -> Option Int
let head _ = Some 999

is_empty : List Int -> Bool
let is_empty _ = false
";

const APP: &str = "\
module Main exposing (std_twice_or_zero, user_twice_or_zero, std_bind_chain, user_bind_chain, std_result_val, user_result_val, std_result_err, user_result_err, std_unknown_cb, user_unknown_cb, std_partial_map, user_partial_map, shadow_wd, shadow_list, main)

import Host
import Int
import List
import Option
import Platform
import Result
import Shadow
import UserOpt exposing (Maybe(..), Outcome(..))

std_twice_or_zero : Option Int -> Int
let std_twice_or_zero value =
  value
  |> Option.map (* 2)
  |> Option.with_default 0

user_twice_or_zero : Maybe Int -> Int
let user_twice_or_zero value =
  value
  |> UserOpt.map_maybe (* 2)
  |> UserOpt.with_default_maybe 0

std_bind_chain : Option Int -> Int
let std_bind_chain value =
  value
  |> Option.bind (fun x -> if x > 0 then Some (x * 2) else None)
  |> Option.with_default 0

user_bind_chain : Maybe Int -> Int
let user_bind_chain value =
  value
  |> UserOpt.bind_maybe (fun x -> if x > 0 then Just (x * 2) else Nothing)
  |> UserOpt.with_default_maybe 0

std_result_val : Result String Int -> Int
let std_result_val r =
  r
  |> Result.map (* 2)
  |> Result.map_err (++ \"!\")
  |> Result.bind (fun n -> if n > 10 then Ok (n + 1) else Err \"small\")
  |> Result.with_default (-1)

user_result_val : Outcome String Int -> Int
let user_result_val r =
  r
  |> UserOpt.map_outcome (* 2)
  |> UserOpt.map_err_outcome (++ \"!\")
  |> UserOpt.bind_outcome (fun n -> if n > 10 then Good (n + 1) else Fail \"small\")
  |> UserOpt.with_default_outcome (-1)

std_result_err : Result String Int -> String
let std_result_err r =
  match r |> Result.map (* 2) |> Result.map_err (++ \"!\") with
  | Ok n -> \"ok:\" ++ show n
  | Err e -> \"err:\" ++ e

user_result_err : Outcome String Int -> String
let user_result_err r =
  match r |> UserOpt.map_outcome (* 2) |> UserOpt.map_err_outcome (++ \"!\") with
  | Good n -> \"ok:\" ++ show n
  | Fail e -> \"err:\" ++ e

std_unknown_cb : (Int -> Int) -> Option Int -> Option Int
let std_unknown_cb f v = Option.map f v

user_unknown_cb : (Int -> Int) -> Maybe Int -> Maybe Int
let user_unknown_cb f v = UserOpt.map_maybe f v

std_partial_map : Option Int -> Option Int
let std_partial_map = Option.map (* 2)

user_partial_map : Maybe Int -> Maybe Int
let user_partial_map = UserOpt.map_maybe (* 2)

shadow_wd : Option Int -> Int
let shadow_wd v = Shadow.with_default 5 v

shadow_list : List Int -> (Option Int, Bool)
let shadow_list xs = (Shadow.head xs, Shadow.is_empty xs)

main : Unit ->{Host.Arguments, Host.Console} Unit
let main () =
  let raw = Option.with_default \"\" (List.get 0 (Platform.args ()))
  let parsed = Int.parse raw
  let m =
    match parsed with
    | None -> Nothing
    | Some n -> Just n
  let res =
    match parsed with
    | None -> Err \"bad\"
    | Some n -> Ok n
  let out =
    match parsed with
    | None -> Fail \"bad\"
    | Some n -> Good n
  let cb = if raw == \"inc\" then (+ 1) else (+ 3)
  let std_u = Option.with_default (-9) (std_unknown_cb cb parsed)
  let usr_u = UserOpt.with_default_maybe (-9) (user_unknown_cb cb m)
  let std_p = Option.with_default (-9) (std_partial_map parsed)
  let usr_p = UserOpt.with_default_maybe (-9) (user_partial_map m)
  empty_ints : List Int
  let empty_ints = []
  Platform.stdout_line (show (
    (std_twice_or_zero parsed, user_twice_or_zero m),
    (std_bind_chain parsed, user_bind_chain m),
    (std_result_val res, user_result_val out),
    (std_result_err res, user_result_err out),
    (std_u, usr_u),
    (std_p, usr_p),
    (shadow_wd parsed, shadow_list []),
    (List.head empty_ints, List.is_empty empty_ints),
  ))
";

fn assert_js_parity(js_app: &str) {
    // Both `std` Option and user `Maybe` collapse to one branch with no
    // intermediate constructor or callback closure.
    for name in ["std_twice_or_zero", "user_twice_or_zero"] {
        let body = js_export(js_app, name);
        assert!(
            !body.contains("Option")
                && !body.contains("UserOpt")
                && !body.contains("some(")
                && !body.contains("Just#"),
            "{name} should eliminate intermediate option/maybe:\n{body}"
        );
        assert_eq!(
            body.matches("=>").count(),
            1,
            "{name} should allocate no callback closure:\n{body}"
        );
        assert_eq!(
            body.matches("if (").count(),
            1,
            "{name} should inspect a single branch:\n{body}"
        );
    }

    // Both `std` Result and user `Outcome` eliminate intermediate wrappers.
    for name in [
        "std_result_val",
        "user_result_val",
        "std_result_err",
        "user_result_err",
    ] {
        let body = js_export(js_app, name);
        assert!(
            !body.contains("Result") && !body.contains("UserOpt"),
            "{name} should eliminate combinator calls:\n{body}"
        );
        assert_eq!(
            body.matches("=>").count(),
            1,
            "{name} should allocate no callback closures:\n{body}"
        );
    }

    // Unknown callbacks stay calls for both `std` and user libraries.
    assert!(
        js_export(js_app, "std_unknown_cb").contains("map_pure"),
        "std unknown callback should stay a call:\n{}",
        js_export(js_app, "std_unknown_cb")
    );
    assert!(
        js_export(js_app, "user_unknown_cb").contains("map_maybe"),
        "user unknown callback should stay a call:\n{}",
        js_export(js_app, "user_unknown_cb")
    );

    // Partial application with a known callback specializes into a surviving
    // callable function for both `std` and user libraries.
    for name in ["std_partial_map", "user_partial_map"] {
        let body = js_export(js_app, name);
        assert!(
            body.contains("=>") && !body.contains("map_pure") && !body.contains("map_maybe"),
            "{name} should produce a specialized surviving callable:\n{body}"
        );
    }

    // Unannotated same-named ordinary functions keep their calls and bodies.
    assert!(
        js_export(js_app, "shadow_wd").contains("Shadow.with_default"),
        "unannotated Shadow.with_default must not be inlined:\n{}",
        js_export(js_app, "shadow_wd")
    );
    assert!(
        js_export(js_app, "shadow_list").contains("Shadow.head")
            && js_export(js_app, "shadow_list").contains("Shadow.is_empty"),
        "unannotated Shadow.head/is_empty must not be inlined:\n{}",
        js_export(js_app, "shadow_list")
    );
}

fn assert_go_parity(go_app: &str) {
    for name in ["std_twice_or_zero", "user_twice_or_zero"] {
        let body = go_fn(go_app, name);
        assert!(
            !body.contains("F_Option__")
                && !body.contains("F_UserOpt__")
                && !body.contains("flickrt.Some(")
                && !body.contains("NewData("),
            "Go {name} should eliminate intermediate option/maybe:\n{body}"
        );
        assert_eq!(
            body.matches("func ").count() + body.matches("func(").count(),
            1,
            "Go {name} should allocate no callback closure:\n{body}"
        );
    }

    for name in [
        "std_result_val",
        "user_result_val",
        "std_result_err",
        "user_result_err",
    ] {
        let body = go_fn(go_app, name);
        assert!(
            !body.contains("F_Result__") && !body.contains("F_UserOpt__"),
            "Go {name} should eliminate combinator calls:\n{body}"
        );
    }

    assert!(
        go_fn(go_app, "main").contains("F_Shadow__with_default"),
        "Go unannotated Shadow.with_default must not be inlined:\n{}",
        go_fn(go_app, "main")
    );
}

#[test]
fn std_option_and_result_match_user_library_combinators_without_builtin_privilege_2095() {
    let files = [
        ("src/UserOpt.fl", USER_OPT),
        ("src/Shadow.fl", SHADOW),
        ("src/Main.fl", APP),
    ];
    let (_js_dbg, go_dbg) = build_project("Main", "src/Main.fl", &files, false);
    let (js_rel, go_rel) = build_project("Main", "src/Main.fl", &files, true);

    assert_js_parity(find_artifact(&js_rel, "Main.js"));
    // Both defining modules retain their exported callable implementations.
    assert!(
        find_artifact(&js_rel, "Option.js").contains("export const map_pure"),
        "Option.js must keep callable map_pure"
    );
    assert!(
        find_artifact(&js_rel, "UserOpt.js").contains("export const map_maybe"),
        "UserOpt.js must keep callable map_maybe"
    );
    assert_go_parity(find_artifact(&go_rel, "m_Main.go"));

    let cases: &[(&[&str], &str)] = &[
        (
            &["absent"],
            "((0, 0), (0, 0), (-1, -1), (\"err:bad!\", \"err:bad!\"), (-9, -9), (-9, -9), (105, (Some 999, false)), (None, true))\n",
        ),
        (
            &["21"],
            "((42, 42), (42, 42), (43, 43), (\"ok:42\", \"ok:42\"), (24, 24), (42, 42), (1021, (Some 999, false)), (None, true))\n",
        ),
        (
            &["3"],
            "((6, 6), (6, 6), (-1, -1), (\"ok:6\", \"ok:6\"), (6, 6), (6, 6), (1003, (Some 999, false)), (None, true))\n",
        ),
    ];
    for &(args, expected) in cases {
        let dbg_out = run_emitted_go(&go_dbg, args);
        let rel_out = run_emitted_go(&go_rel, args);
        assert_eq!(dbg_out, expected, "Go debug mismatch for args {args:?}");
        assert_eq!(rel_out, expected, "Go release mismatch for args {args:?}");
    }
}
