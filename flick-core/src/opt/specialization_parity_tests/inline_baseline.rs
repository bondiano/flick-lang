//! Two-module unannotated baseline pinning the boundary between inlining,
//! constant evaluation and a retained runtime call across JS and Go (#2089).
//!
//! ## Baseline provenance
//! - Checkout revision: `3f7dc61a5` (before `#2092` applies `@inline` hints)
//! - Official component pins:
//!   - `flick/js` `0.4.0` (`sha256: bde135d47fd71caa3763da8679e286bccbed422c65688f237257830e7bb32834`)
//!   - `flick/go` `0.4.0` (`sha256: 81d27cbc93996acc76f1d6c563e1d152a21d6af3e1065be880108a984e365150`)
//! - Replay commands:
//!   - `cargo test -p flick-core --lib opt::specialization_parity_tests::inline_baseline`
//!   - `cargo test -p flick --test opt_specialization_parity unannotated_two_module_inline_eval_call_baseline_2089 -- --ignored`

use super::{build_project, find_artifact, run_emitted_go};

pub(super) const LIB_SRC: &str = "\
module Lib exposing (Maybe(..), inc, score, shifted, add_by, map_maybe, with_default)

delta : Int
let delta = 10

inc : Int -> Int
let inc x = x + 1

score : { score : Int } -> Int
let score recd = recd.score

shifted : Int -> Int
let shifted x = x + delta

add_by : Int -> Int -> Int
let add_by a b = a + b

type Maybe a = Nothing | Just a

map_maybe : (a -> b) -> Maybe a -> Maybe b
let map_maybe f m =
  match m with
  | Nothing -> Nothing
  | Just x -> Just (f x)

with_default : a -> Maybe a -> a
let with_default fallback m =
  match m with
  | Nothing -> fallback
  | Just x -> x
";

pub(super) const APP_SRC: &str = "\
module Main exposing (same, other, known, via_field, via_private, partial_call, maybe_known, maybe_runtime, main)

import Host
import Lib exposing (Maybe(..))
import List
import Platform

inc : Int -> Int
let inc x = x + 1

same : Int -> Int
let same x = inc x

other : Int -> Int
let other x = Lib.inc x

known : Int
let known = Lib.inc 41

via_field : { score : Int } -> Int
let via_field row = Lib.score row

via_private : Int -> Int
let via_private x = Lib.shifted x

partial_call : Int -> Int
let partial_call x =
  let plus5 = Lib.add_by 5
  plus5 x

maybe_known : Maybe Int -> Int
let maybe_known value =
  value
  |> Lib.map_maybe (fun x -> x * 2)
  |> Lib.with_default 0

maybe_runtime : (Int -> Int) -> Maybe Int -> Int
let maybe_runtime f value =
  value
  |> Lib.map_maybe f
  |> Lib.with_default 0

choose_cb : Int -> (Int -> Int)
let choose_cb n = if n % 2 == 0 then (fun x -> x * 3) else (fun x -> x + 7)

main : Unit ->{Host.Arguments, Host.Console} Unit
let main () =
  let n = List.length (Platform.args ())
  let max_int = if n >= 0 then 2147483647 else 0
  let dyn_maybe = if n == 0 then Nothing else Just (n * 7)
  let cb = choose_cb n
  Platform.stdout_line (show (same n))
  Platform.stdout_line (show (other n))
  Platform.stdout_line (show known)
  Platform.stdout_line (show (via_field { score = n }))
  Platform.stdout_line (show (same 2147483647))
  Platform.stdout_line (show (other 2147483647))
  Platform.stdout_line (show (same max_int))
  Platform.stdout_line (show (other max_int))
  Platform.stdout_line (show (via_private n))
  Platform.stdout_line (show (partial_call n))
  Platform.stdout_line (show (maybe_known Nothing))
  Platform.stdout_line (show (maybe_known (Just 21)))
  Platform.stdout_line (show (maybe_known dyn_maybe))
  Platform.stdout_line (show (maybe_runtime cb Nothing))
  Platform.stdout_line (show (maybe_runtime cb (Just 21)))
  Platform.stdout_line (show (maybe_runtime cb dyn_maybe))
";

pub(super) const EXPECTED_ZERO_ARGS: &str = "\
1
1
42
0
-2147483648
-2147483648
-2147483648
-2147483648
10
5
0
42
0
0
63
0
";

pub(super) const EXPECTED_THREE_ARGS: &str = "\
4
4
42
3
-2147483648
-2147483648
-2147483648
-2147483648
13
8
0
42
42
0
28
28
";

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

fn assert_js_baseline(js_dbg_app: &str, js_rel_app: &str) {
    assert!(
        js_export(js_dbg_app, "same").contains("inc("),
        "{js_dbg_app}"
    );
    assert!(
        js_export(js_dbg_app, "other").contains("Lib.inc("),
        "{js_dbg_app}"
    );
    assert!(
        js_export(js_dbg_app, "known").contains("Lib.inc("),
        "{js_dbg_app}"
    );
    assert!(
        js_export(js_dbg_app, "via_field").contains("Lib.score("),
        "{js_dbg_app}"
    );

    let js_same = js_export(js_rel_app, "same");
    assert!(
        !js_same.contains("inc(") && js_same.contains("+ 1 | 0"),
        "expected inlined local addition:\n{js_same}"
    );
    let js_other = js_export(js_rel_app, "other");
    assert!(
        js_other.contains("Lib.inc("),
        "unannotated dynamic import must stay a call:\n{js_other}"
    );
    let js_known = js_export(js_rel_app, "known");
    assert!(
        !js_known.contains("Lib.inc") && js_known.contains("42"),
        "closed imported call must fold to 42:\n{js_known}"
    );
    let js_via_field = js_export(js_rel_app, "via_field");
    assert!(
        !js_via_field.contains("Lib.score") && js_via_field.contains(".score"),
        "projection summary must read field directly:\n{js_via_field}"
    );
    assert!(
        js_export(js_rel_app, "via_private").contains("Lib.shifted("),
        "private-dependency helper stays a call:\n{js_rel_app}"
    );
    assert!(
        js_export(js_rel_app, "partial_call").contains("Lib.add_by"),
        "partial application stays a call:\n{js_rel_app}"
    );
    let js_maybe_known = js_export(js_rel_app, "maybe_known");
    assert!(
        js_maybe_known.contains("Lib.map_maybe") && js_maybe_known.contains("Lib.with_default"),
        "unannotated user combinators stay calls on baseline:\n{js_maybe_known}"
    );
    let js_maybe_runtime = js_export(js_rel_app, "maybe_runtime");
    assert!(
        js_maybe_runtime.contains("Lib.map_maybe") && js_maybe_runtime.contains("Lib.with_default"),
        "unannotated runtime callback stays calls on baseline:\n{js_maybe_runtime}"
    );
}

fn assert_go_baseline(go_dbg_app: &str, go_rel_app: &str) {
    assert!(
        go_fn(go_dbg_app, "same").contains("F_Main__inc("),
        "{go_dbg_app}"
    );
    assert!(
        go_fn(go_dbg_app, "other").contains("F_Lib__inc("),
        "{go_dbg_app}"
    );
    assert!(
        go_fn(go_dbg_app, "via_field").contains("F_Lib__score("),
        "{go_dbg_app}"
    );

    let go_main = go_fn(go_rel_app, "main");
    assert!(
        !go_main.contains("F_Main__inc(") && go_main.contains("flickrt.AddInt(l_n, int32(1))"),
        "expected inlined local AddInt:\n{go_main}"
    );
    assert!(
        go_main.contains("F_Lib__inc(fb, l_n)"),
        "unannotated dynamic import must stay a call:\n{go_main}"
    );
    assert!(
        go_main.contains("\"42\"") && !go_main.contains("F_Lib__inc(fb, int32(41))"),
        "closed imported call must fold to 42:\n{go_main}"
    );
    assert!(
        !go_main.contains("F_Lib__score(") && go_main.contains("flickrt.ShowInt(l_n)"),
        "projection summary must consume `n` directly:\n{go_main}"
    );
    assert!(
        go_main.contains("F_Lib__shifted(fb, l_n)"),
        "private-dependency helper stays a call:\n{go_main}"
    );
    assert!(
        go_main.contains("F_Lib__add_by("),
        "partial application stays a call:\n{go_main}"
    );
    let go_maybe_known = go_fn(go_rel_app, "maybe_known");
    assert!(
        go_maybe_known.contains("F_Main__map_maybe_x24_s_")
            && go_maybe_known.contains("F_Main__with_default_x24_s_"),
        "unannotated user combinators stay calls on baseline:\n{go_maybe_known}"
    );
    let go_maybe_runtime = go_fn(go_rel_app, "maybe_runtime");
    assert!(
        go_maybe_runtime.contains("F_Main__map_maybe_x24_s_")
            && go_maybe_runtime.contains("F_Main__with_default_x24_s_"),
        "unannotated runtime callback stays calls on baseline:\n{go_maybe_runtime}"
    );
}

#[test]
fn unannotated_two_module_baseline_separates_inline_eval_and_retained_calls() {
    let files = [("src/Lib.fl", LIB_SRC), ("src/Main.fl", APP_SRC)];
    let (js_dbg, go_dbg) = build_project("Main", "src/Main.fl", &files, false);
    let (js_rel, go_rel) = build_project("Main", "src/Main.fl", &files, true);

    assert_eq!(run_emitted_go(&go_dbg, &[]), EXPECTED_ZERO_ARGS);
    assert_eq!(run_emitted_go(&go_rel, &[]), EXPECTED_ZERO_ARGS);
    assert_eq!(
        run_emitted_go(&go_dbg, &["a", "b", "c"]),
        EXPECTED_THREE_ARGS
    );
    assert_eq!(
        run_emitted_go(&go_rel, &["a", "b", "c"]),
        EXPECTED_THREE_ARGS
    );

    assert_js_baseline(
        find_artifact(&js_dbg, "Main.js"),
        find_artifact(&js_rel, "Main.js"),
    );
    assert_go_baseline(
        find_artifact(&go_dbg, "go/main/m_Main.go"),
        find_artifact(&go_rel, "go/main/m_Main.go"),
    );
}
