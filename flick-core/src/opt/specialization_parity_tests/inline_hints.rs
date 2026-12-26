//! End-to-end JS and Go release/debug tests for `@inline`, `@inline always`,
//! and `@inline never` across local and imported calls (#2092).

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
    let marker = format!("func F_App__{name}(");
    let start = src
        .find(&marker)
        .unwrap_or_else(|| panic!("missing `{marker}` in:\n{src}"));
    let rest = &src[start..];
    let end = rest
        .find("\n}\n")
        .map_or(rest.len(), |idx| idx + "\n}\n".len());
    &rest[..end]
}

const LIB_HINTED: &str = "\
module Lib exposing (Maybe(..), inc_prefer, inc_always, inc_never, score_never, mid_prefer, mid_always, shifted_inline, map_maybe, with_default, pair_order, staged_div)

delta : Int
let delta = 10

@inline
inc_prefer : Int -> Int
let inc_prefer x = x + 1

@inline always
inc_always : Int -> Int
let inc_always x = x + 1

@inline never
inc_never : Int -> Int
let inc_never x = x + 1

@inline never
score_never : { score : Int } -> Int
let score_never r = r.score

@inline
mid_prefer : Int -> Int
let mid_prefer x =
  let a = x * 3 + 1
  let b = a * 2 - 5
  a + b + x

@inline always
mid_always : Int -> Int
let mid_always x =
  let a = x * 3 + 1
  let b = a * 2 - 5
  a + b + x

@inline
shifted_inline : Int -> Int
let shifted_inline x = x + delta

type Maybe a = Nothing | Just a

@inline
map_maybe : (a -> b) -> Maybe a -> Maybe b
let map_maybe f m =
  match m with
  | Nothing -> Nothing
  | Just x -> Just (f x)

@inline
with_default : a -> Maybe a -> a
let with_default fallback m =
  match m with
  | Nothing -> fallback
  | Just x -> x

@inline
pair_order : Int -> Int -> Int
let pair_order a b = a * 10 + b

@inline
staged_div : BigInt -> BigInt -> BigInt
let staged_div x =
  let checked = 2n ** x
  fun y -> checked + y
";

const APP_HINTED: &str = "\
module App exposing (use_prefer, use_always, use_never, use_local_never, use_score_never, use_scores_never, use_mid_prefer, use_mid_always, use_private, maybe_known, maybe_runtime, shadowed, pipe_and_mut, main)

import Host
import Lib exposing (Maybe(..))
import List
import Platform
import Ref

@inline never
local_never : Int -> Int
let local_never x = x + 1

use_prefer : Int -> Int
let use_prefer x = Lib.inc_prefer x

use_always : Int -> Int
let use_always x = Lib.inc_always x

use_never : Int -> Int
let use_never x = Lib.inc_never x

use_local_never : Int -> Int
let use_local_never x = local_never x

use_score_never : { score : Int } -> Int
let use_score_never r = Lib.score_never r

use_scores_never : List { score : Int } -> List Int
let use_scores_never rs = List.map Lib.score_never rs

use_mid_prefer : Int -> Int
let use_mid_prefer x = Lib.mid_prefer x

use_mid_always : Int -> Int
let use_mid_always x = Lib.mid_always x

use_private : Int -> Int
let use_private x = Lib.shifted_inline x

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

shadowed : Int -> Int
let shadowed a =
  let x = a + 100
  x + Lib.inc_prefer a

pipe_and_mut : Int ->{State} Int
let pipe_and_mut seed =
  let r = Ref.make seed
  let step_add () =
    Ref.set r (Ref.get r + 1)
    Ref.get r
  let step_mul () =
    Ref.set r (Ref.get r * 3)
    Ref.get r
  let piped = step_add () |> Lib.pair_order (step_mul ())
  let c = Ref.make seed
  let read_c () = Ref.get c
  let write_c v =
    Ref.set c v
    Ref.get c
  // Read `c` in first argument BEFORE second argument writes 99.
  let order_rw = Lib.pair_order (read_c ()) (write_c 99)
  let snap_before = seed
  let snap = fun y -> y + snap_before
  let via_cb = Lib.with_default 0 (Lib.map_maybe snap (Just 10))
  piped + order_rw + via_cb

main : Unit ->{State, Host.Arguments, Host.Console} Unit
let main () =
  let n = List.length (Platform.args ())
  let dyn_maybe = if n == 0 then Nothing else Just (n * 7)
  let cb = if n % 2 == 0 then (fun x -> x * 3) else (fun x -> x + 7)
  Platform.stdout_line (show (use_prefer n))
  Platform.stdout_line (show (use_always n))
  Platform.stdout_line (show (use_never n))
  Platform.stdout_line (show (use_local_never n))
  Platform.stdout_line (show (use_score_never { score = n }))
  Platform.stdout_line (show (use_scores_never [{ score = n }, { score = n + 1 }]))
  Platform.stdout_line (show (use_mid_prefer n))
  Platform.stdout_line (show (use_mid_always n))
  Platform.stdout_line (show (use_private n))
  Platform.stdout_line (show (maybe_known Nothing))
  Platform.stdout_line (show (maybe_known (Just 21)))
  Platform.stdout_line (show (maybe_known dyn_maybe))
  Platform.stdout_line (show (maybe_runtime cb Nothing))
  Platform.stdout_line (show (maybe_runtime cb (Just 21)))
  Platform.stdout_line (show (maybe_runtime cb dyn_maybe))
  Platform.stdout_line (show (shadowed n))
  Platform.stdout_line (show (pipe_and_mut n))
  Platform.stdout_line (show (5n |> Lib.staged_div 3n))
";

fn assert_js_hinted(js_app: &str) {
    assert!(
        !js_export(js_app, "use_prefer").contains("Lib.inc_prefer"),
        "expected `@inline` cross-module small body inlined:\n{js_app}"
    );
    assert!(
        !js_export(js_app, "use_always").contains("Lib.inc_always"),
        "expected `@inline always` small body inlined:\n{js_app}"
    );
    assert!(
        js_export(js_app, "use_never").contains("Lib.inc_never("),
        "`@inline never` imported call must stay a call:\n{js_app}"
    );
    assert!(
        js_export(js_app, "use_local_never").contains("local_never("),
        "`@inline never` local call must stay a call:\n{js_app}"
    );
    assert!(
        js_export(js_app, "use_score_never").contains("Lib.score_never("),
        "`@inline never` must suppress projection summary:\n{js_app}"
    );
    assert!(
        js_export(js_app, "use_scores_never").contains("Lib.score_never"),
        "`@inline never` must suppress List.map projection fusion:\n{js_app}"
    );
    assert!(
        js_export(js_app, "use_mid_prefer").contains("Lib.mid_prefer("),
        "`@inline` above SMALL with no shape benefit stays a call on JS:\n{js_app}"
    );
    assert!(
        !js_export(js_app, "use_mid_always").contains("Lib.mid_always"),
        "`@inline always` above SMALL must expand:\n{js_app}"
    );
    assert!(
        js_export(js_app, "use_private").contains("Lib.shifted_inline("),
        "`@inline` with private dependency must stay a call:\n{js_app}"
    );
    assert!(
        !js_app.contains("delta"),
        "private symbol `delta` must never leak into caller:\n{js_app}"
    );
    let js_maybe_known = js_export(js_app, "maybe_known");
    assert!(
        !js_maybe_known.contains("Lib.map_maybe")
            && !js_maybe_known.contains("Lib.with_default")
            && !js_maybe_known.contains("Lib.Just"),
        "user `@inline` Maybe combinators with known callback must fuse to one branch:\n{js_maybe_known}"
    );
}

fn assert_go_hinted(go_app: &str) {
    let go_main = go_fn(go_app, "main");
    assert!(
        !go_main.contains("F_Lib__inc_prefer(") && !go_main.contains("F_Lib__inc_always("),
        "expected `@inline` / `@inline always` imported small calls inlined in Go:\n{go_main}"
    );
    assert!(
        go_main.contains("F_Lib__inc_never("),
        "`@inline never` imported call must remain in Go:\n{go_main}"
    );
    assert!(
        go_main.contains("F_App__local_never("),
        "`@inline never` local call must remain in Go:\n{go_main}"
    );
    assert!(
        go_main.contains("F_Lib__score_never("),
        "`@inline never` projection must remain a call in Go:\n{go_main}"
    );
    assert!(
        !go_main.contains("F_Lib__mid_always("),
        "`@inline always` above SMALL must expand in Go:\n{go_main}"
    );
    assert!(
        go_main.contains("F_Lib__shifted_inline("),
        "`@inline` with private dependency must stay a call in Go:\n{go_main}"
    );
    let go_maybe_known = go_fn(go_app, "maybe_known");
    assert!(
        !go_maybe_known.contains("F_Lib__map_maybe")
            && !go_maybe_known.contains("F_Lib__with_default"),
        "user `@inline` Maybe combinators must fuse in Go:\n{go_maybe_known}"
    );
}

#[test]
fn inline_hints_drive_cross_module_js_and_go_release_decisions_and_preserve_semantics() {
    let files = [("src/Lib.fl", LIB_HINTED), ("src/App.fl", APP_HINTED)];
    let (_, go_dbg) = build_project("App", "src/App.fl", &files, false);
    let (js_rel, go_rel) = build_project("App", "src/App.fl", &files, true);

    let zero_expected = "\
1
1
1
1
0
[0, 1]
-2
-2
10
0
42
0
0
63
0
101
140
13n
";
    let three_expected = "\
4
4
4
4
3
[3, 4]
28
28
13
0
42
42
0
28
28
107
266
13n
";
    assert_eq!(run_emitted_go(&go_dbg, &[]), zero_expected);
    assert_eq!(run_emitted_go(&go_rel, &[]), zero_expected);
    assert_eq!(run_emitted_go(&go_dbg, &["a", "b", "c"]), three_expected);
    assert_eq!(run_emitted_go(&go_rel, &["a", "b", "c"]), three_expected);

    assert_js_hinted(find_artifact(&js_rel, "_flick/App.js"));
    assert_go_hinted(find_artifact(&go_rel, "go/main/m_App.go"));
}

#[test]
fn inline_never_persists_through_numeric_specialization_and_never_inlines_copy() {
    let lib = "\
module Lib exposing (twice_never, twice_inline)

import Numeric exposing (Numeric)

@inline never
twice_never : Numeric a => a -> a
let twice_never x = x + x

@inline
twice_inline : Numeric a => a -> a
let twice_inline x = x + x
";
    let app = "\
module App exposing (keep_call, expand_call, main)

import Host
import Lib
import List
import Platform

keep_call : Int -> Int
let keep_call x = Lib.twice_never x

expand_call : Int -> Int
let expand_call x = Lib.twice_inline x

main : Unit ->{Host.Arguments, Host.Console} Unit
let main () =
  let n = List.length (Platform.args ())
  Platform.stdout_line (show (keep_call n))
  Platform.stdout_line (show (expand_call n))
";
    let files = [("src/Lib.fl", lib), ("src/App.fl", app)];
    let (js_rel, go_rel) = build_project("App", "src/App.fl", &files, true);

    assert_eq!(run_emitted_go(&go_rel, &["a", "b"]), "4\n4\n");

    let js_app = find_artifact(&js_rel, "_flick/App.js");
    assert!(
        js_export(js_app, "keep_call").contains("twice_never"),
        "specialized `@inline never` copy must stay a call:\n{js_app}"
    );
    assert!(
        !js_export(js_app, "expand_call").contains("twice_inline"),
        "specialized `@inline` copy must inline:\n{js_app}"
    );
}

#[test]
fn optimize_modes_control_imported_calls_in_release_only() {
    let lib = "\
module Lib exposing (mix)

@inline
mix : Int -> Int
let mix x = x * 3 + x * 5 + x * 7
";
    let app = "\
module App exposing (fast, compact, trace, main)

import Host
import Lib
import List
import Platform

@optimize(speed)
@inline never
fast : Int -> Int
let fast x = Lib.mix x + 1

@optimize(size)
@inline never
compact : Int -> Int
let compact x = Lib.mix x + 1

@optimize(none)
trace : Int -> Int
let trace x = Lib.mix x + 1

main : Unit ->{Host.Arguments, Host.Console} Unit
let main () =
  let n = List.length (Platform.args ())
  Platform.stdout_line (show (fast n + compact n + trace n))
";
    let files = [("src/Lib.fl", lib), ("src/App.fl", app)];
    for release in [false, true] {
        let (js, go) = build_project("App", "src/App.fl", &files, release);
        let js_app = find_artifact(&js, "_flick/App.js");
        let go_app = find_artifact(&go, "go/main/m_App.go");
        for name in ["fast", "compact", "trace"] {
            let keeps_call = !release || name != "fast";
            assert_eq!(
                js_export(js_app, name).contains("Lib.mix"),
                keeps_call,
                "{name} in JS:\n{js_app}"
            );
            assert_eq!(
                go_fn(go_app, name).contains("F_Lib__mix"),
                keeps_call,
                "{name} in Go:\n{go_app}"
            );
        }
        assert_eq!(
            go_app.contains("//go:noinline\nfunc F_App__trace("),
            release,
            "{go_app}"
        );
        assert_eq!(run_emitted_go(&go, &["x"]), "48\n");
    }
}

/// A callback keeps its defining function's policy even when a function
/// with a different policy executes it. Test both a captured closure that
/// escapes in a record and a callback passed directly across the module boundary.
#[test]
fn optimize_reaches_returned_and_directly_passed_closures() {
    let lib = "module Lib exposing (mix, apply)

@inline
mix : Int -> Int
let mix x = x * 3 + x * 5 + x * 7

@optimize(none)
apply : (Int -> Int) -> Int -> Int
let apply f n = f n
";
    let app = "module App exposing (fast, compact, trace, direct, main)

import Host
import Lib
import List
import Platform

@optimize(speed)
fast : Int -> { run : Int -> Int }
let fast k = { run = fun x -> Lib.mix x + (2 * 3) + k }

@optimize(size)
compact : Int -> { run : Int -> Int }
let compact k = { run = fun x -> Lib.mix x + (2 * 3) + k }

@optimize(none)
trace : Int -> { run : Int -> Int }
let trace k = { run = fun x -> Lib.mix x + (2 * 3) + k }

@optimize(speed)
direct : Int -> Int
let direct n = Lib.apply (fun x -> Lib.mix x + (2 * 3)) n

main : Unit ->{Host.Arguments, Host.Console} Unit
let main () =
  let n = List.length (Platform.args ())
  Platform.stdout_line (show ((fast n).run n, (compact n).run n, (trace n).run n, direct n))
";
    let files = [("src/Lib.fl", lib), ("src/App.fl", app)];
    for release in [false, true] {
        let (js, go) = build_project("App", "src/App.fl", &files, release);
        let js_app = find_artifact(&js, "_flick/App.js");
        let go_app = find_artifact(&go, "go/main/m_App.go");
        for name in ["fast", "compact", "trace", "direct"] {
            let js_body = js_export(js_app, name);
            let go_body = go_fn(go_app, name);
            let keeps_call = !release || matches!(name, "compact" | "trace");
            let folds = release && name != "trace";
            assert_eq!(js_body.contains("Lib.mix("), keeps_call, "{js_body}");
            assert_eq!(go_body.contains("F_Lib__mix("), keeps_call, "{go_body}");
            assert_eq!(js_body.contains("Math.imul(2, 3)"), !folds, "{js_body}");
            assert_eq!(go_body.contains("int32(6)"), folds, "{go_body}");
        }
        assert!(
            js_export(js_app, "direct").contains("Lib.apply("),
            "{js_app}"
        );
        assert!(
            go_fn(go_app, "direct").contains("F_Lib__apply("),
            "{go_app}"
        );
        assert_eq!(run_emitted_go(&go, &["x", "y"]), "(38, 38, 38, 36)\n");
    }
}

/// A full call can bypass the curried wrapper in release. The importing
/// module must agree with the exporting module about which workers exist.
#[test]
fn optimize_callee_controls_the_worker_and_its_imported_call() {
    let lib = "module Lib exposing (fast, compact, trace)

@optimize(speed)
@inline never
fast : Int -> Int -> Int
let fast x y = x * 10 + y

@optimize(size)
@inline never
compact : Int -> Int -> Int
let compact x y = x * 10 + y

@optimize(none)
trace : Int -> Int -> Int
let trace x y = x * 10 + y
";
    let app = "module App exposing (total, main)

import Host
import Lib
import List
import Platform

@optimize(speed)
total : Int -> Int
let total n = Lib.fast n 4 + Lib.compact n 4 + Lib.trace n 4

main : Unit ->{Host.Arguments, Host.Console} Unit
let main () =
  let n = List.length (Platform.args ())
  Platform.stdout_line (show (total n))
";
    let files = [("src/Lib.fl", lib), ("src/App.fl", app)];
    for release in [false, true] {
        let (js, go) = build_project("App", "src/App.fl", &files, release);
        let exports = find_artifact(&js, "Lib.js");
        let body = js_export(find_artifact(&js, "_flick/App.js"), "total");
        for name in ["fast", "compact", "trace"] {
            let worker = release && name == "fast";
            assert_eq!(
                exports.contains(&format!("export const {name}$2 ")),
                worker,
                "{exports}"
            );
            assert_eq!(body.contains(&format!("Lib.{name}$2(")), worker, "{body}");
            assert_eq!(body.contains(&format!("Lib.{name}(")), !worker, "{body}");
        }
        let total = go_fn(find_artifact(&go, "go/main/m_App.go"), "total");
        assert!(total.contains("F_Lib__trace("), "{total}");
        assert_eq!(run_emitted_go(&go, &["x", "y"]), "72\n");
    }
}
