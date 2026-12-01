use super::super::tests::fixture_of;
use super::tests::{action, applied, main};
use crate::diagnostics::{Code, Diagnostic, Severity, codes};

fn assert_no_errors(f: &super::super::tests::Fixture) {
    assert_no_errors_but(f, &[]);
}

/// [`assert_no_errors`], allowing the errors coded `allowed`.
fn assert_no_errors_but(f: &super::super::tests::Fixture, allowed: &[Code]) {
    let errors: Vec<_> = f
        .ide()
        .analysis
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error && !allowed.contains(&d.code))
        .collect();
    assert!(errors.is_empty(), "{errors:#?}");
}

#[test]
fn inline_refuses_lexical_capture_across_binding_forms() {
    // 1. Exact #1214 reproducer: `x = 1`, `saved = x`, `let f x = saved + x`.
    let param_shadow = "\
module App.Main exposing (answer)

answer : Unit -> Int
let answer () =
  let x = 1
  let saved = x
  let f x = saved + x
  f 20
";
    let (f, _) = main(param_shadow);
    // the parameters that shadow `x` are the subject: T097 would drop them
    assert_no_errors_but(&f, &[codes::T097]);
    let at = f.at("App.Main", "saved =", 0);
    assert!(
        action(&f, at, at, "inline `saved`").is_none(),
        "must not inline outer `x` under parameter `x` of `let f x`"
    );

    // 2. Module-level binding shadowed by lambda, match arm, rest pattern, and nested let.
    let others = "\
module App.Main exposing (..)

x : Int
let x = 1

via_fun : Unit -> Int
let via_fun () =
  let saved = x
  (fun x -> saved + x) 20

via_match : Option Int -> Int
let via_match opt =
  let saved = x
  match opt with
  | Some x -> saved + x
  | None -> 0

via_rest : List Int -> List Int
let via_rest xs =
  let saved = xs
  match xs with
  | [_, ...xs] -> saved
  | _ -> []

via_do_group : Unit -> Option Int
let via_do_group () =
  let y = 1
  let saved = y
  do {
    a <- Some 10 and y <- Some 20
    Some (saved + a + y)
  }
";
    let (f, _) = main(others);
    assert_no_errors_but(&f, &[codes::T097]);
    for (idx, label) in [
        (0, "lambda parameter"),
        (1, "match arm pattern"),
        (2, "list rest pattern"),
        (3, "do BindGroup"),
    ] {
        let at = f.at("App.Main", "saved =", idx);
        assert!(
            action(&f, at, at, "inline `saved`").is_none(),
            "must not inline across {label} shadowing"
        );
    }

    // 3. Control-handler `resume` captures a free `resume` binding in handler body.
    let resume_src = "\
module App.Main exposing (run)

effect Ask =
  control ask : Unit ->{} Int

run : Unit ->{} Int
let run () =
  let resume = 1
  let saved = resume
  try Ask.ask () with
  | Ask.ask () -> saved
";
    let (f, _) = main(resume_src);
    assert_no_errors(&f);
    let at = f.at("App.Main", "saved =", 0);
    assert!(
        action(&f, at, at, "inline `saved`").is_none(),
        "must not inline free `resume` into control handler body"
    );
}

#[test]
fn inline_refuses_unpack_value_and_module_capture() {
    let contract = "\
module App.BoxContracts exposing (Box)

type module Box =
  type Key
  value : Key
";
    let payload = "\
module App.Payload exposing (Key, value)

type alias Key = Int

value : Key
let value = 1
";
    let packed = "\
module App.Packed exposing (boxed)

import App.BoxContracts exposing (Box)
import App.Payload as P

boxed : exists K : Box. K.Key
let boxed = unpack (pack P as Box) as K in K.value
";
    let user = "\
module App.Main exposing (value_capture, module_capture)

import App.Packed as P
import App.Payload as K

value_capture : Unit -> Int
let value_capture () =
  let x = 1
  let saved = x
  unpack P.boxed as M, x in saved

module_capture : Unit -> Int
let module_capture () =
  let saved = K.value
  unpack P.boxed as K, unused in saved
";
    let f = fixture_of(&[
        ("src/App/BoxContracts.fl", contract),
        ("src/App/Payload.fl", payload),
        ("src/App/Packed.fl", packed),
        ("src/App/Main.fl", user),
    ]);
    assert_no_errors(&f);
    let at_val = f.at("App.Main", "saved =", 0);
    assert!(
        action(&f, at_val, at_val, "inline `saved`").is_none(),
        "must not inline outer `x` under `unpack ... as M, x`"
    );
    let at_mod = f.at("App.Main", "saved =", 1);
    assert!(
        action(&f, at_mod, at_mod, "inline `saved`").is_none(),
        "must not inline `K.value` under `unpack ... as K`"
    );
}

#[test]
fn inline_positive_control_allows_unshadowed_use_in_inner_function() {
    let src = "\
module App.Main exposing (answer)

answer : Unit -> Int
let answer () =
  let x = 1
  let saved = x
  let f y = saved + y
  f 20
";
    let (f, text) = main(src);
    // the parameter `y` mirrors the shadowing `x` above: T097 would drop it
    assert_no_errors_but(&f, &[codes::T097]);
    let at = f.at("App.Main", "saved =", 0);
    let a = action(&f, at, at, "inline `saved`").expect("unshadowed inline allowed");
    let out = applied(&text, &a);
    assert!(out.contains("let f y = x + y"), "{out}");
    assert!(!out.contains("let saved"), "{out}");
    let checked = main(&out).0;
    assert_no_errors_but(&checked, &[codes::T097]);
}

#[test]
fn extract_avoids_module_level_imported_and_block_names() {
    // 1. Exact #1214 reproducer: module-level `value = 20`, extract `1 + 2` in `value + (1 + 2)`.
    let mod_val = "\
module App.Main exposing (answer)

value : Int
let value = 20

answer : Unit -> Int
let answer () =
  value + (1 + 2)
";
    let (f, text) = main(mod_val);
    assert_no_errors(&f);
    let start = f.at("App.Main", "1 + 2", 0);
    let a = action(&f, start, start + 5, "extract `").expect("extract action");
    assert_ne!(a.title, "extract `value`", "must not shadow module `value`");
    let out = applied(&text, &a);
    assert!(out.contains("let value2 = 1 + 2"), "{out}");
    assert!(out.contains("value + value2"), "{out}");
    let checked = main(&out).0;
    assert_no_errors(&checked);

    // 2. Imported `value` (explicit and wildcard `exposing (..)`).
    let helper = "\
module App.Helper exposing (value)

value : Int
let value = 20
";
    for import_line in [
        "import App.Helper exposing (value)",
        "import App.Helper exposing (..)",
    ] {
        let user = format!(
            "\
module App.Main exposing (answer)

{import_line}

answer : Unit -> Int
let answer () =
  value + (1 + 2)
"
        );
        let f = fixture_of(&[("src/App/Helper.fl", helper), ("src/App/Main.fl", &user)]);
        assert_no_errors(&f);
        let start = f.at("App.Main", "1 + 2", 0);
        let a = action(&f, start, start + 5, "extract `").expect("extract with import");
        assert_ne!(a.title, "extract `value`", "{import_line}");
        let out = applied(&user, &a);
        assert!(out.contains("value + value2"), "{import_line}: {out}");
        let checked = fixture_of(&[("src/App/Helper.fl", helper), ("src/App/Main.fl", &out)]);
        assert_no_errors(&checked);
    }

    // 3. Name referenced in a subsequent statement of the same block.
    let later_stmt = "\
module App.Main exposing (answer)

value : Int
let value = 20

answer : Unit -> Int
let answer () =
  ignore (1 + 2)
  value
";
    let (f, text) = main(later_stmt);
    assert_no_errors(&f);
    let start = f.at("App.Main", "1 + 2", 0);
    let a = action(&f, start, start + 5, "extract `").expect("extract");
    let out = applied(&text, &a);
    assert!(out.contains("let value2 = 1 + 2"), "{out}");
    assert!(out.contains("ignore value2\n  value"), "{out}");
    let checked = main(&out).0;
    assert_no_errors(&checked);

    // 4. Positive control: when `value` is not in scope, extract still uses `value`.
    let clean = "\
module App.Main exposing (answer)

answer : Unit -> Int
let answer () =
  20 + (1 + 2)
";
    let (f, text) = main(clean);
    assert_no_errors(&f);
    let start = f.at("App.Main", "1 + 2", 0);
    let a = action(&f, start, start + 5, "extract `value`").expect("fresh `value`");
    let out = applied(&text, &a);
    assert!(out.contains("let value = 1 + 2"), "{out}");
    assert!(out.contains("20 + value"), "{out}");
    let checked = main(&out).0;
    assert_no_errors(&checked);
}

#[test]
fn extract_refuses_hoisting_expression_over_its_own_binder() {
    let src = "\
module App.Main exposing (answer)

answer : List Int -> List Int
let answer xs =
  [for x <- xs yield (x + 1) * 2]
";
    let (f, _) = main(src);
    assert_no_errors(&f);
    let start = f.at("App.Main", "x + 1", 0);
    assert!(
        action(&f, start, start + 5, "extract `").is_none(),
        "must not hoist `x + 1` above `for x <- xs`"
    );
}

#[test]
fn drop_qualifier_refuses_shadowing_by_locals_imports_and_prelude() {
    let helper = "\
module Helper exposing (number, id)

number : Int
let number = 40

id : Int -> Int
let id n = n + 1
";
    // 1. Exact #1214 reproducer: local `number = 1`, `number + Helper.number`.
    let local_shadow = "\
module App.Main exposing (answer)

import Helper

answer : Unit -> Int
let answer () =
  let number = 1
  number + Helper.number
";
    let f = fixture_of(&[("src/Helper.fl", helper), ("src/App/Main.fl", local_shadow)]);
    assert_no_errors(&f);
    let at = f.at("App.Main", "Helper.number", 0) + 7;
    assert!(
        action(&f, at, at, "import `number`").is_none()
            && action(&f, at, at, "drop the `Helper.`").is_none(),
        "must not drop `Helper.` when local `number` shadows it"
    );

    // 2. Parameter and match pattern binder shadowing.
    let param_and_pat = "\
module App.Main exposing (by_param, by_pat)

import Helper

by_param : Int -> Int
let by_param number = number + Helper.number

by_pat : Option Int -> Int
let by_pat opt =
  match opt with
  | Some number -> number + Helper.number
  | None -> 0
";
    let f = fixture_of(&[
        ("src/Helper.fl", helper),
        ("src/App/Main.fl", param_and_pat),
    ]);
    assert_no_errors(&f);
    for idx in [0, 1] {
        let at = f.at("App.Main", "Helper.number", idx) + 7;
        assert!(
            action(&f, at, at, "import `number`").is_none()
                && action(&f, at, at, "drop the `Helper.`").is_none(),
            "must not drop `Helper.` at shadowed use #{idx}"
        );
    }
}

#[test]
fn drop_qualifier_refuses_import_and_prelude_conflicts_and_handles_open_imports() {
    let helper = "\
module Helper exposing (number)

number : Int
let number = 40
";
    let other = "\
module Other exposing (number)

number : Int
let number = 99
";
    // 1. Another wildcard import `Other exposing (..)` exposes a different `number`.
    let wildcard_conflict = "\
module App.Main exposing (answer)

import Helper
import Other exposing (..)

answer : Unit -> Int
let answer () = number + Helper.number
";
    let f = fixture_of(&[
        ("src/Helper.fl", helper),
        ("src/Other.fl", other),
        ("src/App/Main.fl", wildcard_conflict),
    ]);
    assert_no_errors(&f);
    let at = f.at("App.Main", "Helper.number", 0) + 7;
    assert!(
        action(&f, at, at, "import `number`").is_none()
            && action(&f, at, at, "drop the `Helper.`").is_none(),
        "must not drop `Helper.` when `Other exposing (..)` exposes `number`"
    );

    // 2. Prelude conflict: `List.map` would hijack an existing unqualified Prelude `map`.
    let prelude_conflict = "\
module App.Main exposing (answer)

import List

answer : Unit -> (Option Int, List Int)
let answer () = (map (+ 1) (Some 1), List.map (+ 1) [1])
";
    let (f, _) = main(prelude_conflict);
    assert_no_errors(&f);
    let at = f.at("App.Main", "List.map", 0) + 5;
    assert!(
        action(&f, at, at, "import `map`").is_none()
            && action(&f, at, at, "drop the `List.`").is_none(),
        "must not drop `List.` when unqualified Prelude `map` is used in the module"
    );

    // 3. Already exposed via `exposing (..)`: drops qualifier without corrupting `exposing (..)`,
    //    but refuses when another `exposing (..)` import also exports `number`.
    let already_open = "\
module App.Main exposing (answer)

import Helper exposing (..)

answer : Unit -> Int
let answer () =
  let base = 1
  base + Helper.number
";
    let f = fixture_of(&[("src/Helper.fl", helper), ("src/App/Main.fl", already_open)]);
    assert_no_errors(&f);
    let at = f.at("App.Main", "Helper.number", 0) + 7;
    let a = action(&f, at, at, "drop the `Helper.`").expect("drop qualifier with exposing (..)");
    let out = applied(already_open, &a);
    assert!(out.contains("import Helper exposing (..)"), "{out}");
    assert!(!out.contains(".., number"), "{out}");
    assert!(out.contains("base + number"), "{out}");
    let checked = fixture_of(&[("src/Helper.fl", helper), ("src/App/Main.fl", &out)]);
    assert_no_errors(&checked);

    let both_open = "\
module App.Main exposing (answer)

import Helper exposing (..)
import Other exposing (..)

answer : Unit -> Int
let answer () = Helper.number
";
    let f = fixture_of(&[
        ("src/Helper.fl", helper),
        ("src/Other.fl", other),
        ("src/App/Main.fl", both_open),
    ]);
    assert_no_errors(&f);
    let at = f.at("App.Main", "Helper.number", 0) + 7;
    assert!(
        action(&f, at, at, "import `number`").is_none()
            && action(&f, at, at, "drop the `Helper.`").is_none(),
        "must not drop `Helper.` when two `exposing (..)` imports would make `number` ambiguous"
    );
}

#[test]
fn drop_qualifier_allows_unambiguous_import() {
    let helper = "\
module Helper exposing (number)

number : Int
let number = 40
";
    let clean = "\
module App.Main exposing (answer)

import Helper

answer : Unit -> Int
let answer () =
  let base = 1
  base + Helper.number
";
    let f = fixture_of(&[("src/Helper.fl", helper), ("src/App/Main.fl", clean)]);
    assert_no_errors(&f);
    let at = f.at("App.Main", "Helper.number", 0) + 7;
    let a = action(&f, at, at, "import `number`").expect("unambiguous drop qualifier");
    let out = applied(clean, &a);
    assert!(out.contains("import Helper exposing (number)"), "{out}");
    assert!(out.contains("base + number"), "{out}");
    let checked = fixture_of(&[("src/Helper.fl", helper), ("src/App/Main.fl", &out)]);
    assert!(
        checked
            .ide()
            .analysis
            .diagnostics
            .iter()
            .all(Diagnostic::unnecessary),
        "{:?}",
        checked.ide().analysis.diagnostics
    );
}
