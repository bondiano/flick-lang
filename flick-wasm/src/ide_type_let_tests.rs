use std::fs::read_to_string;
use std::path::Path;

use serde_json::Value;

use crate::Session;

use super::json;

#[test]
#[allow(clippy::too_many_lines)]
fn type_let_hover_budget_helper_edit_and_utf16_definition_in_wasm_session() {
    let fixture_path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/check/pass/types/ide_type_queries.fl");
    let source = read_to_string(fixture_path).expect("checked-in IDE fixture");
    let mut session = Session::new();
    assert_eq!(json(&session.update(&source)), Value::Array(Vec::new()));

    let utf16_at = |text: &str, needle: &str, within: &str| -> u32 {
        let byte = text.find(needle).expect(needle) + needle.find(within).expect(within);
        crate::utf16_offset(text, u32::try_from(byte).expect("u32"))
    };

    // 1. `WithoutMissing {; Missing, Timeout}` -> signature + `{; Timeout}`, and local `definition`.
    let wm_at = utf16_at(
        &source,
        "WithoutMissing {; Missing, Timeout}",
        "WithoutMissing",
    );
    let wm_hover = json(&session.hover(wm_at + 2));
    assert_eq!(wm_hover["from"], wm_at);
    assert_eq!(
        wm_hover["to"],
        wm_at + u32::try_from("WithoutMissing".len()).expect("u32")
    );
    let wm_text = wm_hover["text"].as_str().expect("hover text");
    assert!(
        wm_text.contains("type let WithoutMissing e = {; -Missing | e}")
            && wm_text.contains("WithoutMissing {; Missing, Timeout} = {; Timeout}"),
        "{wm_text}"
    );

    let wm_def = json(&session.definition(wm_at + 2));
    let wm_decl_at = utf16_at(&source, "type let WithoutMissing", "WithoutMissing");
    assert_eq!(wm_def["kind"], "local");
    assert_eq!(wm_def["from"], wm_decl_at);
    assert_eq!(
        wm_def["to"],
        wm_decl_at + u32::try_from("WithoutMissing".len()).expect("u32")
    );

    // 2. `ElemOrSelf t` reports blocked scrutinee `t`.
    let blocked_at = utf16_at(&source, "generic : ElemOrSelf t", "ElemOrSelf");
    let blocked_hover = json(&session.hover(blocked_at + 2));
    assert!(
        blocked_hover["text"]
            .as_str()
            .is_some_and(|t| t.contains("ElemOrSelf t  -- blocked on `t`")),
        "{blocked_hover}"
    );

    // 3. `Spin 20000` exhausts default interactive budget, and computes `0` with `hover_with_budget`.
    let spin_at = utf16_at(&source, "Spin 20000", "Spin");
    let spin_default = json(&session.hover(spin_at + 1));
    assert!(
        spin_default["text"]
            .as_str()
            .is_some_and(|t| t.contains("exceeded interactive budget")),
        "{spin_default}"
    );
    let spin_large = json(&session.hover_with_budget(spin_at + 1, 50_000));
    assert!(
        spin_large["text"]
            .as_str()
            .is_some_and(|t| t.contains("Spin 20000 = 0")),
        "{spin_large}"
    );

    // 4. Builtin stdlib `definition` preview (`Platform.stdout_line`) and UTF-16 range after `🚀`.
    let stdout_at = utf16_at(&source, "Platform.stdout_line", "stdout_line");
    let stdout_def = json(&session.definition(stdout_at + 2));
    assert_eq!(stdout_def["kind"], "builtin");
    assert_eq!(stdout_def["module"], "Platform");
    assert!(
        stdout_def["preview"]
            .as_str()
            .is_some_and(|p| p.contains("stdout_line")),
        "{stdout_def}"
    );

    let show_at = utf16_at(&source, "Platform.stdout_line (\"🚀 \" ++ show b)", "show");
    let show_hover = json(&session.hover(show_at + 1));
    assert_eq!(show_hover["from"], show_at);
    assert_eq!(show_hover["to"], show_at + 4);

    // 5. Private helper body edit with unchanged public kind updates subsequent hover on `Public 5`.
    let pub_at = utf16_at(&source, "Public 5", "Public");
    assert!(
        json(&session.hover(pub_at + 1))["text"]
            .as_str()
            .is_some_and(|t| t.contains("Public 5 = 6"))
    );
    let edited = source.replace("type let Helper n = n + 1", "type let Helper n = n + 20");
    assert_eq!(json(&session.update(&edited)), Value::Array(Vec::new()));
    let pub_after = json(&session.hover(pub_at + 1));
    assert!(
        pub_after["text"]
            .as_str()
            .is_some_and(|t| t.contains("Public 5 = 25")),
        "{pub_after}"
    );
}

#[test]
fn eval_type_query_exposes_exact_counters_and_budget_boundaries_in_wasm_session() {
    let source = r#"module Main exposing (..)

type RepeatSym : Nat -> Symbol -> List Symbol
type let rec RepeatSym n s =
  match n with
  | 0 -> []
  | Succ m -> Cons s (RepeatSym m s)

type JoinMany : Nat -> Symbol -> Symbol
type let rec JoinMany n s =
  match n with
  | 0 -> ""
  | Succ m -> Symbol.Append s (JoinMany m s)

type SubNat : Nat -> Nat -> Nat
type let SubNat a b = a - b
"#;
    let mut session = Session::new();
    assert_eq!(json(&session.update(source)), Value::Array(Vec::new()));

    let full = json(&session.eval_type_query(
        r#"RepeatSym 4 "x""#,
        100_000,
        500,
        250_000,
        1_048_576,
        128,
        0,
    ));
    assert_eq!(full["status"], "computed", "{full}");
    assert_eq!(full["value"], r#"["x", "x", "x", "x"]"#);
    let steps = u32::try_from(full["stats"]["steps"].as_u64().expect("steps")).expect("u32");
    assert!(steps > 0);

    let under = json(&session.eval_type_query(
        r#"RepeatSym 4 "x""#,
        steps - 1,
        500,
        250_000,
        1_048_576,
        128,
        0,
    ));
    assert_eq!(under["status"], "exhausted", "{under}");
    assert_eq!(under["budget_kind"], "steps", "{under}");

    let at_boundary = json(&session.eval_type_query(
        r#"RepeatSym 4 "x""#,
        steps,
        500,
        250_000,
        1_048_576,
        128,
        0,
    ));
    assert_eq!(at_boundary["status"], "computed", "{at_boundary}");
    assert_eq!(at_boundary["stats"], full["stats"]);

    let sym_under =
        json(&session.eval_type_query(r#"JoinMany 4 "abcd""#, 100_000, 500, 250_000, 39, 128, 0));
    assert_eq!(sym_under["status"], "exhausted", "{sym_under}");
    assert_eq!(sym_under["budget_kind"], "symbol_bytes", "{sym_under}");
    assert_eq!(sym_under["stats"]["symbol_bytes_allocated"], 24);

    let sym_at =
        json(&session.eval_type_query(r#"JoinMany 4 "abcd""#, 100_000, 500, 250_000, 40, 128, 0));
    assert_eq!(sym_at["status"], "computed", "{sym_at}");
    assert_eq!(sym_at["stats"]["symbol_bytes_allocated"], 40);

    let domain =
        json(&session.eval_type_query("SubNat 0 1", 100_000, 500, 250_000, 1_048_576, 128, 0));
    assert_eq!(domain["status"], "domain", "{domain}");
}

/// Whether a reduction fits its budget depends on that reduction alone: not
/// on the declarations before it, nor on what the session checked earlier.
#[test]
fn budget_verdicts_do_not_depend_on_declaration_order_or_earlier_edits() {
    let checked_in = |path: &str| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../tests/check")
            .join(path);
        read_to_string(path).expect("checked-in budget fixture")
    };
    let over = "Pick No 0 (Down 99998)";
    let fixtures = [
        (checked_in("fail/types/type_budget_after.fl"), true),
        (checked_in("fail/types/type_budget_before.fl"), true),
        (checked_in("pass/types/type_budget_fit.fl"), false),
        (checked_in("fail/types/type_budget_alone.fl"), true),
    ];
    let mut session = Session::new();
    for (source, exceeds) in fixtures.iter().chain(fixtures.iter().rev()) {
        let diagnostics = json(&session.update(source));
        let found: Vec<_> = diagnostics
            .as_array()
            .expect("diagnostics")
            .iter()
            .map(|d| (d["code"].as_str(), d["from"].as_u64(), d["to"].as_u64()))
            .collect();
        let expected = exceeds.then(|| {
            let from = source.find(over).expect(over);
            (
                Some("FLICK-T100"),
                u64::try_from(from).ok(),
                u64::try_from(from + over.len()).ok(),
            )
        });
        assert_eq!(found, Vec::from_iter(expected), "{source}\n{diagnostics}");
    }

    let query =
        |expr: &str| json(&session.eval_type_query(expr, 100_000, 500, 250_000, 1_048_576, 128, 0));
    assert_eq!(query(over)["budget_kind"], "steps");
    for fits in ["Down 99998", "Pick No 0 (Down 99997)"] {
        let report = query(fits);
        assert_eq!(report["status"], "computed", "{report}");
        assert_eq!(report["stats"]["steps"], 100_000, "{report}");
    }
}

/// What an arm learns of an index holds in that arm alone, whatever the
/// session checked before.
#[test]
fn branch_equalities_of_indices_stay_local_between_edits() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/check/pass/types/index_givens.fl");
    let source = read_to_string(path).expect("checked-in fixture");
    let mut session = Session::new();
    assert_eq!(json(&session.update(&source)), Value::Array(Vec::new()));
    for (right, wrong) in [
        (
            "nil : Vec m a -> Vec (Add 0 m) a",
            "nil : Vec m a -> Vec (Add 1 m) a",
        ),
        // the answer of the other arm
        (
            "VCons x rest -> VCons x (append rest ys)",
            "VCons _ _ -> ys",
        ),
    ] {
        assert!(source.contains(right), "{right}");
        let diagnostics = json(&session.update(&source.replacen(right, wrong, 1)));
        let codes: Vec<_> = (diagnostics.as_array().expect("diagnostics").iter())
            .map(|d| d["code"].as_str())
            .collect();
        assert_eq!(codes, [Some("FLICK-T008")], "{wrong}\n{diagnostics}");
        assert_eq!(json(&session.update(&source)), Value::Array(Vec::new()));
    }
}

#[test]
fn eval_type_query_says_which_limit_stopped_it_and_which_call_spent_it() {
    // The first line holds characters of two UTF-16 units and of four bytes.
    let source = r"module Main exposing (..) // 🦀🦀

kind Truth = Yes | No

type Pick : Truth -> Nat -> Nat -> Nat
type let Pick b x y = if b then x else y

type Down : Nat -> Nat
type let rec Down n =
  match n with
  | 0 -> 0
  | Succ m -> Down m
";
    let mut session = Session::new();
    assert_eq!(json(&session.update(source)), Value::Array(Vec::new()));
    let query = |expr: &str, steps: u32, nodes: u32, calls: u32| {
        json(&session.eval_type_query(expr, steps, 500, nodes, 1_048_576, 128, calls))
    };
    let byte = source.find("Down m").expect("the recursive call");
    let recursive = crate::utf16_offset(source, u32::try_from(byte).expect("u32"));
    let assert_blames_recursion = |report: &Value| {
        let most = &report["costs"]["calls"][0];
        assert_eq!(most["place"], "call", "{report}");
        assert_eq!(most["function"], "Down", "{report}");
        assert_eq!(most["from"], recursive, "{report}");
        assert_eq!(most["to"], recursive + 6, "{report}");
    };

    let steps = query("Pick No 0 (Down 10000)", 1_000, 250_000, 2);
    assert_eq!(steps["budget_kind"], "steps", "{steps}");
    assert_eq!(steps["limit"], 1_000, "{steps}");
    assert_blames_recursion(&steps);

    let nodes = query("Pick No 0 (Down 10000)", 10_003, 2_500, 2);
    assert_eq!(nodes["budget_kind"], "nodes", "{nodes}");
    assert_eq!(nodes["limit"], 2_500, "{nodes}");
    assert_blames_recursion(&nodes);

    let full = query("Pick No 0 (Down 10000)", 10_003, 250_000, 2);
    assert_eq!(full["value"], "0", "{full}");
    assert_eq!(full["stats"]["max_depth_seen"], 3, "{full}");
    assert_blames_recursion(&full);

    let unused = query("Pick Yes 0 (Down 10000)", 10_003, 250_000, 2);
    assert_eq!(unused["value"], "0", "{unused}");
    assert_eq!(unused["costs"]["calls"][0]["place"], "expression");
    assert_eq!(unused["costs"]["calls"][1], Value::Null, "{unused}");

    assert_eq!(query("Down 3", 100, 100, 0)["costs"], Value::Null);
}
