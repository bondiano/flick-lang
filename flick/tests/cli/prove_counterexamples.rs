//! The counterexample of `flick prove --diagnostics json` as data.

use serde_json::{Value, json};

use crate::common::{flick_in, project};
use crate::prove_contracts::{LIB, json_diagnostics};

/// Each function has a contract that it breaks in its own way.
const BROKEN: &str = r"module App.Main exposing (..)

type Level =
  | Low
  | High Int

signed : Int -> Bool -> Int
let signed n flag
where
  require (n == -7 && flag)
  ensure (fun r -> 0 <= r)
=
  n

up : Int -> Int
let up n
where
  ensure (fun r -> n <= r)
=
  n + 1

down : Int -> Int
let down n
where
  ensure (fun r -> r <= n)
=
  n - 1

raised : Level -> Int
let raised level
where
  ensure (fun r -> r == 0)
=
  match level with
  | Low -> 0
  | High n -> if n == 3 then 1 else 0

reserve : Int -> Int
let reserve n
where
  require (0 <= n)
  ensure (fun r -> -1 <= r)
=
  n

room : Int -> Int
let room n
where
  require (n == 9)
  ensure (fun r -> 0 <= r)
=
  reserve n
";

fn diagnostics(name: &str, source: &str) -> Vec<Value> {
    let files = [("flick.toml", LIB), ("src/App/Main.fl", source)];
    let dir = project(&format!("prove_counterexamples_{name}"), &files);
    json_diagnostics(&flick_in(&dir, &["--diagnostics", "json", "prove"]).stderr)
}

#[test]
fn a_counterexample_names_each_value() {
    let all = diagnostics("values", BROKEN);
    let found: Vec<&Value> = all.iter().map(|d| &d["counterexample"]).collect();
    let expected = [
        json!({ "arguments": { "n": "-7", "flag": "true" } }),
        json!({ "arguments": { "n": "2147483647" } }),
        json!({ "arguments": { "n": "-2147483648" } }),
        json!({ "arguments": { "level": "High 3" } }),
        // the contract of `reserve` allows it, and no argument is -1
        json!({
            "arguments": { "n": "9" },
            "calls": [{ "function": "reserve", "result": "-1" }],
        }),
    ];
    assert_eq!(found, expected.iter().collect::<Vec<_>>());
    let message = all.last().and_then(|d| d["message"].as_str());
    let text = "e.g. when `n = 9, reserve(...) = -1`";
    assert!(message.is_some_and(|m| m.contains(text)), "{message:?}");
}

#[test]
fn a_diagnostic_without_a_counterexample_has_no_such_field() {
    let refused = BROKEN.replace("  n + 1\n", "  n / 2\n");
    let all = diagnostics("absent", &refused);
    let without: Vec<_> = (all.iter())
        .filter(|d| d.get("counterexample").is_none())
        .map(|d| d["code"].clone())
        .collect();
    assert_eq!(without, ["FLICK-T082"]);
}
