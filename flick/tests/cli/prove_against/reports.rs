//! The whole of both reports for one comparison of a module.

use serde_json::json;

use super::{UNITS, compare, event, git, repository, text};

const OLD: &str = "\
module App.Inventory exposing (consume, reserve, label, refund, name, free, spare)

import App.Units as Units

consume : Int -> Int -> Int
let consume available used = if used == available then available else used

reserve : Int -> Int -> Int
let reserve _ _ = 0

label : Int -> String
let label _ = \"some\"

refund : Int -> Int
let refund paid = paid

name : Int -> String
let name _ = \"a\" ++ \"b\"

free : Int -> Int
let free n = Units.none n

spare : Int -> Int
let spare n = n
";

const NEW: &str = "\
module App.Inventory exposing (consume, reserve, label, restock, name, free, spare)

import App.Units as Units

consume : Int -> Int -> Int
let consume _ used = used

reserve : Int -> Int -> Int
let reserve available used = if available == 0 && used == 0 then 1 else 0

label : Int -> String
let label _ =
  \"some\" ++ \"one\"

restock : Int -> Int
let restock n = n

name : Int -> String
let name _ = \"a\" ++ \"b\"

free : Int -> Int
let free n = Units.none n

spare : Int -> Int
let spare other = other
";

#[test]
fn both_reports_say_the_same_of_every_function() {
    let old = [("src/App/Inventory.fl", OLD), ("src/App/Units.fl", UNITS)];
    let repository = repository("against_reports", &old);
    let hash = git(&repository.dir, &["rev-parse", "HEAD"]);
    let hash = hash.trim();
    repository.write("src/App/Inventory.fl", NEW);

    let out = compare(&repository, &[]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert_eq!(text(&out.stderr), "");
    let report = format!(
        "\
Comparing with {hash} (v1), the working tree has local changes

App.Inventory
  preserved   consume
  incomplete  label     body: outside the fragment: `++` on `String` is outside the domain
                          src/App/Inventory.fl:13:3
  changed     refund    removed
  changed     reserve   body: at available = 0, used = 0 it gave 0 and gives 1
  added       restock

9 functions selected: 5 affected, 4 unchanged
1 preserved, 2 changed, 1 incomplete, 1 added
Changed: `refund` is gone, `reserve` gives another result. Not a full comparison: `label` was not compared.
"
    );
    assert_eq!(text(&out.stdout), report);
    // it is what the command is asked for, no service output
    assert_eq!(text(&compare(&repository, &["--quiet"]).stdout), report);

    let out = compare(&repository, &["--diagnostics", "json"]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let found = event(&out);
    let status =
        |own, body| json!({ "own": own, "domain": "proved", "guarantee": "proved", "body": body });
    let expected = json!({
        "schema-version": 1,
        "type": "comparison",
        "domain": "PureTotalV2",
        "compiler": env!("CARGO_PKG_VERSION"),
        "baseline": { "revision": "v1", "commit": hash },
        "candidate": { "commit": hash, "dirty": true, "digest": found["candidate"]["digest"] },
        "scope": { "project": ".", "paths": [] },
        "outcome": "changed",
        "selected": 9,
        "counts": { "unchanged": 4, "preserved": 1, "changed": 2, "incomplete": 1, "added": 1 },
        "functions": [
            {
                "module": "App.Inventory", "name": "consume", "outcome": "preserved",
                "obligations": status("proved", "proved"),
            },
            {
                "module": "App.Inventory", "name": "label", "outcome": "incomplete",
                "reason": "outside-fragment", "obligations": status("refused", "refused"),
                "detail": "`++` on `String` is outside the domain",
                "at": {
                    "revision": "candidate", "file": "src/App/Inventory.fl", "line": 13, "column": 3
                },
            },
            { "module": "App.Inventory", "name": "refund", "outcome": "changed", "reason": "removed" },
            {
                "module": "App.Inventory", "name": "reserve", "outcome": "changed", "reason": "body",
                "obligations": status("proved", "refuted"),
                "counterexample": {
                    "kind": "behavior", "arguments": { "available": "0", "used": "0" },
                    "baseline": "0", "candidate": "1",
                },
            },
            { "module": "App.Inventory", "name": "restock", "outcome": "added" },
        ],
    });
    assert_eq!(found, expected);
}
