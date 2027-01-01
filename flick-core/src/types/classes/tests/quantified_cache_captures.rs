//! Repeated uses of the same generic list instance must preserve the evidence
//! for its element type, including when a lambda captures that evidence.

use std::fmt::Write as _;
use std::time::Instant;

use super::{CacheMode, Dict, assert_differential_equiv, check_all_mode, error_codes};

const MODULE: &str = "Cache.Captures";
const PREFIX: &str = r#"module Cache.Captures exposing (run)

class Named a =
  title : a -> String

instance Named Int =
  let title _ = "integer"

instance Named Bool =
  let title _ = "boolean"

instance Named a => Named (List a) =
  let title xs =
    match xs with
    | [] -> "empty"
    | [x, ..._] -> title x

store : forall a. Named a => a -> (a, () -> String)
let store x = (x, fun () -> title x)

invoke : forall a. (a, () -> String) -> String
let invoke (_, f) = f ()

peek : forall a. Named a => (a, () -> String) -> String
let peek (v, _) = title v

run : Int -> List String
let run n =
"#;

fn source(reverse: bool, consumer: &str) -> String {
    let mut body = PREFIX.to_owned();
    let mut results = Vec::new();
    for depth in 0..=4 {
        for site in 1..=5 {
            let mut cases = [("a", "+"), ("b", ">")];
            if reverse {
                cases.reverse();
            }
            for (suffix, op) in cases {
                let name = format!("v_{depth}_{site}{suffix}");
                let value = format!("{}(n {op} {site}){}", "[".repeat(depth), "]".repeat(depth));
                if consumer == "immediate" {
                    writeln!(body, "  let {name} = invoke (store {value})").expect("write fixture");
                    results.push(name);
                } else {
                    writeln!(body, "  let {name} = store {value}").expect("write fixture");
                    results.push(format!("{consumer} {name}"));
                }
            }
        }
    }
    writeln!(body, "  [{}]", results.join(", ")).expect("write fixture");
    body
}

fn cases() -> impl Iterator<Item = (String, String)> {
    [false, true].into_iter().flat_map(|reverse| {
        ["peek", "immediate", "invoke"].map(|consumer| {
            (
                format!("{consumer} reverse={reverse}"),
                source(reverse, consumer),
            )
        })
    })
}

fn matches_goal(dict: &Dict, depth: usize, leaf: &str) -> bool {
    let Dict::Instance { name, args, .. } = dict else {
        return false;
    };
    if depth == 0 {
        return name == leaf && args.is_empty();
    }
    matches!(args.as_slice(), [child] if name.starts_with("Named (List ") && matches_goal(child, depth - 1, leaf))
}

#[test]
fn captured_goals_keep_their_element_dictionaries() {
    for (label, text) in cases() {
        let (on, off) = assert_differential_equiv(&label, &[(MODULE, &text)]);
        assert!(
            error_codes(&on.diagnostics).is_empty(),
            "{label}: {:?}",
            on.diagnostics
        );
        assert!(on.telemetry.cache.ground_hits > 0, "{label}");
        assert_eq!(off.telemetry.cache.ground_hits, 0, "{label}");
        for depth in 0..=4 {
            for leaf in ["Named Int", "Named Bool"] {
                let count = on
                    .dicts
                    .iter()
                    .filter(|d| matches_goal(d, depth, leaf))
                    .count();
                assert!(
                    count >= 5,
                    "{label}: {count} goals at depth {depth} for {leaf}"
                );
            }
        }
    }
}

#[test]
#[ignore = "release checker benchmark, three warmups and eleven samples"]
fn measure_captured_goals() {
    let inputs: Vec<_> = cases().collect();
    let mut samples = [Vec::new(), Vec::new()];
    let mut modes = [(0, CacheMode::Disabled), (1, CacheMode::Enabled)];
    for round in 0..14 {
        for (index, mode) in modes {
            let start = Instant::now();
            let (mut steps, mut hits, mut entries) = (0, 0, 0);
            for (label, text) in &inputs {
                let run = check_all_mode(&[(MODULE, text)], mode);
                assert!(error_codes(&run.diagnostics).is_empty(), "{label}");
                steps += run.telemetry.steps;
                hits += run.telemetry.cache.ground_hits;
                entries += run.dicts.len();
            }
            if round >= 3 {
                samples[index].push(start.elapsed());
            }
            if round == 13 {
                samples[index].sort_unstable();
                eprintln!(
                    "{mode:?}: {entries} evidence entries, {steps} steps, {hits} ground hits, median {:?}",
                    samples[index][5]
                );
            }
        }
        modes.reverse();
    }
}
