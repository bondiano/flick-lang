//! Physical quantities as an ordinary module: what it computes and what its
//! types refuse.

use crate::common;
use std::fs;

use super::type_level::prints_expected;
use super::{flick_in, success};

#[test]
fn the_quantities_example_checks_and_is_formatted() {
    let dir = common::example("quantities", "examples/quantities-check");
    success(&dir, &["check", "--warnings-as-errors"]);
    success(&dir, &["fmt", "--check"]);
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn the_quantities_example_computes_and_passes_its_tests() {
    computes("js");
}

#[test]
#[ignore = "needs Go"]
fn the_quantities_example_computes_and_passes_its_tests_on_go() {
    computes("go");
}

fn computes(emit: &str) {
    prints_expected("quantities", emit);
    let dir = common::example("quantities", &format!("examples/quantities-test-{emit}"));
    success(&dir, &["test", "--target", emit]);
}

const WRONG: &str = "\
module Wrong exposing (points, dimensions)

import Quantity exposing (Distance, PositiveTime, Speed, Temperature, TemperatureDelta)

points : Temperature -> Temperature -> TemperatureDelta -> Unit
let points warm cool step =
  ignore (Quantity.add warm cool)
  ignore (Quantity.shift warm cool)
  ignore (Quantity.difference warm step)

dimensions : Distance -> PositiveTime -> Speed -> Unit
let dimensions length time pace =
  ignore (Quantity.speed time time)
  ignore (Quantity.speed pace time)
  ignore (Quantity.add length pace)
  ignore (Quantity.Quantity 1.0)
";

/// Every mistake is reported at the argument that is wrong.
#[test]
fn the_quantities_example_refuses_mixed_dimensions_where_they_are() {
    let dir = common::example("quantities", "examples/quantities-refused");
    fs::write(dir.join("src/Wrong.fl"), WRONG).expect("the wrong module");
    let out = flick_in(&dir, &["check", "--diagnostics", "json", "src/Wrong.fl"]);
    let found: Vec<String> = String::from_utf8_lossy(&out.stderr)
        .lines()
        .map(|line| {
            let found: serde_json::Value = serde_json::from_str(line).expect("NDJSON line");
            let place = |end: &str| {
                let at = found["range"][end].as_u64().expect("an offset");
                usize::try_from(at).expect("an offset in the file")
            };
            let (start, end) = (place("start"), place("end"));
            let line = WRONG[..start].lines().count();
            let code = found["code"].as_str().expect("code");
            format!("{line} {code} {}", &WRONG[start..end])
        })
        .collect();
    assert_eq!(
        found,
        [
            "7 FLICK-T003 warm",
            "7 FLICK-T003 cool",
            "8 FLICK-T003 cool",
            "9 FLICK-T003 step",
            "13 FLICK-T003 time",
            "14 FLICK-T003 pace",
            "15 FLICK-T003 pace",
            "16 FLICK-T001 Quantity.Quantity",
        ]
    );
}
