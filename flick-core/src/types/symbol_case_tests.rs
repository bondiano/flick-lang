//! The case mapping of the type level is the runtime's: for every Unicode
//! scalar, `upper` and `lower` give what the tables of `String.CaseData`
//! give, read here a second way, by a plain scan of every run.

use std::collections::HashMap;

use super::{list, lower, numbers, source, upper};

/// What the runs and specials of `prefix` map, each run spelled out code
/// point by code point: a second reading of the table, by no search.
fn spelled_out(prefix: &str) -> HashMap<u32, String> {
    let source = source();
    let mut map = HashMap::new();
    let runs = numbers(list(source, &format!("{prefix}_runs")));
    for run in runs.chunks(4) {
        let (lo, hi, delta, step) = (run[0], run[1], run[2], run[3]);
        for cp in (lo..=hi).step_by(usize::try_from(step).expect("a step")) {
            let m = u32::try_from(cp + delta).expect("a code point");
            let text = char::from_u32(m).expect("a scalar").to_string();
            map.insert(u32::try_from(cp).expect("a code point"), text);
        }
    }
    for row in list(source, &format!("{prefix}_special")).split("),") {
        let Some((key, text)) = row.split_once(',') else {
            continue;
        };
        let key = key
            .trim()
            .trim_start_matches('(')
            .trim()
            .parse()
            .expect("a code point");
        let text = text.trim().trim_end_matches(')').trim().trim_matches('"');
        map.insert(key, text.to_owned());
    }
    map
}

#[test]
fn every_scalar_maps_as_the_runtime_table_maps_it() {
    let (uppers, lowers) = (spelled_out("upper"), spelled_out("lower"));
    let mut checked = 0;
    for cp in (0..=0x10_FFFF).filter(|cp| !(0xD800..=0xDFFF).contains(cp)) {
        let c = char::from_u32(cp).expect("a scalar").to_string();
        let expected =
            |map: &HashMap<u32, String>| map.get(&cp).cloned().unwrap_or_else(|| c.clone());
        assert_eq!(upper(&c), expected(&uppers), "upper of U+{cp:04X}");
        // a capital sigma alone is no final one
        assert_eq!(lower(&c), expected(&lowers), "lower of U+{cp:04X}");
        checked += 1;
    }
    assert_eq!(checked, 0x10_F800);
}

#[test]
fn a_mapping_to_more_scalars_and_a_final_sigma() {
    assert_eq!(upper("straße"), "STRASSE");
    assert_eq!(upper("ﬁ"), "FI");
    assert_eq!(lower("İ"), "i\u{307}");
    // a capital sigma after a cased letter and before none is final
    assert_eq!(lower("ΟΔΟΣ"), "οδος");
    assert_eq!(lower("ΟΔΟΣ ΚΑΙ"), "οδος και");
    // past the case-ignorable ones, on both sides
    assert_eq!(lower("ΟΔΟΣ'"), "οδος'");
    assert_eq!(lower("Σ"), "σ");
    assert_eq!(lower("ΣΑ"), "σα");
}
