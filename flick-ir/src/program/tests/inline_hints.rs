//! The `@inline` hint of a value on the wire: every mode survives both
//! forms, an absent one writes nothing, and an unknown one is malformed.

use super::program;
use crate::{InlineHint, ItemKind, Program};

fn hinted(hint: Option<InlineHint>) -> Program {
    let mut p = program(1.0);
    let ItemKind::Value { inline, .. } = &mut p.modules[0].items[0].kind else {
        unreachable!("the test program holds a value");
    };
    *inline = hint;
    p
}

#[test]
fn every_hint_and_its_absence_round_trip() {
    for hint in [
        None,
        Some(InlineHint::Prefer),
        Some(InlineHint::Always),
        Some(InlineHint::Never),
    ] {
        let p = hinted(hint);
        assert_eq!(Program::from_json(&p.to_json()), Ok(p.clone()), "{hint:?}");
        #[cfg(feature = "cbor")]
        assert_eq!(Program::from_cbor(&p.to_cbor()), Ok(p), "{hint:?}");
    }
}

#[test]
fn a_hint_is_written_by_its_mode_and_an_absent_one_not_at_all() {
    let unannotated = hinted(None);
    assert!(!unannotated.to_json().contains("inline"));
    #[cfg(feature = "cbor")]
    assert_eq!(unannotated.to_cbor(), program(1.0).to_cbor());
    for (hint, word) in [
        (InlineHint::Prefer, "prefer"),
        (InlineHint::Always, "always"),
        (InlineHint::Never, "never"),
    ] {
        let json = hinted(Some(hint)).to_json();
        assert!(json.contains(&format!("\"inline\":\"{word}\"")), "{json}");
    }
}

#[test]
fn an_unknown_hint_is_malformed() {
    let json = hinted(Some(InlineHint::Never)).to_json();
    for bad in ["\"sometimes\"", "\"Never\"", "true", "1"] {
        let broken = json.replace("\"never\"", bad);
        assert_ne!(broken, json);
        assert!(Program::from_json(&broken).is_err(), "{bad} was accepted");
    }
}

#[test]
fn the_argument_of_the_attribute_names_the_hint() {
    assert_eq!(InlineHint::from_argument(""), Some(InlineHint::Prefer));
    assert_eq!(
        InlineHint::from_argument("always"),
        Some(InlineHint::Always)
    );
    assert_eq!(InlineHint::from_argument("never"), Some(InlineHint::Never));
    assert_eq!(InlineHint::from_argument("sometimes"), None);
}

#[test]
fn optimization_goal_is_optional_and_round_trips_independently_of_inline() {
    let absent = hinted(None).to_json();
    assert!(!absent.contains("\"optimize\""));
    let with_mode = |mode: &str| {
        absent.replace(
            "\"Value\":{",
            &format!("\"Value\":{{\"optimize\":\"{mode}\","),
        )
    };
    for mode in ["speed", "size", "none"] {
        let p = Program::from_json(&with_mode(mode)).expect("valid goal");
        assert!(p.to_json().contains(&format!("\"optimize\":\"{mode}\"")));
        #[cfg(feature = "cbor")]
        assert_eq!(Program::from_cbor(&p.to_cbor()), Ok(p));
    }
    assert!(Program::from_json(&with_mode("fast")).is_err());
}
