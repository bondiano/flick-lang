//! What a published interface tells an importer of the `@inline` hints of
//! a module: the hint of each exported value, and nothing of the rest.

use flick_ir::InlineHint;
use serde_json::Value;

use super::interface;
use crate::iface;
use crate::ir::inline_tests::HINTS;
use crate::ir::tests::check_text;

#[test]
fn a_published_interface_carries_the_hints_of_exported_values() {
    let (ir, checked) = check_text("App.Hints", HINTS).expect("checks");
    let built = interface(&ir, &checked, None, &[], &|_| None).expect("public ABI");
    let text = iface::write(&built).expect("publish");
    let read = iface::read(text.as_bytes(), "App.Hints").expect("import");
    assert_eq!(read, built);
    let values = read.abi.expect("value summaries").values;
    let hint = |name: &str| {
        let summary = values.iter().find(|s| s.name == name);
        summary
            .unwrap_or_else(|| panic!("no summary of `{name}`"))
            .inline
    };
    for (name, expected) in [
        ("inc", Some(InlineHint::Prefer)),
        ("add_two", Some(InlineHint::Always)),
        ("add_three", Some(InlineHint::Never)),
        ("plain", None),
        ("is_even", Some(InlineHint::Prefer)),
        ("is_odd", Some(InlineHint::Never)),
        // the selected native binding is foreign code, with no body to expand
        ("hypot", None),
        ("fallback", Some(InlineHint::Never)),
        ("doubled", Some(InlineHint::Always)),
    ] {
        assert_eq!(hint(name), expected, "{name}");
    }
    // a private function stays out of the interface, hint and all
    assert!(values.iter().all(|s| s.name != "hidden"));
    assert!(!text.contains("hidden"), "{text}");
}

#[test]
fn an_interface_without_hints_reads_as_unannotated_and_a_bad_one_is_rejected() {
    let (ir, checked) = check_text("App.Hints", HINTS).expect("checks");
    let built = interface(&ir, &checked, None, &[], &|_| None).expect("public ABI");
    let text = iface::write(&built).expect("publish");
    assert!(text.contains("\"inline\": \"never\""), "{text}");
    let mut without: Value = serde_json::from_str(&text).expect("JSON");
    for summary in without["abi"]["values"].as_array_mut().expect("summaries") {
        summary.as_object_mut().expect("a summary").remove("inline");
    }
    let without = without.to_string();
    assert!(!without.contains("inline"));
    let read = iface::read(without.as_bytes(), "App.Hints").expect("a file without hints");
    let values = read.abi.expect("value summaries").values;
    assert!(values.iter().all(|s| s.inline.is_none()), "{values:?}");
    let broken = text.replace("\"inline\": \"never\"", "\"inline\": \"sometimes\"");
    assert!(iface::read(broken.as_bytes(), "App.Hints").is_err());
}

/// The Go build's layout copies of a function keep its hint.
#[cfg(feature = "native-project")]
#[test]
fn a_layout_copy_for_go_keeps_the_hint_of_its_source() {
    use flick_ir::{ItemKind, Module};

    use super::builtin_modules;
    use crate::codegen::go::specialize::{SpecializeConfig, specialize_program};
    use crate::ir::lang_items;

    let source = "module App exposing (main)\n\n\
                  @inline never\n@optimize(size)\nkeep : a -> a\nlet keep x = x\n\n\
                  @inline always\nbump : Int -> Int\nlet bump x = keep x + 1\n\n\
                  main : Unit -> Int\nlet main () = bump (keep 41)\n";
    let (ir, _) = check_text("App", source).expect("checks");
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let roots = [("App".to_owned(), "main".to_owned())];
    let config = SpecializeConfig::default();
    let specialized = specialize_program(&[&ir], &builtins, &lang_items(), &roots, &config)
        .expect("specializes")
        .expect("has a root");
    for item in specialized.own.iter().flat_map(|m| &m.items) {
        if let ItemKind::Value { name, .. } = &item.kind
            && name.starts_with("keep")
        {
            assert_eq!(item.optimize_mode(), Some(flick_ir::OptimizeMode::Size));
        }
    }
    let hints: Vec<(&str, Option<InlineHint>)> = (specialized.own.iter())
        .flat_map(|m| &m.items)
        .filter_map(|item| match &item.kind {
            ItemKind::Value { name, inline, .. } => Some((name.as_str(), *inline)),
            _ => None,
        })
        .collect();
    let of = |prefix: &str| -> Vec<Option<InlineHint>> {
        (hints.iter())
            .filter(|(name, _)| name.starts_with(prefix))
            .map(|(_, hint)| *hint)
            .collect()
    };
    assert!(!of("keep").is_empty(), "{hints:?}");
    assert!(
        of("keep").iter().all(|h| *h == Some(InlineHint::Never)),
        "{hints:?}"
    );
    assert_eq!(of("bump"), [Some(InlineHint::Always)], "{hints:?}");
    assert_eq!(of("main"), [None], "{hints:?}");
}

#[test]
fn optimize_modes_reach_the_public_interface() {
    use crate::ir::inline_tests::GOALS;
    use flick_ir::OptimizeMode;

    let (ir, checked) = check_text("App", GOALS).expect("checks");
    let built = interface(&ir, &checked, None, &[], &|_| None).expect("public ABI");
    let text = iface::write(&built).expect("publish");
    let read = iface::read(text.as_bytes(), "App").expect("import");
    assert_eq!(read, built);
    let values = read.abi.expect("value summaries").values;
    for (name, mode) in [
        ("fast", Some(OptimizeMode::Speed)),
        ("compact", Some(OptimizeMode::Size)),
        ("trace", Some(OptimizeMode::None)),
        ("plain", None),
    ] {
        let value = values.iter().find(|s| s.name == name).expect("exported");
        assert_eq!(value.optimize, mode, "{name}");
    }
    let broken = text.replace("\"optimize\": \"speed\"", "\"optimize\": \"fast\"");
    assert!(iface::read(broken.as_bytes(), "App").is_err());
}
