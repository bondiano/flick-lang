use flick_plugin::{AttributeSpec, AttributeTarget, HeadSpec, PluginMetadata};

use super::{
    is_reserved_projection_schema, is_valid_projection_schema, is_valid_projection_version,
    validate,
};
use crate::diagnostics::codes;
use crate::plugin::first_party;

#[test]
fn std_metadata_is_valid() {
    let issues = validate(
        first_party::PACKAGE,
        first_party::metadata(),
        first_party::head_catalog(),
    );
    assert!(issues.is_empty(), "{issues:?}");
}

#[test]
#[allow(clippy::too_many_lines)]
fn external_plugin_rejects_own_codes_conflicts_and_malformed_specs() {
    let bad = PluginMetadata {
        heads: vec![
            HeadSpec {
                head: "sql".into(),
                module: "Other".into(),
                ..HeadSpec::default()
            },
            HeadSpec {
                head: "result".into(),
                module: "Other".into(),
                ..HeadSpec::default()
            },
            HeadSpec {
                head: "bad_combo".into(),
                module: "Other".into(),
                top: true,
                bare: true,
                ..HeadSpec::default()
            },
            HeadSpec {
                head: "BadCap".into(),
                module: "not_cap".into(),
                ..HeadSpec::default()
            },
        ],
        watch: vec!["not_valid".into()],
        derives: vec!["Unqualified".into()],
        own_codes: vec!["U001".into()],
        attributes: vec![
            AttributeSpec {
                name: "BadCap".into(),
                targets: vec![AttributeTarget::Declaration],
                doc: String::new(),
            },
            AttributeSpec {
                name: "a.b.c".into(),
                targets: vec![AttributeTarget::Declaration],
                doc: String::new(),
            },
            AttributeSpec {
                name: "cell".into(),
                targets: vec![AttributeTarget::Declaration],
                doc: String::new(),
            },
            AttributeSpec {
                name: "inline".into(),
                targets: vec![AttributeTarget::Declaration],
                doc: String::new(),
            },
            AttributeSpec {
                name: "optimize".into(),
                targets: vec![AttributeTarget::Declaration],
                doc: String::new(),
            },
            AttributeSpec {
                name: "empty_targets".into(),
                targets: Vec::new(),
                doc: String::new(),
            },
            AttributeSpec {
                name: "dup_targets".into(),
                targets: vec![AttributeTarget::RecordField, AttributeTarget::RecordField],
                doc: String::new(),
            },
            AttributeSpec {
                name: "dup_attr".into(),
                targets: vec![AttributeTarget::RecordField],
                doc: String::new(),
            },
            AttributeSpec {
                name: "dup_attr".into(),
                targets: vec![AttributeTarget::Variant],
                doc: String::new(),
            },
        ],
        projections: vec![
            "single".into(),
            "Bad.Caps".into(),
            "flick.javascript".into(),
            "acme.facts".into(),
            "acme.facts".into(),
        ],
    };
    let issues = validate("ext", &bad, first_party::head_catalog());
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P036 && i.message.contains("own_codes"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P044 && i.message.contains("`sql`"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P044 && i.message.contains("`@inline`"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P044 && i.message.contains("`@optimize`"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P044 && i.message.contains("`result`"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P036 && i.message.contains("contradictory"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P036 && i.message.contains("invalid block head"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P036 && i.message.contains("invalid watched name"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P036 && i.message.contains("invalid derive class"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P036 && i.message.contains("`@BadCap`"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P036 && i.message.contains("`@a.b.c`"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P044 && i.message.contains("`@cell`"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P036 && i.message.contains("no targets"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P036 && i.message.contains("duplicate targets"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P036 && i.message.contains("duplicate attribute"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P036 && i.message.contains("`single`"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P036 && i.message.contains("`Bad.Caps`"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P044 && i.message.contains("`flick.javascript`"))
    );
    assert!(
        issues
            .iter()
            .any(|i| i.code == codes::P036 && i.message.contains("duplicate projection schema"))
    );
}

#[test]
fn projection_schema_and_version_validation() {
    for ok in ["flick.ui", "flick.ui.templates", "acme.my-facts", "a.b_1"] {
        assert!(is_valid_projection_schema(ok), "{ok}");
    }
    for bad in ["", "single", "Upper.case", "a..b", "a.b-", "a.b--c", "a.1b"] {
        assert!(!is_valid_projection_schema(bad), "{bad}");
    }
    for reserved in [
        "flick.javascript",
        "flick.typescript",
        "flick.go",
        "flick.interface",
    ] {
        assert!(is_reserved_projection_schema(reserved), "{reserved}");
    }
    assert!(!is_reserved_projection_schema("flick.ui"));
    for ok in ["0.1.0", "1.0.0", "12.34.56"] {
        assert!(is_valid_projection_version(ok), "{ok}");
    }
    for bad in ["", "0.1", "1.0.0.0", "01.0.0", "1.0.0-alpha", "v1.0.0"] {
        assert!(!is_valid_projection_version(bad), "{bad}");
    }
}
