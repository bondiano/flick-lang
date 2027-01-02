use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use super::super::{Error, Program, VERSION};
use crate::FileId;

#[test]
fn incompatible_ir_version_with_unknown_dict_variant_reports_version_error() {
    let future_json = serde_json::json!({
        "ir_version": "0.39.0",
        "compiler": "flick test",
        "files": ["app.fl"],
        "modules": [{
            "name": "App",
            "items": [{
                "kind": {
                    "Value": {
                        "name": "f",
                        "dicts": [],
                        "body": {
                            "kind": {
                                "Method": {
                                    "dict": { "FutureQuantDict": { "arity": 1 } },
                                    "name": "flat_map"
                                }
                            },
                            "span": { "file": 0, "start": 0, "end": 1 }
                        }
                    }
                },
                "span": { "file": 0, "start": 0, "end": 1 }
            }],
            "types": [],
            "labels": {},
            "records": {}
        }],
        "lang": []
    });
    let text = serde_json::to_string(&future_json).expect("json");
    assert_eq!(
        Program::from_json(&text),
        Err(Error::Version {
            found: "0.39.0".into(),
        })
    );
    #[cfg(feature = "cbor")]
    {
        let mut bytes = Vec::new();
        ciborium::into_writer(&future_json, &mut bytes).expect("cbor");
        assert_eq!(
            Program::from_cbor(&bytes),
            Err(Error::Version {
                found: "0.39.0".into(),
            })
        );
    }

    // Under the current IR version, an unknown Dict variant reports Error::Format.
    let mut current_bad = future_json;
    current_bad["ir_version"] = serde_json::json!(VERSION);
    let bad_text = serde_json::to_string(&current_bad).expect("json");
    assert!(
        matches!(Program::from_json(&bad_text), Err(Error::Format(_))),
        "current IR version with unknown dict variant must fail with Error::Format"
    );
    #[cfg(feature = "cbor")]
    {
        let mut bytes = Vec::new();
        ciborium::into_writer(&current_bad, &mut bytes).expect("cbor");
        assert!(
            matches!(Program::from_cbor(&bytes), Err(Error::Format(_))),
            "current IR version CBOR with unknown dict variant must fail with Error::Format"
        );
    }
}

#[test]
fn pinned_quantified_ir_compat_fixtures_match_expected_matrix() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/compat/quantified");
    let read_fixture = |name: &str| {
        fs::read_to_string(dir.join(name)).unwrap_or_else(|e| panic!("read {name}: {e}"))
    };

    for (name, expected_version) in [
        ("ir_0_24_pre1965_plain.json", "0.24.0"),
        ("ir_0_25_1965_quantified.json", "0.25.0"),
        ("ir_0_26_quantified.json", "0.26.0"),
        ("ir_0_27_quantified.json", "0.27.0"),
        ("ir_0_27_quantified_gadt.json", "0.27.0"),
        ("ir_0_28_quantified.json", "0.28.0"),
        ("ir_0_28_quantified_gadt.json", "0.28.0"),
        ("ir_0_29_quantified.json", "0.29.0"),
        ("ir_0_29_quantified_gadt.json", "0.29.0"),
        ("ir_0_30_quantified.json", "0.30.0"),
        ("ir_0_30_quantified_gadt.json", "0.30.0"),
        ("ir_0_31_quantified.json", "0.31.0"),
        ("ir_0_31_quantified_gadt.json", "0.31.0"),
        ("ir_0_32_quantified.json", "0.32.0"),
        ("ir_0_32_quantified_gadt.json", "0.32.0"),
        ("ir_0_33_quantified.json", "0.33.0"),
        ("ir_0_33_quantified_gadt.json", "0.33.0"),
        ("ir_0_34_quantified.json", "0.34.0"),
        ("ir_0_34_quantified_gadt.json", "0.34.0"),
        ("ir_0_35_quantified.json", "0.35.0"),
        ("ir_0_35_quantified_gadt.json", "0.35.0"),
        ("ir_0_36_quantified.json", "0.36.0"),
        ("ir_0_36_quantified_gadt.json", "0.36.0"),
        ("ir_0_37_quantified.json", "0.37.0"),
        ("ir_0_37_quantified_gadt.json", "0.37.0"),
        ("ir_0_39_future_unknown_dict.json", "0.39.0"),
    ] {
        let text = read_fixture(name);
        assert_eq!(
            Program::from_json(&text),
            Err(Error::Version {
                found: expected_version.into(),
            }),
            "JSON {name}"
        );
        #[cfg(feature = "cbor")]
        {
            let value: serde_json::Value = serde_json::from_str(&text).expect("valid fixture json");
            let mut bytes = Vec::new();
            ciborium::into_writer(&value, &mut bytes).expect("fixture cbor");
            assert_eq!(
                Program::from_cbor(&bytes),
                Err(Error::Version {
                    found: expected_version.into(),
                }),
                "CBOR {name}"
            );
        }
    }

    for name in ["ir_0_38_quantified.json", "ir_0_38_quantified_gadt.json"] {
        let current_text = read_fixture(name);
        let current = Program::from_json(&current_text).expect("current quantified IR");
        assert_eq!(current.ir_version, VERSION);
        let files: BTreeSet<FileId> = (0..current.files.len())
            .map(|i| FileId::new(u32::try_from(i).expect("file id")))
            .collect();
        assert_eq!(
            crate::validate(&current, &|m| m == "Prelude" || m == "Instances", &files),
            Vec::<String>::new(),
            "{name}"
        );
        assert_eq!(Program::from_json(&current.to_json()), Ok(current.clone()));
        #[cfg(feature = "cbor")]
        {
            let cbor = current.to_cbor();
            assert_eq!(Program::from_cbor(&cbor), Ok(current.clone()));
        }
    }

    let malformed_text = read_fixture("ir_0_38_malformed_unknown_dict.json");
    assert!(
        matches!(Program::from_json(&malformed_text), Err(Error::Format(_))),
        "same-version malformed unknown Dict variant must fail with Error::Format"
    );
    #[cfg(feature = "cbor")]
    {
        let value: serde_json::Value =
            serde_json::from_str(&malformed_text).expect("valid malformed fixture json");
        let mut bytes = Vec::new();
        ciborium::into_writer(&value, &mut bytes).expect("malformed cbor");
        assert!(
            matches!(Program::from_cbor(&bytes), Err(Error::Format(_))),
            "same-version CBOR malformed unknown Dict variant must fail with Error::Format"
        );
    }
}
