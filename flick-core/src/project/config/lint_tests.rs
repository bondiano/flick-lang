use std::ops::Range;

use super::{RawLint, settings};
use crate::diagnostics::{Diagnostic, codes};
use crate::source::{FileId, Span};
use crate::types::{ProviderLists, RequireSignatures, ShortFunctions, Thresholds};

fn thresholds(text: &str) -> Result<Thresholds, Diagnostic> {
    let raw: RawLint = toml::from_str(text).expect("a [lint] table");
    let span = |r: Range<usize>| {
        let at = |n| u32::try_from(n).expect("small");
        Span::new(FileId::default(), at(r.start), at(r.end))
    };
    settings(&raw, &span).map(|(_, _, thresholds)| thresholds)
}

#[test]
fn provider_lists_take_the_levels_of_short_functions() {
    let defaults = thresholds("").expect("valid");
    assert_eq!(defaults.provider_lists, ProviderLists::Require);
    for (written, level) in [
        ("require", ProviderLists::Require),
        ("warn", ProviderLists::Warn),
        ("off", ProviderLists::Off),
    ] {
        let set = thresholds(&format!("provider-lists = \"{written}\"")).expect("valid");
        assert_eq!(set.provider_lists, level, "{written}");
        assert_eq!(set.short_functions, ShortFunctions::Require, "{written}");
    }
    let text = "short-functions = \"off\"\nprovider-lists = \"error\"\n";
    let err = thresholds(text).expect_err("an unknown level");
    assert_eq!(err.code, codes::P005);
    assert_eq!(
        err.message,
        "`[lint] provider-lists` is \"require\", \"warn\" or \"off\", not \"error\""
    );
    let at = err.span.expect("the value's span");
    assert_eq!(&text[at.start as usize..at.end as usize], "\"error\"");
}

#[test]
fn require_signatures_defaults_to_exported_and_validates_values() {
    let defaults = thresholds("").expect("valid");
    assert_eq!(defaults.require_signatures, RequireSignatures::Exported);
    for (written, expected) in [
        ("exported", RequireSignatures::Exported),
        ("all", RequireSignatures::All),
    ] {
        let set = thresholds(&format!("require-signatures = \"{written}\"")).expect("valid");
        assert_eq!(set.require_signatures, expected, "{written}");
    }
    let text = "require-signatures = \"none\"\n";
    let err = thresholds(text).expect_err("an unknown mode");
    assert_eq!(err.code, codes::P005);
    assert_eq!(
        err.message,
        "`[lint] require-signatures` is \"exported\" or \"all\", not \"none\""
    );
    let at = err.span.expect("the value's span");
    assert_eq!(&text[at.start as usize..at.end as usize], "\"none\"");
}
