//! The `[lint]` table of `flick.toml`.

use std::collections::BTreeMap;
use std::ops;

use serde::Deserialize;
use toml::Spanned;

use crate::diagnostics::{Code, Diagnostic, codes};
use crate::source::{FileId, Span};
use crate::types::{RequireSignatures, ShortFunctions, Thresholds};

#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(rename_all = "kebab-case")]
pub(super) struct RawLint {
    #[serde(default)]
    allow: Vec<Spanned<String>>,
    pub(super) no_let_assert: Option<bool>,
    #[serde(default)]
    pub(super) unused_proof_premises: bool,
    max_function_lines: Option<Spanned<i64>>,
    max_nesting: Option<Spanned<i64>>,
    max_complexity: Option<Spanned<i64>>,
    max_params: Option<Spanned<i64>>,
    #[serde(default)]
    max_params_by_function: BTreeMap<String, Spanned<i64>>,
    short_functions: Option<Spanned<String>>,
    provider_lists: Option<Spanned<String>>,
    require_signatures: Option<Spanned<String>>,
}

/// The codes `allow` names, the limits of `max-params-by-function` and the
/// thresholds and levels of the other keys.
#[allow(
    clippy::type_complexity,
    reason = "the three settings `Config` keeps apart"
)]
pub(super) fn settings(
    lint: &RawLint,
    span: &dyn Fn(ops::Range<usize>) -> Span,
) -> Result<(Vec<Code>, Vec<(String, u32)>, Thresholds), Diagnostic> {
    let allow = lint
        .allow
        .iter()
        .map(|c| {
            c.get_ref().parse::<Code>().map_err(|()| {
                let message = format!(
                    "unknown diagnostic code `{}` in `[lint] allow`",
                    c.get_ref()
                );
                Diagnostic::error(codes::P005, message, span(c.span()))
            })
        })
        .collect::<Result<_, _>>()?;
    let threshold = |raw: Option<&Spanned<i64>>, key: &str, default: u32| match raw {
        None => Ok(default),
        Some(n) => u32::try_from(*n.get_ref())
            .ok()
            .filter(|&n| n > 0)
            .ok_or_else(|| {
                let message = format!("`[lint] {key}` is a positive integer");
                Diagnostic::error(codes::P005, message, span(n.span()))
            }),
    };
    let level = |raw: &Option<Spanned<String>>, key: &str, default| match raw {
        None => Ok(default),
        Some(level) => match level.get_ref().as_str() {
            "require" => Ok(ShortFunctions::Require),
            "warn" => Ok(ShortFunctions::Warn),
            "off" => Ok(ShortFunctions::Off),
            other => {
                let message =
                    format!("`[lint] {key}` is \"require\", \"warn\" or \"off\", not \"{other}\"");
                Err(Diagnostic::error(codes::P005, message, span(level.span())))
            }
        },
    };
    let mut max_params_by_function = Vec::new();
    for (name, value) in &lint.max_params_by_function {
        let at = span(value.span());
        if !function_name(name, at.file) {
            let message =
                format!("expected a qualified function name like `App.Main.derive`, got `{name}`");
            return Err(Diagnostic::error(codes::P005, message, at));
        }
        let limit = threshold(Some(value), "max-params-by-function", 0)?;
        max_params_by_function.push((name.clone(), limit));
    }
    let defaults = Thresholds::default();
    let thresholds = Thresholds {
        function_lines: threshold(
            lint.max_function_lines.as_ref(),
            "max-function-lines",
            defaults.function_lines,
        )?,
        nesting: threshold(lint.max_nesting.as_ref(), "max-nesting", defaults.nesting)?,
        complexity: threshold(
            lint.max_complexity.as_ref(),
            "max-complexity",
            defaults.complexity,
        )?,
        params: threshold(lint.max_params.as_ref(), "max-params", defaults.params)?,
        short_functions: level(
            &lint.short_functions,
            "short-functions",
            defaults.short_functions,
        )?,
        provider_lists: level(
            &lint.provider_lists,
            "provider-lists",
            defaults.provider_lists,
        )?,
        require_signatures: match &lint.require_signatures {
            None => defaults.require_signatures,
            Some(mode) => match mode.get_ref().as_str() {
                "exported" => RequireSignatures::Exported,
                "all" => RequireSignatures::All,
                other => {
                    let message = format!(
                        "`[lint] require-signatures` is \"exported\" or \"all\", not \"{other}\""
                    );
                    return Err(Diagnostic::error(codes::P005, message, span(mode.span())));
                }
            },
        },
    };
    Ok((allow, max_params_by_function, thresholds))
}

/// The settings of `[lint]` that the manifest `text` writes, as `key = value`;
/// [`Thresholds`] does not tell them from the defaults.
pub fn written(text: &str) -> Vec<String> {
    let manifest: toml::Table = toml::from_str(text).unwrap_or_default();
    let lint = manifest.get("lint").and_then(toml::Value::as_table);
    (lint.into_iter().flatten())
        .map(|(key, value)| format!("{key} = {value}"))
        .collect()
}

fn function_name(name: &str, file: FileId) -> bool {
    use crate::syntax::{kind::SyntaxKind as K, lexer::lex};
    let valid = |part: &str, kind| {
        let (tokens, errors) = lex(part, file);
        errors.is_empty() && tokens.len() == 1 && tokens[0].kind == kind
    };
    name.rsplit_once('.').is_some_and(|(module, value)| {
        valid(value, K::Ident) && module.split('.').all(|part| valid(part, K::Con))
    })
}

#[cfg(test)]
#[path = "lint_tests.rs"]
mod tests;
