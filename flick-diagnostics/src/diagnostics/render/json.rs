use serde::{Serialize, Serializer};

use crate::diagnostics::{Diagnostic, Rewrite, Severity};
use crate::source::{SourceMap, Span};

/// Version of the NDJSON event schema on stderr (`--diagnostics json`).
pub const SCHEMA_VERSION: u32 = 1;

/// Structured events shared by the CLI and hosts that return a JSON array.
pub fn json_events<'a>(
    sources: &'a SourceMap,
    diagnostics: &'a [Diagnostic],
) -> impl Iterator<Item = Event<'a>> {
    diagnostics.iter().map(move |d| Event {
        schema_version: SCHEMA_VERSION,
        kind: "diagnostic",
        code: d.code.to_string(),
        severity: match d.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Note => "note",
        },
        message: &d.message,
        path: d.span.map(|s| sources.get(s.file).path.as_str()),
        range: d.span.map(Range::from),
        related: d
            .related
            .iter()
            .map(|r| Located {
                path: &sources.get(r.span.file).path,
                range: r.span.into(),
                message: &r.message,
            })
            .collect(),
        fixes: d
            .fixes
            .iter()
            .map(|f| JsonFix {
                message: &f.message,
                safe: f.safe,
                rewrite: f.rewrite.as_ref(),
                edits: f
                    .edits
                    .iter()
                    .map(|e| JsonEdit {
                        path: &sources.get(e.span.file).path,
                        range: e.span.into(),
                        replacement: &e.replacement,
                    })
                    .collect(),
            })
            .collect(),
        counterexample: d.counterexample.as_ref().map(|found| JsonCounterexample {
            arguments: &found.arguments,
            calls: (found.calls.iter())
                .map(|(function, result)| JsonCall { function, result })
                .collect(),
        }),
    })
}

/// One JSON object per line. Other event types (`log`, `application-stderr`,
/// `package-manager-output`) share the envelope once the CLI emits them.
pub fn render_json(sources: &SourceMap, diagnostics: &[Diagnostic]) -> String {
    json_events(sources, diagnostics)
        .map(|event| serde_json::to_string(&event).expect("diagnostic event serializes") + "\n")
        .collect()
}

#[derive(Serialize)]
#[serde(rename_all = "kebab-case")]
pub struct Event<'a> {
    schema_version: u32,
    #[serde(rename = "type")]
    kind: &'static str,
    code: String,
    severity: &'static str,
    message: &'a str,
    path: Option<&'a str>,
    range: Option<Range>,
    related: Vec<Located<'a>>,
    fixes: Vec<JsonFix<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    counterexample: Option<JsonCounterexample<'a>>,
}

#[derive(Serialize)]
struct JsonCounterexample<'a> {
    #[serde(serialize_with = "as_object")]
    arguments: &'a [(String, String)],
    #[serde(skip_serializing_if = "Vec::is_empty")]
    calls: Vec<JsonCall<'a>>,
}

#[derive(Serialize)]
struct JsonCall<'a> {
    function: &'a str,
    result: &'a str,
}

/// An object whose fields keep their order.
fn as_object<S: Serializer>(fields: &[(String, String)], to: S) -> Result<S::Ok, S::Error> {
    to.collect_map(fields.iter().map(|(name, value)| (name, value)))
}

/// UTF-8 byte range, end exclusive.
#[derive(Serialize)]
struct Range {
    start: u32,
    end: u32,
}

impl From<Span> for Range {
    fn from(span: Span) -> Self {
        Range {
            start: span.start,
            end: span.end,
        }
    }
}

#[derive(Serialize)]
struct Located<'a> {
    path: &'a str,
    range: Range,
    message: &'a str,
}

#[derive(Serialize)]
struct JsonFix<'a> {
    message: &'a str,
    safe: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    rewrite: Option<&'a Rewrite>,
    edits: Vec<JsonEdit<'a>>,
}

#[derive(Serialize)]
struct JsonEdit<'a> {
    path: &'a str,
    range: Range,
    replacement: &'a str,
}
