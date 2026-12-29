//! One question and its answer: the replies of the language server, in
//! UTF-16 positions and URIs, become the paths, byte ranges, lines and
//! columns of `flick agent --json`.

use std::path::{Path, PathBuf};
use std::slice;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::diagnostics::{Diagnostic, Severity, codes, render as renderers};
use flick_core::fmt::canonical;
use flick_core::ide::Ide;
use flick_core::ide::context::{self, Graph, Place};
use flick_core::source::SourceMap;
use serde::Serialize;
use serde_json::{Value, json};

use super::target::{Paths, Target, invalid};
use crate::commands::agent::Failure;
use crate::commands::agent::envelope::{Envelope, Live, Outcome, SCHEMA_VERSION};
use crate::lsp::session::{self, Session, Stop};
use crate::lsp::{Snapshot, protocol};

/// The longest list of errors that say why an answer is partial.
const REASONS: usize = 5;

/// Why a question has no answer.
pub enum Refusal {
    /// The client does not want it.
    Cancelled,
    Failed {
        failure: Failure,
        /// Where each candidate of the failure is declared.
        places: Vec<Place>,
    },
}

impl From<Failure> for Refusal {
    fn from(failure: Failure) -> Self {
        Self::Failed {
            failure,
            places: Vec::new(),
        }
    }
}

impl From<Stop> for Refusal {
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Cancelled => Self::Cancelled,
            Stop::Panicked => {
                let message = "internal error: the language server failed; its log says where";
                let diagnostic = Diagnostic::new(codes::P003, Severity::Error, message);
                Failure::new(SourceMap::default(), vec![diagnostic]).into()
            }
        }
    }
}

/// What a question found.
pub struct Found {
    pub payload: Value,
    pub partial: bool,
    /// The first of the errors that leave it incomplete, as JSON.
    pub errors: Vec<Value>,
    pub omitted: usize,
    /// The whole result, for a caller that reads no envelope.
    pub bare: Option<Value>,
}

impl From<Value> for Found {
    fn from(payload: Value) -> Self {
        Self {
            payload,
            partial: false,
            errors: Vec::new(),
            omitted: 0,
            bare: None,
        }
    }
}

pub struct Question<'a> {
    pub session: &'a mut Session,
    pub paths: &'a Paths,
    pub cancelled: &'a AtomicBool,
    /// The analyses the answer is computed from.
    pub read: Vec<Arc<Snapshot>>,
}

impl Question<'_> {
    pub fn snapshot(&mut self, path: &Path) -> Result<Arc<Snapshot>, Refusal> {
        let snapshot = self.session.snapshot(path, self.cancelled)?;
        if !self.read.iter().any(|read| Arc::ptr_eq(read, &snapshot)) {
            self.read.push(Arc::clone(&snapshot));
        }
        Ok(snapshot)
    }

    /// The language server's reply about `target`; one it refuses is an
    /// invalid question.
    pub fn ask(&mut self, target: &Target, method: &str, params: Value) -> Result<Value, Refusal> {
        let reply = (self.session).request(&target.snapshot, &target.path, method, params)?;
        reply.map_err(|(_, message)| invalid(message).into())
    }

    /// Where a URI and an LSP range point.
    pub fn place(&self, uri: &Value, range: &Value) -> Option<Place> {
        let path = protocol::path_of(uri.as_str()?)?;
        let text = self.session.text(&path)?;
        let at = |end: &str| protocol::offset(&text, &range[end]);
        let range = (at("start"), at("end"));
        Some(context::place(&self.paths.shown(&path), &text, range))
    }

    /// `payload` about `target`, partial when errors reach its module.
    pub fn about(&self, target: &Target, payload: Value) -> Found {
        let snapshot = &target.snapshot;
        let ide = Ide {
            analysis: &snapshot.analysis,
            sources: &snapshot.sources,
        };
        let module = (snapshot.analysis.by_file(target.file))
            .filter(|_| snapshot.analysis.diagnostics.iter().any(is_error));
        let errors = module.map_or_else(Vec::new, |m| ide.errors_behind(&Graph::of(&ide), m));
        self.found(
            payload,
            errors.into_iter().map(|d| (&**snapshot, d)).collect(),
        )
    }

    /// `payload` about whole projects, partial when any has an error.
    pub fn across(&self, snapshots: &[Arc<Snapshot>], payload: Value) -> Found {
        let errors = (snapshots.iter())
            .flat_map(|snapshot| {
                let reported = self.session.reported(snapshot).into_iter();
                reported.map(|d| (&**snapshot, d))
            })
            .filter(|(_, d)| is_error(d))
            .collect();
        self.found(payload, errors)
    }

    fn found(&self, payload: Value, mut errors: Vec<(&Snapshot, &Diagnostic)>) -> Found {
        let omitted = limit(&mut errors, REASONS);
        Found {
            payload,
            partial: !errors.is_empty(),
            errors: (errors.into_iter())
                .map(|(snapshot, d)| self.event(snapshot, d))
                .collect(),
            omitted,
            bare: None,
        }
    }

    /// `diagnostic` as `--diagnostics json` prints it, with the line and
    /// column of every range.
    pub fn event(&self, snapshot: &Snapshot, diagnostic: &Diagnostic) -> Value {
        let mut event: Value =
            renderers::json_events(&snapshot.sources, slice::from_ref(diagnostic))
                .map(|event| json!(event))
                .collect();
        self.position(snapshot, &mut event);
        event[0].take()
    }

    /// Shows each path from the working directory and says where on its line
    /// each range starts, in the text `snapshot` read.
    pub fn position(&self, snapshot: &Snapshot, value: &mut Value) {
        match value {
            Value::Array(items) => {
                for item in items {
                    self.position(snapshot, item);
                }
            }
            Value::Object(fields) => {
                let path = fields.get("path").and_then(Value::as_str);
                if let Some(path) = path.map(PathBuf::from) {
                    let start = (fields.get("range"))
                        .and_then(|range| u32::try_from(range["start"].as_u64()?).ok());
                    let read = (snapshot.sources.files()).find(|s| Path::new(&s.path) == path);
                    if let (Some(start), Some(source)) = (start, read) {
                        let place = context::place("", &source.text, (start, start));
                        fields.insert("line".to_owned(), place.line.into());
                        fields.insert("column".to_owned(), place.column.into());
                    }
                    fields.insert("path".to_owned(), self.paths.shown(&path).into());
                }
                (fields.values_mut()).for_each(|field| self.position(snapshot, field));
            }
            _ => {}
        }
    }

    /// The result of the call of the tool `command`; `None` for a cancelled
    /// one, which gets no reply.
    pub fn result(&self, command: &str, found: Result<Found, Refusal>) -> Option<Value> {
        let mut omitted_diagnostics = 0;
        let (outcome, payload, diagnostics) = match found {
            Ok(Found {
                bare: Some(result), ..
            }) => return Some(result),
            Ok(found) => {
                omitted_diagnostics = found.omitted;
                let outcome = if found.partial {
                    Outcome::Partial
                } else {
                    Outcome::Success
                };
                (outcome, Some(found.payload), found.errors)
            }
            Err(Refusal::Cancelled) => return None,
            Err(Refusal::Failed { failure, places }) => {
                let missed = matches!(failure.outcome, Outcome::Missing | Outcome::Ambiguous);
                let payload =
                    missed.then(|| json!({ "candidates": failure.candidates, "places": places }));
                let events = renderers::json_events(&failure.sources, &failure.diagnostics);
                let mut events: Vec<Value> = events.map(|event| json!(event)).collect();
                if failure.outcome == Outcome::Missing {
                    // a file that does not parse hides what it declares
                    let found = self.across(&self.read, Value::Null);
                    omitted_diagnostics = found.omitted;
                    events.extend(found.errors);
                }
                (failure.outcome, payload, events)
            }
        };
        let envelope = Envelope {
            schema_version: SCHEMA_VERSION,
            command: Some(command),
            outcome,
            live: Some(Live {
                revision: (!self.read.is_empty()).then(|| session::revision(&self.read)),
                omitted_diagnostics,
            }),
            payload,
            diagnostics,
        };
        let answered = matches!(outcome, Outcome::Success | Outcome::Partial);
        Some(content(&envelope, !answered))
    }
}

/// The result of a tool call that answers `value`.
pub fn content(value: &impl Serialize, is_error: bool) -> Value {
    // clients that do not read `structuredContent` get the same object
    let text = serde_json::to_string(value).expect("an answer serializes");
    json!({
        "content": [{ "type": "text", "text": text }],
        "structuredContent": value,
        "isError": is_error,
    })
}

/// The list `name` of a payload and how many items it leaves out.
pub fn listed<T: Serialize>(name: &str, items: &[T], omitted: usize) -> Value {
    json!({ name: items, format!("omitted-{name}"): omitted })
}

/// Keeps the first `limit` of `items`; how many that leaves out.
pub fn limit<T>(items: &mut Vec<T>, limit: usize) -> usize {
    let omitted = items.len().saturating_sub(limit);
    items.truncate(limit);
    omitted
}

/// Whether `d` can keep the checker from knowing what the program means: a
/// longer form than the project's policy asks for does not.
fn is_error(d: &Diagnostic) -> bool {
    d.severity == Severity::Error && !canonical::CODES.contains(&d.code)
}
