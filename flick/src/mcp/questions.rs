//! What each tool answers: a request or two to the language server and the
//! payload its reply becomes.

use std::cmp::Reverse;
use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::sync::Arc;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ide::context::{self, Place};
use flick_core::project::CONFIG_FILE;
use flick_core::types::written;
use serde::Serialize;
use serde_json::{Value, json};

use super::answer::{Found, Question, Refusal, limit, listed};
use super::target::{Target, invalid};
use super::tools::{Arguments, BUFFER};
use crate::commands::agent::missing;
use crate::lsp::session;
use crate::lsp::{Snapshot, canonical, protocol};

/// The longest list without `limit`, as in `flick agent context`.
pub const LIMIT: usize = 40;

/// A declaration in a list.
#[derive(Serialize)]
struct Listed {
    module: Option<String>,
    name: Value,
    kind: &'static str,
    place: Option<Place>,
}

#[derive(Serialize)]
struct Edit {
    #[serde(flatten)]
    place: Place,
    replacement: Value,
}

impl Question<'_> {
    /// The reply to a request at `target`; one with nothing is a missing
    /// target.
    fn at(&mut self, target: &Target, method: &str) -> Result<Value, Refusal> {
        let position = protocol::position(target.text(), target.at);
        let reply = self.ask(target, method, json!({ "position": position }))?;
        if reply.is_null() || reply.as_array().is_some_and(Vec::is_empty) {
            return Err(self.nothing(target));
        }
        Ok(reply)
    }

    pub fn nothing(&self, target: &Target) -> Refusal {
        let path = self.paths.shown(&target.path);
        let at = context::place(&path, target.text(), (target.at, target.at));
        let message = format!(
            "nothing to answer about at {path}:{}:{}",
            at.line, at.column
        );
        missing(codes::P018, message).into()
    }

    pub fn hover(&mut self, asked: &Arguments) -> Result<Found, Refusal> {
        let target = self.target(asked)?;
        let reply = self.at(&target, "textDocument/hover")?;
        let uri = protocol::uri_of(&target.path).into();
        let payload = json!({
            "markdown": reply["contents"]["value"],
            "place": self.place(&uri, &reply["range"]),
        });
        Ok(self.about(&target, payload))
    }

    pub fn signature(&mut self, asked: &Arguments) -> Result<Found, Refusal> {
        let target = self.target(asked)?;
        let payload = match self.at(&target, "textDocument/signatureHelp") {
            Ok(help) => {
                let signature = &help["signatures"][0];
                let label = signature["label"].as_str().unwrap_or_default();
                let parameters = signature["parameters"].as_array().into_iter().flatten();
                json!({
                    "signature": label,
                    "parameters": parameters.map(|p| slice(label, &p["label"])).collect::<Vec<_>>(),
                    "active-parameter": help["activeParameter"],
                })
            }
            Err(Refusal::Cancelled) => return Err(Refusal::Cancelled),
            // no call is at the position: the name there, as its hover
            // starts with its signature
            Err(_) => {
                let hover = self.at(&target, "textDocument/hover")?;
                let signature = (hover["contents"]["value"].as_str())
                    .and_then(|text| text.strip_prefix("```flick\n")?.split_once("\n```"));
                let Some((signature, _)) = signature else {
                    return Err(self.nothing(&target));
                };
                json!({ "signature": signature, "parameters": [], "active-parameter": null })
            }
        };
        Ok(self.about(&target, payload))
    }

    pub fn definition(&mut self, asked: &Arguments) -> Result<Found, Refusal> {
        let target = self.target(asked)?;
        let reply = self.at(&target, "textDocument/definition")?;
        let modules = modules(&self.read);
        // a field of several record types has a definition in each
        let found = reply.as_array().cloned().unwrap_or_else(|| vec![reply]);
        let definitions: Vec<Value> = (found.iter())
            .map(|location| {
                let uri = &location["uri"];
                let path = uri.as_str().and_then(protocol::path_of).unwrap_or_default();
                match session::builtin(&path) {
                    // its source is in the compiler
                    Some(module) => json!({ "module": module, "place": null }),
                    None => json!({
                        "module": uri.as_str().and_then(|uri| modules.get(uri)).map(|m| &m.name),
                        "place": self.place(uri, &location["range"]),
                    }),
                }
            })
            .collect();
        Ok(self.about(&target, json!({ "definitions": definitions })))
    }

    pub fn references(&mut self, asked: &Arguments) -> Result<Found, Refusal> {
        let target = self.target(asked)?;
        // the other members of the workspace use it too
        let projects = match self.projects() {
            Err(Refusal::Failed { .. }) => vec![Arc::clone(&target.snapshot)],
            projects => projects?,
        };
        let reply = self.at(&target, "textDocument/references")?;
        let mut found = reply.as_array().cloned().unwrap_or_default();
        found.sort_by_cached_key(|location| {
            let start = &location["range"]["start"];
            let uri = location["uri"].as_str().unwrap_or_default().to_owned();
            (uri, start["line"].as_u64(), start["character"].as_u64())
        });
        let omitted = limit(&mut found, asked.limit.unwrap_or(LIMIT));
        let places: Vec<Option<Place>> = (found.iter())
            .map(|location| self.place(&location["uri"], &location["range"]))
            .collect();
        Ok(self.across(&projects, listed("references", &places, omitted)))
    }

    pub fn symbols(&mut self, asked: &Arguments) -> Result<Found, Refusal> {
        let (projects, mut found) = match (&asked.path, &asked.query) {
            (Some(_), Some(_)) => {
                return Err(invalid("give `path` or `query`, not both".to_owned()).into());
            }
            (Some(path), None) => {
                let target = self.module(path)?;
                let reply = self.ask(&target, "textDocument/documentSymbol", json!({}))?;
                let uri = protocol::uri_of(&target.path);
                let mut found = Vec::new();
                flatten(&uri, &reply, &mut found);
                (vec![Arc::clone(&target.snapshot)], found)
            }
            (None, query) => {
                let projects = self.projects()?;
                let query = query.as_deref().unwrap_or_default();
                let found = session::symbols(&projects, query);
                (projects, found)
            }
        };
        let modules = modules(&self.read);
        let module = |symbol: &Value| modules.get(symbol["location"]["uri"].as_str()?);
        if asked.path.is_none() {
            // not those of dependencies, nor of a link that leads out
            found.retain(|symbol| {
                module(symbol).is_some_and(|m| m.own && m.path.starts_with(&self.paths.root))
            });
        }
        let omitted = limit(&mut found, asked.limit.unwrap_or(LIMIT));
        let symbols: Vec<Listed> = (found.iter())
            .map(|symbol| Listed {
                module: module(symbol).map(|m| m.name.clone()),
                name: symbol["name"].clone(),
                kind: kind(&symbol["kind"]),
                place: self.place(&symbol["location"]["uri"], &symbol["location"]["range"]),
            })
            .collect();
        Ok(self.across(&projects, listed("symbols", &symbols, omitted)))
    }

    pub fn diagnostics(&mut self, asked: &Arguments) -> Result<Found, Refusal> {
        let (projects, only) = match &asked.path {
            Some(path) => {
                let full = self.paths.resolve(path)?;
                if !self.session.is_open(&full) && !full.is_file() {
                    let message = format!("no file `{path}`");
                    return Err(missing(codes::P001, message).into());
                }
                // the manifest of a workspace may be no project of its own
                let read = if full == self.paths.root.join(CONFIG_FILE) {
                    self.projects()?
                } else {
                    let snapshot = self.snapshot(&full)?;
                    if !snapshot.reads(&full) {
                        // no diagnostics would say it was checked
                        let message = format!("`{path}` is not part of a checked project");
                        return Err(missing(codes::P018, message).into());
                    }
                    vec![snapshot]
                };
                (read, Some(full))
            }
            None => (self.projects()?, None),
        };
        let mut seen = HashSet::new();
        let mut found: Vec<(&Arc<Snapshot>, &Diagnostic)> = (projects.iter())
            .flat_map(|snapshot| {
                let reported = match &only {
                    Some(_) => snapshot.analysis.diagnostics.iter().collect(),
                    None => self.session.reported(snapshot),
                };
                reported.into_iter().map(move |d| (snapshot, d))
            })
            .filter(|(snapshot, d)| {
                let path = d
                    .span
                    .map(|s| canonical(snapshot.sources.get(s.file).path.as_ref()));
                let asked = only.is_none() || path == only;
                // the members of a workspace share its manifest
                let place = (path, d.span.map(|s| (s.start, s.end)));
                asked && seen.insert((place, d.code.to_string(), d.message.as_str()))
            })
            .collect();
        found.sort_by_key(|(_, d)| Reverse(d.severity == Severity::Error));
        let omitted = limit(&mut found, asked.limit.unwrap_or(LIMIT));
        let events: Vec<Value> = (found.into_iter())
            .map(|(snapshot, d)| self.event(snapshot, d))
            .collect();
        Ok(listed("diagnostics", &events, omitted).into())
    }

    pub fn code_actions(&mut self, asked: &Arguments) -> Result<Found, Refusal> {
        let target = self.target(asked)?;
        let end = match (asked.end_line, asked.end_column) {
            (None, None) => target.at,
            (Some(line), Some(column)) => self.offset(&target, line, column)?,
            _ => {
                let message = "a range ends at `end-line` and `end-column`".to_owned();
                return Err(invalid(message).into());
            }
        };
        let params = json!({
            "range": protocol::range(target.text(), target.at, end),
            // automatic: one the user asks for may run a tool of the host
            "context": { "diagnostics": [], "triggerKind": 2 },
        });
        let reply = self.ask(&target, "textDocument/codeAction", params)?;
        let mut found = reply.as_array().cloned().unwrap_or_default();
        found.retain(|action| action["disabled"].is_null());
        let omitted = limit(&mut found, asked.limit.unwrap_or(LIMIT));
        let actions: Vec<Value> = (found.iter())
            .map(|action| {
                json!({
                    "title": action["title"],
                    "kind": action["kind"],
                    "safe": action["isPreferred"] == true,
                    "edits": self.edits(&action["edit"]),
                })
            })
            .collect();
        Ok(self.about(&target, listed("actions", &actions, omitted)))
    }

    /// The edits of an LSP workspace edit, in either of its forms.
    fn edits(&self, edit: &Value) -> Vec<Edit> {
        let changes = (edit["changes"].as_object().into_iter().flatten())
            .map(|(uri, edits)| (json!(uri), edits));
        let documents = (edit["documentChanges"].as_array().into_iter().flatten())
            .map(|document| (document["textDocument"]["uri"].clone(), &document["edits"]));
        changes
            .chain(documents)
            .flat_map(|(uri, edits)| {
                let edits = edits.as_array().into_iter().flatten();
                edits.map(move |edit| (uri.clone(), edit))
            })
            .filter_map(|(uri, edit)| {
                Some(Edit {
                    place: self.place(&uri, &edit["range"])?,
                    replacement: edit["newText"].clone(),
                })
            })
            .collect()
    }

    pub fn buffer(&mut self, asked: &Arguments) -> Result<Found, Refusal> {
        let Some(path) = &asked.path else {
            return Err(invalid(format!("`{BUFFER}` needs a `path`")).into());
        };
        let full = self.paths.resolve(path)?;
        if full.is_dir() {
            return Err(invalid(format!("`{path}` is a directory")).into());
        }
        if asked.text.is_some() || self.session.is_open(&full) {
            self.session.buffer(&full, asked.text.as_deref());
        }
        // the file itself may not exist, and its project may be none
        let manifest = self.session.manifest_of(&full);
        if manifest != full || self.session.is_open(&full) || full.is_file() {
            self.snapshot(&manifest)?;
        }
        let open = asked.text.is_some();
        Ok(json!({ "path": self.paths.shown(&full), "open": open }).into())
    }
}

struct Module {
    name: String,
    path: PathBuf,
    /// Of a project of the root rather than of a dependency.
    own: bool,
}

/// The modules of `snapshots` by the URI of their file.
fn modules(snapshots: &[Arc<Snapshot>]) -> HashMap<String, Module> {
    let mut found: HashMap<String, Module> = HashMap::new();
    let modules = snapshots.iter().flat_map(|s| &s.analysis.modules);
    for m in modules.filter(|m| !m.inline) {
        let own = m.package.is_none();
        (found.entry(protocol::uri_of(&m.path)))
            // a member that compiles another one has it as a dependency
            .and_modify(|module| module.own |= own)
            .or_insert_with(|| Module {
                name: written(&m.name).into_owned(),
                path: canonical(&m.path),
                own,
            });
    }
    found
}

/// The symbols of a document and their members, as `workspace/symbol` lists
/// them.
fn flatten(uri: &str, symbols: &Value, out: &mut Vec<Value>) {
    for symbol in symbols.as_array().into_iter().flatten() {
        out.push(json!({
            "name": symbol["name"],
            "kind": symbol["kind"],
            "location": { "uri": uri, "range": symbol["selectionRange"] },
        }));
        flatten(uri, &symbol["children"], out);
    }
}

/// An LSP `SymbolKind` in the words of `flick agent --json`.
fn kind(kind: &Value) -> &'static str {
    match kind.as_u64() {
        Some(5 | 10 | 11) => "type",
        Some(6) => "method",
        Some(22) => "constructor",
        _ => "value",
    }
}

/// The part of `label` between two UTF-16 offsets.
fn slice(label: &str, range: &Value) -> String {
    let at = |i: usize| range[i].as_u64().and_then(|n| usize::try_from(n).ok());
    let units: Vec<u16> = label.encode_utf16().collect();
    let part = at(0)
        .zip(at(1))
        .and_then(|(start, end)| units.get(start..end));
    String::from_utf16_lossy(part.unwrap_or_default())
}
