//! Unified session phrase log, plain-data `WireValue` snapshots, and 3-step
//! recovery policy (`#1016`) shared across `:backend <name>`, `:restart`,
//! automatic crash recovery, Ctrl-C grace-period restart, and worker panics.
//!
//! Recovery policy (identical for every switch, restart, or crash):
//! 1. Imports, declarations, `:handle`, and `:provide` replay.
//! 2. Serializable plain-data `let!` bindings restore as pure `let` literals
//!    without re-running effects.
//! 3. Non-data `let!` bindings (closures, refs, tasks, host resources) are
//!    marked lost by name in the type environment (keeping `:t` and completion)
//!    with an actionable `:rerun <N>` hint.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_backend::session::protocol::WireValue;
use flick_core::iface::Namespace;
use flick_core::repl::{
    PrintableValue, SessionPhraseKind, TypePrintContext, split_redef_migration,
};
use flick_core::resolve::declarations;
use flick_core::source::FileId;
use flick_core::syntax::kind::SyntaxKind;
use flick_core::syntax::lexer::lex;
use flick_core::syntax::parse;

use super::compare::PreambleStep;
use super::compare::history::LetBangBinder;
use super::compare::literal::let_declaration_for_binder;
use super::engine::{EngineResponse, ReplEngine};

/// One `let!` binder cached at commit time for zero-effect restoration.
#[derive(Debug, Clone)]
pub struct CachedLetBangBinder {
    pub name: String,
    pub display_type: String,
    /// Plain-data [`WireValue`] snapshot when the value is serializable data.
    pub wire_value: Option<WireValue>,
    /// Pre-rendered pure `let` declaration (`Ok`) or human-readable non-data reason (`Err`).
    pub literal_decl: Result<String, String>,
}

/// Metadata captured when a phrase commits on any [`ReplEngine`].
#[derive(Debug, Clone)]
pub struct CommittedPhrase {
    pub kind: SessionPhraseKind,
    pub source: String,
    pub let_bang_binders: Vec<CachedLetBangBinder>,
}

/// One numbered entry in the host's canonical session phrase log.
#[derive(Debug, Clone)]
pub struct SessionLogEntry {
    /// Stable 1-based phrase number matching `<repl:N>` and `:rerun <N>`.
    pub id: usize,
    pub kind: SessionPhraseKind,
    pub source: String,
    pub let_bang_binders: Vec<CachedLetBangBinder>,
}

/// Canonical host-side session phrase log preserved across backend switches,
/// `:restart`, and crash recovery.
#[derive(Debug, Default, Clone)]
pub struct SessionLog {
    next_id: usize,
    entries: Vec<SessionLogEntry>,
}

impl SessionLog {
    /// Appends a committed phrase and returns its stable 1-based phrase number.
    pub fn record(&mut self, phrase: CommittedPhrase) -> usize {
        self.next_id += 1;
        let id = self.next_id;
        self.entries.push(SessionLogEntry {
            id,
            kind: phrase.kind,
            source: phrase.source,
            let_bang_binders: phrase.let_bang_binders,
        });
        id
    }

    /// Looks up a committed phrase by its 1-based phrase number.
    #[must_use]
    pub fn get(&self, id: usize) -> Option<&SessionLogEntry> {
        self.entries.iter().find(|entry| entry.id == id)
    }

    /// All recorded phrases in chronological order.
    #[must_use]
    pub fn entries(&self) -> &[SessionLogEntry] {
        &self.entries
    }

    /// Returns `true` when no phrases have been committed yet.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Reconstructs a [`SessionLog`] from pre-numbered entries (such as a
    /// loaded VM image snapshot), advancing `next_id` past the highest ID.
    #[must_use]
    pub fn from_entries(entries: Vec<SessionLogEntry>) -> Self {
        let next_id = entries.iter().map(|entry| entry.id).max().unwrap_or(0);
        Self { next_id, entries }
    }
}

/// Summary of applying the 3-step restore policy to a fresh engine.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RestoreReport {
    /// Number of replayed imports, declarations, `:handle` handlers, and `:provide` layers.
    pub declarations: usize,
    /// Number of plain-data `let!` bindings restored as pure literals.
    pub values: usize,
    /// Active non-data `let!` binding names marked lost in the restored session.
    pub lost: Vec<String>,
    /// Non-fatal warnings for phrases that could not be replayed on the target backend.
    pub warnings: Vec<String>,
}

impl RestoreReport {
    /// Formats a single-line status summary combining `prefix` (such as
    /// `"switched backend to js (live)"` or `"restarted vm"`) with restore counts
    /// and lost binding names.
    #[must_use]
    pub fn format_summary(&self, prefix: &str) -> String {
        if self.declarations == 0 && self.values == 0 && self.lost.is_empty() {
            return prefix.to_owned();
        }
        let decl_word = if self.declarations == 1 {
            "declaration"
        } else {
            "declarations"
        };
        let val_word = if self.values == 1 { "value" } else { "values" };
        let mut out = format!(
            "{prefix}; restored {} {decl_word}, {} {val_word}",
            self.declarations, self.values
        );
        if !self.lost.is_empty() {
            out.push_str("; lost: ");
            out.push_str(&self.lost.join(", "));
        }
        out
    }
}

/// Builds [`CachedLetBangBinder`] entries from evaluated `let!` binders using
/// the phrase's [`TypePrintContext`] so plain-data values can be restored as
/// pure Flick literals without re-executing effects.
#[must_use]
pub fn build_cached_binders(
    binders: &[LetBangBinder],
    type_ctx: &TypePrintContext,
) -> Vec<CachedLetBangBinder> {
    binders
        .iter()
        .map(|binder| {
            let (wire_value, literal_decl) = match &binder.value {
                Some(val) => match let_declaration_for_binder(
                    &binder.name,
                    val,
                    binder.ty.as_ref(),
                    type_ctx,
                ) {
                    Ok(decl) => (Some(printable_to_wire_value(val)), Ok(decl)),
                    Err(reason) => (None, Err(reason.to_owned())),
                },
                None => (None, Err("non-serializable value".to_owned())),
            };
            CachedLetBangBinder {
                name: binder.name.clone(),
                display_type: binder.display_type.clone(),
                wire_value,
                literal_decl,
            }
        })
        .collect()
}

/// Replays `log` onto a freshly started `engine` using the unified 3-step policy:
/// 1. Imports, declarations, `:handle`, and `:provide` replay.
/// 2. Serializable plain-data `let!` bindings restore as pure `let` literals.
/// 3. Non-data `let!` bindings stay in the type environment marked lost with
///    `:rerun <N>` hints, and expressions are never replayed.
pub fn restore_session(engine: &mut dyn ReplEngine, log: &SessionLog) -> RestoreReport {
    let mut report = RestoreReport::default();
    if log.is_empty() {
        return report;
    }
    let no_int = Arc::new(AtomicBool::new(false));

    let owned_entries;
    let entries: &[SessionLogEntry] = if !engine.supports_redef()
        && log
            .entries()
            .iter()
            .any(|e| e.kind == SessionPhraseKind::Redef)
    {
        owned_entries = flatten_redef_log(log.entries());
        &owned_entries
    } else {
        log.entries()
    };

    for entry in entries {
        match entry.kind {
            SessionPhraseKind::Import | SessionPhraseKind::Declaration => {
                match engine.replay_declaration(entry.id, &entry.source) {
                    Ok(true) => report.declarations += 1,
                    Ok(false) => {
                        // Tainted by an earlier lost binding: type-checked for `:t`/completion
                        // without executing on the runtime.
                    }
                    Err(err) => report
                        .warnings
                        .push(format!("phrase {} skipped during restore: {err}", entry.id)),
                }
            }
            SessionPhraseKind::Redef => match engine.redef(&entry.source) {
                EngineResponse::Output { .. } => report.declarations += 1,
                other => report.warnings.push(format!(
                    "phrase {} (`:redef`) skipped during restore: {}",
                    entry.id,
                    response_summary(&other)
                )),
            },
            SessionPhraseKind::Handle => match engine.handle(&entry.source, Arc::clone(&no_int)) {
                EngineResponse::Output { .. } => report.declarations += 1,
                other => report.warnings.push(format!(
                    "phrase {} (`:handle`) skipped during restore: {}",
                    entry.id,
                    response_summary(&other)
                )),
            },
            SessionPhraseKind::Provide => {
                match engine.provide(&entry.source, Arc::clone(&no_int)) {
                    EngineResponse::Output { .. } => report.declarations += 1,
                    other => report.warnings.push(format!(
                        "phrase {} (`:provide`) skipped during restore: {}",
                        entry.id,
                        response_summary(&other)
                    )),
                }
            }
            SessionPhraseKind::LetBang => {
                if entry.let_bang_binders.is_empty() {
                    // Side-effect-only `let! () = ...`: never re-run and nothing to bind.
                    continue;
                }
                let mut lost_reasons = BTreeMap::new();
                for binder in &entry.let_bang_binders {
                    if let Err(reason) = &binder.literal_decl {
                        lost_reasons.insert(binder.name.clone(), reason.clone());
                    }
                }
                if !lost_reasons.is_empty()
                    && let Err(err) =
                        engine.restore_lost_let_bang(entry.id, &entry.source, &lost_reasons)
                {
                    report.warnings.push(format!(
                        "phrase {} lost-binding type registration failed: {err}",
                        entry.id
                    ));
                }
                for binder in &entry.let_bang_binders {
                    if binder.wire_value.is_some()
                        && let Ok(decl) = &binder.literal_decl
                    {
                        match engine.eval(decl, Arc::clone(&no_int)) {
                            EngineResponse::Output { .. } => report.values += 1,
                            other => report.warnings.push(format!(
                                "value `{}` ({}) from phrase {} could not be restored: {}",
                                binder.name,
                                binder.display_type,
                                entry.id,
                                response_summary(&other)
                            )),
                        }
                    }
                }
            }
            SessionPhraseKind::Expression => {}
        }
    }

    report.lost = engine.lost_binding_names();
    report
}

fn response_summary(resp: &EngineResponse) -> String {
    match resp {
        EngineResponse::Output { .. } => "ok".to_owned(),
        EngineResponse::TypedError { message, .. } | EngineResponse::Error { message, .. } => {
            message.clone()
        }
        EngineResponse::UnhandledEffect { hint, .. } => hint.clone(),
        EngineResponse::Interrupted { .. } => "interrupted".to_owned(),
    }
}

/// Converts a protocol [`WireValue`] into `flick_core::repl::PrintableValue`
/// so all backends share identical REPL value formatting (`#1005`).
pub fn wire_value_to_printable(value: WireValue) -> PrintableValue {
    match value {
        WireValue::Unit => PrintableValue::Unit,
        WireValue::Bool { value } => PrintableValue::Bool(value),
        WireValue::Number { text } => PrintableValue::Number(text),
        WireValue::String { value } => PrintableValue::String(value),
        WireValue::List { items, truncated } => PrintableValue::List {
            items: items.into_iter().map(wire_value_to_printable).collect(),
            truncated,
        },
        WireValue::Tuple { items } => {
            PrintableValue::Tuple(items.into_iter().map(wire_value_to_printable).collect())
        }
        WireValue::Record { fields, truncated } => PrintableValue::Record {
            fields: fields
                .into_iter()
                .map(|(k, v)| (k, wire_value_to_printable(v)))
                .collect(),
            truncated,
        },
        WireValue::Constructor { name, fields } => PrintableValue::Constructor {
            name,
            fields: fields.into_iter().map(wire_value_to_printable).collect(),
        },
        WireValue::Function => PrintableValue::Function,
        WireValue::Task => PrintableValue::Task,
        WireValue::Ref { inner } => PrintableValue::Ref(Box::new(wire_value_to_printable(*inner))),
        WireValue::Opaque { type_name } => PrintableValue::Opaque(type_name),
        WireValue::Shown { text } => PrintableValue::Shown(text),
        WireValue::Cycle => PrintableValue::Cycle,
        WireValue::Ellipsis => PrintableValue::Ellipsis,
    }
}

/// Converts a [`PrintableValue`] into the `#1012` typed transport [`WireValue`].
#[must_use]
pub fn printable_to_wire_value(value: &PrintableValue) -> WireValue {
    match value {
        PrintableValue::Unit => WireValue::Unit,
        PrintableValue::Bool(value) => WireValue::Bool { value: *value },
        PrintableValue::Number(text) => WireValue::Number { text: text.clone() },
        PrintableValue::String(value) => WireValue::String {
            value: value.clone(),
        },
        PrintableValue::List { items, truncated } => WireValue::List {
            items: items.iter().map(printable_to_wire_value).collect(),
            truncated: *truncated,
        },
        PrintableValue::Tuple(items) => WireValue::Tuple {
            items: items.iter().map(printable_to_wire_value).collect(),
        },
        PrintableValue::Record { fields, truncated } => WireValue::Record {
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), printable_to_wire_value(v)))
                .collect(),
            truncated: *truncated,
        },
        PrintableValue::Constructor { name, fields } => WireValue::Constructor {
            name: name.clone(),
            fields: fields.iter().map(printable_to_wire_value).collect(),
        },
        PrintableValue::Function => WireValue::Function,
        PrintableValue::Task => WireValue::Task,
        PrintableValue::Ref(inner) => WireValue::Ref {
            inner: Box::new(printable_to_wire_value(inner)),
        },
        PrintableValue::Opaque(type_name) => WireValue::Opaque {
            type_name: type_name.clone(),
        },
        PrintableValue::Shown(text) => WireValue::Shown { text: text.clone() },
        PrintableValue::Cycle => WireValue::Cycle,
        PrintableValue::Ellipsis => WireValue::Ellipsis,
    }
}

#[derive(Debug, Clone)]
enum FlattenedSlot<T> {
    Decl {
        defined: BTreeSet<String>,
        refs: BTreeSet<String>,
        payload: T,
    },
    Other {
        defined: BTreeSet<String>,
        payload: T,
    },
}

fn extract_decl_def_and_refs(source: &str) -> (BTreeSet<String>, BTreeSet<String>) {
    let file = FileId::new(0);
    let parsed = parse(source, file);
    let defined: BTreeSet<String> = declarations(&parsed.tree, source, file)
        .into_iter()
        .filter(|d| matches!(d.namespace, Namespace::Value | Namespace::Type))
        .map(|d| d.name)
        .collect();
    let (tokens, _) = lex(source, file);
    let mut refs: BTreeSet<String> = tokens
        .into_iter()
        .filter(|t| matches!(t.kind, SyntaxKind::Ident | SyntaxKind::Con))
        .map(|t| source[t.start as usize..t.end as usize].to_owned())
        .collect();
    for name in &defined {
        refs.remove(name);
    }
    (defined, refs)
}

fn apply_redef_slot<T: Clone>(
    out: &mut Vec<FlattenedSlot<T>>,
    raw_source: &str,
    make_decl: impl FnOnce(String) -> T,
    replace_source: impl FnOnce(&mut T, String),
) {
    let decl_src = split_redef_migration(raw_source).0.trim();
    let (redef_defined, redef_refs) = extract_decl_def_and_refs(decl_src);

    let prior_pos = if redef_defined.is_empty() {
        None
    } else {
        out.iter().rposition(|slot| match slot {
            FlattenedSlot::Decl { defined, .. } => defined == &redef_defined,
            FlattenedSlot::Other { .. } => false,
        })
    };

    let can_replace_in_place = prior_pos.is_some_and(|pos| {
        !out[(pos + 1)..].iter().any(|slot| {
            let defs = match slot {
                FlattenedSlot::Decl { defined, .. } | FlattenedSlot::Other { defined, .. } => {
                    defined
                }
            };
            defs.iter().any(|name| redef_refs.contains(name))
        })
    });

    if let Some(pos) = prior_pos
        && can_replace_in_place
    {
        if let FlattenedSlot::Decl { refs, payload, .. } = &mut out[pos] {
            replace_source(payload, decl_src.to_owned());
            *refs = redef_refs;
        }
        return;
    }

    let start_scan = prior_pos.map_or(0, |p| p + 1);
    let mut latest_definer: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, slot) in out.iter().enumerate() {
        let defs = match slot {
            FlattenedSlot::Decl { defined, .. } | FlattenedSlot::Other { defined, .. } => defined,
        };
        for name in defs {
            latest_definer.insert(name.clone(), idx);
        }
    }

    let mut dirty = redef_defined.clone();
    let mut to_reemit: Vec<FlattenedSlot<T>> = Vec::new();
    for (idx, slot) in out.iter().enumerate().skip(start_scan) {
        if let FlattenedSlot::Decl { defined, refs, .. } = slot {
            let is_live = defined
                .iter()
                .any(|name| latest_definer.get(name).copied() == Some(idx));
            if is_live && refs.iter().any(|r| dirty.contains(r)) {
                to_reemit.push(slot.clone());
                dirty.extend(defined.iter().cloned());
            }
        }
    }

    out.push(FlattenedSlot::Decl {
        defined: redef_defined,
        refs: redef_refs,
        payload: make_decl(decl_src.to_owned()),
    });
    out.extend(to_reemit);
}

/// Resolves `SessionPhraseKind::Redef` entries into shadow-replayable
/// `Declaration` entries for backends that do not natively support `:redef`.
fn flatten_redef_log(entries: &[SessionLogEntry]) -> Vec<SessionLogEntry> {
    let mut out: Vec<FlattenedSlot<SessionLogEntry>> = Vec::with_capacity(entries.len());
    for entry in entries {
        match entry.kind {
            SessionPhraseKind::Declaration => {
                let (defined, refs) = extract_decl_def_and_refs(&entry.source);
                out.push(FlattenedSlot::Decl {
                    defined,
                    refs,
                    payload: entry.clone(),
                });
            }
            SessionPhraseKind::Redef => {
                let id = entry.id;
                apply_redef_slot(
                    &mut out,
                    &entry.source,
                    |source| SessionLogEntry {
                        id,
                        kind: SessionPhraseKind::Declaration,
                        source,
                        let_bang_binders: Vec::new(),
                    },
                    |slot_entry, new_src| slot_entry.source = new_src,
                );
            }
            SessionPhraseKind::LetBang => {
                let defined = entry
                    .let_bang_binders
                    .iter()
                    .map(|b| b.name.clone())
                    .collect();
                out.push(FlattenedSlot::Other {
                    defined,
                    payload: entry.clone(),
                });
            }
            SessionPhraseKind::Import
            | SessionPhraseKind::Handle
            | SessionPhraseKind::Provide
            | SessionPhraseKind::Expression => {
                out.push(FlattenedSlot::Other {
                    defined: BTreeSet::new(),
                    payload: entry.clone(),
                });
            }
        }
    }
    out.into_iter()
        .map(|slot| match slot {
            FlattenedSlot::Decl { payload, .. } | FlattenedSlot::Other { payload, .. } => payload,
        })
        .collect()
}

/// Resolves [`PreambleStep::Redef`] steps into shadow-replayable
/// [`PreambleStep::Decl`] steps for non-VM `:compare` backends.
#[must_use]
pub fn flatten_redef_preamble(steps: &[PreambleStep]) -> Vec<PreambleStep> {
    let mut out: Vec<FlattenedSlot<PreambleStep>> = Vec::with_capacity(steps.len());
    for step in steps {
        match step {
            PreambleStep::Decl(src) => {
                let (defined, refs) = extract_decl_def_and_refs(src);
                out.push(FlattenedSlot::Decl {
                    defined,
                    refs,
                    payload: step.clone(),
                });
            }
            PreambleStep::Redef(src) => {
                apply_redef_slot(
                    &mut out,
                    src,
                    PreambleStep::Decl,
                    |slot_step, new_src| *slot_step = PreambleStep::Decl(new_src),
                );
            }
            PreambleStep::Handle(_) | PreambleStep::Provide(_) => {
                out.push(FlattenedSlot::Other {
                    defined: BTreeSet::new(),
                    payload: step.clone(),
                });
            }
        }
    }
    out.into_iter()
        .map(|slot| match slot {
            FlattenedSlot::Decl { payload, .. } | FlattenedSlot::Other { payload, .. } => payload,
        })
        .collect()
}
