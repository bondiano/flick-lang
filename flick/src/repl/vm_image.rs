//! VM `:image save` / `:image load` and `:save` / `:edit` helpers for [`VmReplEngine`] (`#1022`).

use std::collections::BTreeMap;
use std::fs;
use std::io::Cursor;
use std::path::Path;

use flick_core::ir::memory::Name;
use flick_core::repl::{Session, SessionPhraseKind};
use flick_vm::sandbox::verify_image_bytes;
use flick_vm::session::VmSession;
use serde::{Deserialize, Serialize};

use super::compare::history::CompareHistory;
use super::engine::EngineResponse;
use super::vm_engine::VmReplEngine;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
enum SavedPhraseKind {
    Import,
    Declaration,
    LetBang,
    Expression,
    Handle,
    Provide,
}

impl From<SessionPhraseKind> for SavedPhraseKind {
    fn from(kind: SessionPhraseKind) -> Self {
        match kind {
            SessionPhraseKind::Import => Self::Import,
            SessionPhraseKind::Declaration => Self::Declaration,
            SessionPhraseKind::LetBang => Self::LetBang,
            SessionPhraseKind::Expression => Self::Expression,
            SessionPhraseKind::Handle => Self::Handle,
            SessionPhraseKind::Provide => Self::Provide,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct SavedReplPhrase {
    id: usize,
    module: String,
    kind: SavedPhraseKind,
    source: String,
    #[serde(default)]
    let_bang_binders: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct SavedLostInfo {
    phrase_id: usize,
    reason: String,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
struct ReplImageMeta {
    phrases: Vec<SavedReplPhrase>,
    lost_bindings: BTreeMap<String, SavedLostInfo>,
}

impl VmReplEngine {
    pub(super) fn vm_render_saved_module(&self, module_name: &str) -> Result<String, String> {
        self.session.render_saved_module(module_name)
    }

    pub(super) fn vm_phrase_source(&self, phrase_id: Option<usize>) -> Option<String> {
        match phrase_id {
            Some(id) => self.session.phrase_by_id(id).map(|p| p.source.clone()),
            None => self.session.phrase_log().last().map(|p| p.source.clone()),
        }
    }

    pub(super) fn vm_save_image(&mut self, path: &Path) -> EngineResponse {
        for iface in self.session.phrase_interfaces() {
            self.vm.register_module_interface(iface);
        }
        let (image, skipped_globals) = match self.vm.save_image_lossy(None) {
            Ok(pair) => pair,
            Err(err) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("failed to build VM image: {err}"),
                };
            }
        };

        let (meta, skipped_names) = build_repl_image_meta(&self.session, &skipped_globals);

        let mut meta_bytes = Vec::new();
        if let Err(err) = ciborium::into_writer(&meta, &mut meta_bytes) {
            return EngineResponse::Error {
                stdout: String::new(),
                message: format!("failed to encode REPL image metadata: {err}"),
            };
        }
        let image = image.with_repl_meta(meta_bytes);
        let bytes = match image.encode() {
            Ok(b) => b,
            Err(err) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("failed to encode VM image: {err}"),
                };
            }
        };
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(err) = fs::create_dir_all(parent)
        {
            return EngineResponse::Error {
                stdout: String::new(),
                message: format!("failed to create `{}`: {err}", parent.display()),
            };
        }
        if let Err(err) = fs::write(path, &bytes) {
            return EngineResponse::Error {
                stdout: String::new(),
                message: format!("failed to write `{}`: {err}", path.display()),
            };
        }

        let mut summary = format!(
            "saved VM image to {} ({} bytes, {} modules)",
            path.display(),
            bytes.len(),
            image.modules().len()
        );
        if !skipped_names.is_empty() {
            summary.push_str("; skipped host resources (will load as lost): ");
            summary.push_str(&skipped_names.join(", "));
        }
        EngineResponse::Output {
            stdout: String::new(),
            result: Some(summary),
        }
    }

    pub(super) fn vm_load_image(&mut self, path: &Path) -> EngineResponse {
        let bytes = match fs::read(path) {
            Ok(b) => b,
            Err(err) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("failed to read `{}`: {err}", path.display()),
                };
            }
        };
        let image = match verify_image_bytes(&bytes) {
            Ok(img) => img,
            Err(err) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: err.to_string(),
                };
            }
        };
        let meta: ReplImageMeta = match image.repl_meta() {
            Some(slice) => {
                let mut cursor = Cursor::new(slice);
                match ciborium::from_reader(&mut cursor) {
                    Ok(m) => m,
                    Err(err) => {
                        return EngineResponse::Error {
                            stdout: String::new(),
                            message: format!("corrupt REPL metadata in image: {err}"),
                        };
                    }
                }
            }
            None => ReplImageMeta::default(),
        };

        let mut fresh_vm = VmSession::new();
        let report = match fresh_vm.load_image(&image) {
            Ok(rep) => rep,
            Err(err) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: err.to_string(),
                };
            }
        };

        // Rebuild the `flick-core` type environment purely (ZERO runtime execution)
        // so module names `Repl.P1`, `Repl.P2`, ... align 1-to-1 with the restored VM
        // globals and `:t` works for every restored and lost name.
        let fresh_session = match rebuild_session_from_meta(&meta, self.print_options.color) {
            Ok(s) => s,
            Err(message) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message,
                };
            }
        };

        let _ = self.vm.shutdown();
        self.vm = fresh_vm;
        self.session = fresh_session;
        self.compare_history = CompareHistory::default();
        self.last_printable = None;
        self.last_committed = None;

        let mut lost_names: Vec<String> = self
            .session
            .lost_bindings()
            .values()
            .filter(|l| l.origin_name.is_none())
            .map(|l| format!("{} (:rerun {})", l.name, l.phrase_id))
            .collect();
        lost_names.sort();

        let mut summary = format!(
            "loaded VM image from {} ({} modules, {} restored values)",
            path.display(),
            report.loaded_modules.len(),
            report.restored_values
        );
        if !lost_names.is_empty() {
            summary.push_str("; lost: ");
            summary.push_str(&lost_names.join(", "));
        }
        if let Some(dropped) = self.drop_breakpoints() {
            summary.push('\n');
            summary.push_str(&dropped);
        }
        EngineResponse::Output {
            stdout: String::new(),
            result: Some(summary),
        }
    }
}

fn build_repl_image_meta(
    session: &Session,
    skipped_globals: &BTreeMap<Name, String>,
) -> (ReplImageMeta, Vec<String>) {
    let mut meta = ReplImageMeta::default();
    for entry in session.phrase_log() {
        let binders: Vec<String> = entry
            .let_bang_binders
            .iter()
            .map(|b| b.name.clone())
            .collect();
        meta.phrases.push(SavedReplPhrase {
            id: entry.id,
            module: entry.module.clone(),
            kind: entry.kind.into(),
            source: entry.source.clone(),
            let_bang_binders: binders,
        });
    }
    for (name, lost) in session.lost_bindings() {
        if lost.origin_name.is_none() {
            meta.lost_bindings.insert(
                name.clone(),
                SavedLostInfo {
                    phrase_id: lost.phrase_id,
                    reason: lost.reason.clone(),
                },
            );
        }
    }
    let mut skipped_names = Vec::new();
    for (global, kind) in skipped_globals {
        if let Some(entry) = session
            .phrase_log()
            .iter()
            .find(|p| p.module == global.module)
        {
            let binding_name =
                if global.name == "__repl_let_bang_val" || global.name == "__repl_let_bang_rhs" {
                    entry
                        .let_bang_binders
                        .first()
                        .map_or_else(|| global.name.clone(), |b| b.name.clone())
                } else {
                    global.name.clone()
                };
            let label = format!("{binding_name} ({kind})");
            if !skipped_names.contains(&label) {
                skipped_names.push(label);
            }
            meta.lost_bindings.insert(
                binding_name,
                SavedLostInfo {
                    phrase_id: entry.id,
                    reason: format!("host resource ({kind}) not saved in image"),
                },
            );
        }
    }
    skipped_names.sort();
    (meta, skipped_names)
}

fn rebuild_session_from_meta(meta: &ReplImageMeta, color: bool) -> Result<Session, String> {
    let mut fresh_session = Session::with_target("vm");
    for phrase in &meta.phrases {
        match phrase.kind {
            SavedPhraseKind::Handle => {
                let _ = fresh_session.enter_handle(&phrase.source);
            }
            SavedPhraseKind::Provide => {
                let _ = fresh_session.enter_provide(&phrase.source);
            }
            SavedPhraseKind::LetBang => {
                let mut lost_reasons = BTreeMap::new();
                for binder in &phrase.let_bang_binders {
                    if let Some(info) = meta.lost_bindings.get(binder) {
                        lost_reasons.insert(binder.clone(), info.reason.clone());
                    }
                }
                if !lost_reasons.is_empty() {
                    if let Err(diags) =
                        fresh_session.enter_lost_let_bang(phrase.id, &phrase.source, &lost_reasons)
                    {
                        return Err(super::vm_errors::render_diagnostics(
                            &fresh_session,
                            &diags,
                            color,
                        ));
                    }
                } else if let Err(diags) = fresh_session.enter(&phrase.source) {
                    return Err(super::vm_errors::render_diagnostics(
                        &fresh_session,
                        &diags,
                        color,
                    ));
                }
            }
            SavedPhraseKind::Import
            | SavedPhraseKind::Declaration
            | SavedPhraseKind::Expression => match fresh_session.enter(&phrase.source) {
                Ok(accepted) => {
                    let mod_name = accepted.phrase.module.clone();
                    let comp = accepted.compilation;
                    if let Some(lost) = fresh_session.check_uses_lost_binding(&comp, &mod_name) {
                        fresh_session.rollback_last();
                        let _ =
                            fresh_session.enter_lost_declaration(phrase.id, &phrase.source, &lost);
                    }
                }
                Err(diags) => {
                    return Err(super::vm_errors::render_diagnostics(
                        &fresh_session,
                        &diags,
                        color,
                    ));
                }
            },
        }
    }
    Ok(fresh_session)
}
