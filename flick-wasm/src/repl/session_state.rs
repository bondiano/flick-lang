//! Session metadata export/import for `.fvm` VM images (`#1031`) and `#1016`
//! lost-binding registration for reload fallback.

use flick_core::iface::Interface;
use flick_core::ir::cbor;
use flick_core::project::Host;
use flick_core::repl::{RedefPlan, Session as CoreSession, SessionPhraseKind};
use flick_core::sort::{filled, sort_strs, sort_unstable_dyn};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};
use wasm_bindgen::prelude::*;

use super::compile::{
    AcceptedMeta, VmPayload, build_accepted_response, diagnostics_json, internal_error_json,
    lower_vm_payload,
};
use super::js_emit::PhraseEmitKind;
use super::{EngineMode, ReplSession, plan_vm_entries};
use crate::packages;
use crate::plugins::JsCompilerPlugin;
use crate::session_support::{VirtualHost, VirtualPackages};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub(super) enum SavedPhraseKind {
    Import,
    Declaration,
    LetBang,
    Expression,
    Handle,
    Provide,
    Redef,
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
            SessionPhraseKind::Redef => Self::Redef,
        }
    }
}

impl SavedPhraseKind {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Import => "import",
            Self::Declaration => "declaration",
            Self::LetBang => "let_bang",
            Self::Expression => "expression",
            Self::Handle => "handle",
            Self::Provide => "provide",
            Self::Redef => "redef",
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(super) struct SavedReplPhrase {
    pub id: usize,
    pub module: String,
    pub kind: SavedPhraseKind,
    pub source: String,
    #[serde(default)]
    pub let_bang_binders: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(super) struct SavedLostInfo {
    pub phrase_id: usize,
    pub reason: String,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(super) struct ReplImageMeta {
    pub phrases: Vec<SavedReplPhrase>,
    pub lost_bindings: BTreeMap<String, SavedLostInfo>,
}

#[wasm_bindgen]
impl ReplSession {
    /// Registers a virtual source package (such as `ui`) for browser REPL phrases.
    pub fn register_package(&mut self, package: &str, files_json: &str) -> Result<(), JsValue> {
        self.virtual_pkgs
            .lock()
            .expect("virtual packages lock")
            .register_package_json(package, files_json)?;
        install_virtual_host(&mut self.session, &self.virtual_pkgs);
        Ok(())
    }

    /// Registers a browser-hosted `flick:plugin@0.7.0` WebAssembly compiler
    /// plugin for `package` in this REPL session.
    pub fn register_plugin(&mut self, package: &str, plugin: JsCompilerPlugin) {
        self.virtual_pkgs
            .lock()
            .expect("virtual packages lock")
            .register_js_plugin(package, plugin);
        install_virtual_host(&mut self.session, &self.virtual_pkgs);
    }

    /// Selects the official packages the phrases see for the active backend,
    /// with the ones they use, and resets the session; returns what it selected.
    // wasm-bindgen takes a JS array only by value
    #[allow(clippy::needless_pass_by_value)]
    pub fn select_packages(&mut self, names: Vec<String>) -> Vec<String> {
        let offered = if self.backend == "js" {
            packages::PLAYGROUND
        } else {
            packages::REPL
        };
        let selected = packages::selection(offered, &names);
        self.session.select_packages(selected.iter().copied());
        self.reset();
        packages::names(&selected)
    }

    /// Updates the target engine (`"vm"` or `"js"`) without resetting live
    /// phrases unless the current package selection contains JS-only packages
    /// when switching back to `"vm"`. Returns the active package selection.
    pub fn set_engine(&mut self, engine: &str) -> Vec<String> {
        let next = if engine == "js" { "js" } else { "vm" };
        if self.backend == next {
            return packages::names(self.session.selection());
        }
        self.backend = next;
        let offered = if next == "js" {
            packages::PLAYGROUND
        } else {
            packages::REPL
        };
        let current = packages::names(self.session.selection());
        let filtered = packages::selection(offered, &current);
        self.session.set_target_name(next);
        if filtered != self.session.selection() {
            self.session.select_packages(filtered.iter().copied());
        }
        install_virtual_host(&mut self.session, &self.virtual_pkgs);
        packages::names(&filtered)
    }

    /// Exports closed phrase interfaces as CBOR for `ReplVmSession::save_repl_image`.
    pub fn export_phrase_interfaces(&self) -> Result<Vec<u8>, JsValue> {
        let interfaces: Vec<Interface> = self.session.phrase_interfaces();
        let mut buf = Vec::new();
        ciborium::into_writer(&interfaces, &mut buf).map_err(|err| {
            JsValue::from_str(&format!("failed to encode phrase interfaces: {err}"))
        })?;
        Ok(buf)
    }

    /// Exports the session phrase log and lost-binding metadata as CBOR so
    /// `ReplVmSession::save_repl_image` can store it in `.fvm` `repl_meta`.
    pub fn export_repl_meta(&self) -> Result<Vec<u8>, JsValue> {
        let meta = self.build_repl_meta();
        let mut buf = Vec::new();
        ciborium::into_writer(&meta, &mut buf)
            .map_err(|err| JsValue::from_str(&format!("failed to encode REPL metadata: {err}")))?;
        Ok(buf)
    }

    /// Rebuilds the compiler session purely (without runtime execution) from
    /// CBOR `ReplImageMeta` stored inside a loaded `.fvm` image.
    pub fn import_image_meta(&mut self, meta_cbor: &[u8]) -> Result<String, JsValue> {
        let meta = if meta_cbor.is_empty() {
            ReplImageMeta::default()
        } else {
            cbor::read(&mut &*meta_cbor).map_err(|err| {
                JsValue::from_str(&format!("corrupt REPL metadata in image: {err}"))
            })?
        };
        self.apply_image_meta(&meta)
            .map(|val| val.to_string())
            .map_err(|msg| JsValue::from_str(&msg))
    }

    /// Typechecks a `let!` phrase into the session environment without running
    /// it, marking all its binders as lost with a `:rerun <N>` hint (`#1016`).
    pub fn enter_lost_let_bang(
        &mut self,
        phrase_id: u32,
        source: &str,
        binder_names_json: &str,
        reason: &str,
    ) -> String {
        let binder_names: Vec<String> = serde_json::from_str(binder_names_json).unwrap_or_default();
        let mut reasons = BTreeMap::new();
        for name in binder_names {
            reasons.insert(name, reason.to_owned());
        }
        let id = if phrase_id == 0 {
            self.session.phrases().len() + 1
        } else {
            phrase_id as usize
        };
        match self.session.enter_lost_let_bang(id, source, &reasons) {
            Ok(binders) => {
                if !reason.is_empty() && reasons.is_empty() && !binders.is_empty() {
                    // Re-enter with explicit reason for discovered binder names.
                    self.session.rollback_last();
                    let explicit: BTreeMap<String, String> =
                        filled(binders.iter().map(|b| (b.clone(), reason.to_owned())));
                    if let Ok(rebound) = self.session.enter_lost_let_bang(id, source, &explicit) {
                        return json!({ "ok": true, "binders": rebound }).to_string();
                    }
                }
                json!({ "ok": true, "binders": binders }).to_string()
            }
            Err(diagnostics) => self.inspect_error(&diagnostics),
        }
    }

    /// Compiles a declaration phrase during `#1016` session replay; if it
    /// transitively references a lost `let!` binding, keeps its types in scope
    /// via `enter_lost_declaration` without emitting runtime code.
    pub fn submit_replay_declaration(&mut self, phrase_id: u32, input: &str) -> String {
        self.submit_replay_declaration_inner(phrase_id, input, EngineMode::default_for_target())
    }

    /// Compiles a declaration phrase during `#1016` session replay for the
    /// selected target (`"vm" | "js" | "both"`).
    pub fn submit_replay_declaration_with_engine(
        &mut self,
        phrase_id: u32,
        input: &str,
        engine: &str,
    ) -> String {
        match EngineMode::parse(engine) {
            Ok(mode) => self.submit_replay_declaration_inner(phrase_id, input, mode),
            Err(err) => internal_error_json(err).to_string(),
        }
    }

    /// Returns the source of committed phrase `phrase_id` (1-based) for `:rerun <N>`.
    #[must_use]
    pub fn phrase_source(&self, phrase_id: u32) -> Option<String> {
        self.session
            .phrase_by_id(phrase_id as usize)
            .map(|p| p.source.clone())
    }

    /// Returns a JSON array of active root lost binding names in this session.
    #[must_use]
    pub fn lost_binding_names(&self) -> String {
        let mut names: Vec<&str> = self
            .session
            .lost_bindings()
            .values()
            .filter(|l| l.origin_name.is_none())
            .map(|l| l.name.as_str())
            .collect();
        sort_strs(&mut names);
        json!(names).to_string()
    }
}

impl ReplSession {
    fn submit_replay_declaration_inner(
        &mut self,
        phrase_id: u32,
        input: &str,
        mode: EngineMode,
    ) -> String {
        let next_index = self.session.phrases().len() + 1;
        let orig_id = if phrase_id == 0 {
            next_index
        } else {
            phrase_id as usize
        };
        let accepted = match self.session.enter(input) {
            Ok(accepted) => accepted,
            Err(diagnostics) => {
                let events = diagnostics_json(&self.session, &diagnostics);
                return json!({
                    "ok": false,
                    "diagnostics": events,
                    "fix": null,
                })
                .to_string();
            }
        };
        let (meta, own_value_entries, warnings, compilation) =
            AcceptedMeta::extract(accepted, next_index);
        if let Some(lost) = self
            .session
            .check_uses_lost_binding(&compilation, &meta.module)
        {
            self.session.rollback_last();
            return match self.session.enter_lost_declaration(orig_id, input, &lost) {
                Ok(exported) => json!({
                    "ok": true,
                    "tainted_lost": true,
                    "exported": exported,
                })
                .to_string(),
                Err(diagnostics) => self.inspect_error(&diagnostics),
            };
        }

        let (vm_entries, vm_entry, show_entry) = plan_vm_entries(
            &meta.module,
            meta.expression,
            meta.show_fn.as_deref(),
            meta.let_bang.as_ref(),
            own_value_entries,
        );
        let vm_state = if mode.needs_vm() {
            match lower_vm_payload(&compilation, &vm_entries) {
                Ok(pair) => Some(pair),
                Err(err) => {
                    self.session.rollback_last();
                    return internal_error_json(format!("VM lowering failed: {err}")).to_string();
                }
            }
        } else {
            None
        };
        let js_prepared = if mode.needs_js() {
            match self.emit_and_record_js(
                &compilation,
                next_index,
                &meta.module,
                PhraseEmitKind::Declaration,
                meta.is_task,
                None,
                None,
                &[],
            ) {
                Ok(prepared) => Some(prepared),
                Err(err) => {
                    self.session.rollback_last();
                    return internal_error_json(format!("JS emit failed: {err}")).to_string();
                }
            }
        } else {
            None
        };
        let vm_payload = vm_state.as_ref().map(|(cbor, root)| VmPayload {
            entries: &vm_entries,
            entry: vm_entry.as_ref(),
            show_entry: show_entry.as_ref(),
            root_layer: root.as_ref(),
            memory_ir_cbor_b64: cbor.as_deref(),
        });
        build_accepted_response(
            &self.session,
            &meta,
            &warnings,
            vm_payload.as_ref(),
            js_prepared.as_ref(),
        )
        .to_string()
    }
    pub(super) fn build_repl_meta(&self) -> ReplImageMeta {
        let mut meta = ReplImageMeta::default();
        for entry in self.session.phrase_log() {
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
        for (name, lost) in self.session.lost_bindings() {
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
        meta
    }

    /// An empty compiler session for the active backend that sees the packages
    /// and virtual plugins this one selected.
    pub(super) fn fresh_session(&self) -> CoreSession {
        let mut fresh = CoreSession::with_target(self.backend);
        fresh.use_package_picker();
        fresh.select_packages(self.session.selection().iter().copied());
        install_virtual_host(&mut fresh, &self.virtual_pkgs);
        fresh
    }

    pub(super) fn apply_image_meta(&mut self, meta: &ReplImageMeta) -> Result<Value, String> {
        let mut fresh = self.fresh_session();
        for phrase in &meta.phrases {
            restore_image_phrase(&mut fresh, phrase, &meta.lost_bindings)?;
        }

        let phrases_json: Vec<Value> = meta
            .phrases
            .iter()
            .map(|p| {
                json!({
                    "id": p.id,
                    "module": p.module,
                    "kind": p.kind.as_str(),
                    "source": p.source,
                    "letBangBinders": p.let_bang_binders,
                })
            })
            .collect();
        let mut lost_json: Vec<Value> = fresh
            .lost_bindings()
            .values()
            .filter(|l| l.origin_name.is_none())
            .map(|l| {
                json!({
                    "name": l.name,
                    "phraseId": l.phrase_id,
                    "reason": l.reason,
                })
            })
            .collect();
        sort_unstable_dyn(&mut lost_json, &mut |a, b| {
            a["name"].as_str().cmp(&b["name"].as_str())
        });

        self.session = fresh;
        self.js_phrase_paths.clear();
        self.js_emitted_builtins.clear();
        self.chunk_seq = 0;

        Ok(json!({
            "phrases": phrases_json,
            "lostBindings": lost_json,
        }))
    }
}

fn install_virtual_host(session: &mut CoreSession, virtual_pkgs: &Arc<Mutex<VirtualPackages>>) {
    let empty = virtual_pkgs
        .lock()
        .expect("virtual packages lock")
        .is_empty();
    let host = (!empty).then(|| {
        Arc::new(VirtualHost::new(
            session.selection().to_vec(),
            Arc::clone(virtual_pkgs),
        )) as Arc<dyn Host + Send + Sync>
    });
    session.set_external_host(host);
}

fn restore_image_phrase(
    fresh: &mut CoreSession,
    phrase: &SavedReplPhrase,
    lost_bindings: &BTreeMap<String, SavedLostInfo>,
) -> Result<(), String> {
    match phrase.kind {
        SavedPhraseKind::Handle => {
            let _ = fresh.enter_handle(&phrase.source);
        }
        SavedPhraseKind::Provide => {
            let _ = fresh.enter_provide(&phrase.source);
        }
        SavedPhraseKind::LetBang => {
            let mut lost_reasons = BTreeMap::new();
            for binder in &phrase.let_bang_binders {
                if let Some(info) = lost_bindings.get(binder) {
                    lost_reasons.insert(binder.clone(), info.reason.clone());
                }
            }
            if lost_reasons.is_empty() {
                fresh.enter(&phrase.source).map_err(|diags| {
                    format!(
                        "failed to restore let! phrase {}: {}",
                        phrase.id,
                        diags
                            .first()
                            .map_or("compile error", |d| d.message.as_str())
                    )
                })?;
            } else {
                fresh
                    .enter_lost_let_bang(phrase.id, &phrase.source, &lost_reasons)
                    .map_err(|diags| {
                        format!(
                            "failed to restore lost let! phrase {}: {}",
                            phrase.id,
                            diags
                                .first()
                                .map_or("compile error", |d| d.message.as_str())
                        )
                    })?;
            }
        }
        SavedPhraseKind::Redef => {
            if let Ok(RedefPlan::ValueSwap {
                targets,
                new_decl_source,
                ..
            }) = fresh.plan_redef(&phrase.source)
            {
                fresh.commit_redef_value(&targets, &new_decl_source);
            }
        }
        SavedPhraseKind::Import | SavedPhraseKind::Declaration | SavedPhraseKind::Expression => {
            let accepted = fresh.enter(&phrase.source).map_err(|diags| {
                format!(
                    "failed to restore phrase {}: {}",
                    phrase.id,
                    diags
                        .first()
                        .map_or("compile error", |d| d.message.as_str())
                )
            })?;
            let mod_name = accepted.phrase.module.clone();
            let comp = accepted.compilation;
            if let Some(lost) = fresh.check_uses_lost_binding(&comp, &mod_name) {
                fresh.rollback_last();
                let _ = fresh.enter_lost_declaration(phrase.id, &phrase.source, &lost);
            }
        }
    }
    Ok(())
}
