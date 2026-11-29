//! Backend-neutral replay-session state: plain-data `let!` literal caching,
//! non-data `let!` replay notice/refusal tracking (`:set replay-effects`),
//! prior phrase IR retention, and opaque per-phrase plugin cache propagation.

use std::collections::BTreeMap;

use flick_backend::Artifact;
use flick_backend::session::protocol::{ValueShape, WirePrintLimits, WireValue};
use flick_backend::session::{PhraseKind, PriorPhrase};
use flick_core::repl::PrintLimits;
use flick_ir::Module;
use serde::{Deserialize, Serialize};

use super::config::ReplayEffectsPolicy;

/// Returns wire extraction limits: generous for replay `let!` value capture,
/// user print limits otherwise.
pub(super) fn wire_limits_for(
    is_replay: bool,
    kind: PhraseKind,
    user: PrintLimits,
) -> WirePrintLimits {
    if is_replay && kind == PhraseKind::LetBang {
        WirePrintLimits {
            max_depth: 64,
            max_list_items: 100_000,
            max_record_fields: 10_000,
        }
    } else {
        WirePrintLimits {
            max_depth: user.max_depth,
            max_list_items: user.max_list_items,
            max_record_fields: user.max_record_fields,
        }
    }
}

/// Formats a `Fault` message without double-wrapping structured `error[FLICK-...]`
/// diagnostics emitted by a backend toolchain (e.g. Go build failures).
pub(super) fn format_fault_message(message: String) -> String {
    if message.starts_with("error[FLICK-") {
        message
    } else {
        format!("runtime error: {message}")
    }
}

/// Returns `true` when `value` is pure serializable plain data that a replay
/// backend can embed as a literal without re-executing earlier effects.
pub(super) fn is_serializable_data(value: &WireValue) -> bool {
    match value {
        WireValue::Unit
        | WireValue::Bool { .. }
        | WireValue::Number { .. }
        | WireValue::String { .. } => true,
        WireValue::List { items, truncated } => {
            *truncated == 0 && items.iter().all(is_serializable_data)
        }
        WireValue::Tuple { items } => items.iter().all(is_serializable_data),
        WireValue::Record { fields, truncated } => {
            *truncated == 0 && fields.iter().all(|(_, v)| is_serializable_data(v))
        }
        WireValue::Constructor { fields, .. } => fields.iter().all(is_serializable_data),
        WireValue::Function
        | WireValue::Task
        | WireValue::Ref { .. }
        | WireValue::Opaque { .. }
        | WireValue::Shown { .. }
        | WireValue::Cycle
        | WireValue::Ellipsis => false,
    }
}

/// Structured CBOR payload carried in [`PriorPhrase::interface`] for replay backends.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(super) struct PriorPhraseMeta {
    pub kind: String,
    pub entry: Option<String>,
    pub is_task: bool,
    pub action: Option<String>,
    #[serde(default)]
    pub cached_value: Option<WireValue>,
    #[serde(default)]
    pub cached_shape: Option<ValueShape>,
    #[serde(default)]
    pub rerun_let_bang: bool,
    #[serde(default)]
    pub plugin_cache: Option<ciborium::Value>,
}

/// One committed non-data `let!` phrase that cannot be embedded as a literal.
#[derive(Debug, Clone)]
struct RerunPhraseInfo {
    phrase_id: u32,
    effects: Vec<String>,
}

/// Replay-mode session state owned by [`super::backend_engine::BackendReplEngine`].
#[derive(Debug, Default)]
pub(super) struct ReplayState {
    prior_modules: BTreeMap<String, Module>,
    metas: Vec<PriorPhraseMeta>,
    rerun_phrases: Vec<RerunPhraseInfo>,
    pub policy: ReplayEffectsPolicy,
}

/// Parameters describing a committed phrase in replay mode.
pub(super) struct CommitParams<'a> {
    pub phrase_id: u32,
    pub module: &'a str,
    pub kind: PhraseKind,
    pub entry: Option<String>,
    pub is_task: bool,
    pub action: Option<String>,
    pub all_effects: Vec<String>,
    pub cached_value: Option<WireValue>,
    pub cached_shape: Option<ValueShape>,
    pub own_modules: Vec<Module>,
    pub entry_artifact: &'a str,
    pub artifacts: &'a [Artifact],
}

impl ReplayState {
    /// Returns extra prior own modules that should be merged into the replay IR program.
    pub(super) fn prior_modules(&self) -> Vec<Module> {
        self.prior_modules.values().cloned().collect()
    }

    /// Checks whether prior non-data `let!` phrases require replay notices or refusal.
    pub(super) fn check_before_replay(&self) -> Result<Vec<String>, String> {
        if self.rerun_phrases.is_empty() {
            return Ok(Vec::new());
        }
        match self.policy {
            ReplayEffectsPolicy::Refuse => {
                let parts: Vec<String> = self
                    .rerun_phrases
                    .iter()
                    .map(|p| {
                        format!(
                            "phrase <repl:{}> (effects: {})",
                            p.phrase_id,
                            format_effects(&p.effects)
                        )
                    })
                    .collect();
                Err(format!(
                    "refused to replay {}: non-serializable `let!` value cannot be embedded \
                     (use `:set replay-effects warn` to allow re-running)",
                    parts.join(", ")
                ))
            }
            ReplayEffectsPolicy::Warn => Ok(self
                .rerun_phrases
                .iter()
                .map(|p| {
                    format!(
                        "note: re-running phrase <repl:{}> (effects: {}) because its `let!` value cannot be embedded",
                        p.phrase_id,
                        format_effects(&p.effects)
                    )
                })
                .collect()),
        }
    }

    /// Records a committed phrase's modules, optional plain-data `let!` cache,
    /// rerun tracking, and per-phrase plugin cache entries from the emitted manifest.
    pub(super) fn commit_phrase(
        &mut self,
        params: CommitParams<'_>,
        prior_phrases: &mut Vec<PriorPhrase>,
        mut commit: PriorPhrase,
    ) {
        for m in params.own_modules {
            self.prior_modules.insert(m.name.clone(), m);
        }
        let manifest_caches = extract_manifest_caches(params.entry_artifact, params.artifacts);

        // Refresh plugin cache entries on any earlier committed phrase whose manifest entry changed.
        for (prior, meta) in prior_phrases.iter_mut().zip(self.metas.iter_mut()) {
            if let Some(cache_val) = manifest_caches.get(&prior.module) {
                meta.plugin_cache = Some(cache_val.clone());
                prior.interface = encode_meta(meta);
            }
        }

        let (cached_value, rerun_let_bang) = if params.kind == PhraseKind::LetBang {
            match params.cached_value {
                Some(val) if is_serializable_data(&val) => (Some(val), false),
                _ => {
                    self.rerun_phrases.push(RerunPhraseInfo {
                        phrase_id: params.phrase_id,
                        effects: params.all_effects,
                    });
                    (None, true)
                }
            }
        } else {
            (None, false)
        };

        let meta = PriorPhraseMeta {
            kind: kind_label(params.kind).to_owned(),
            entry: params.entry,
            is_task: params.is_task,
            action: params.action,
            cached_value,
            cached_shape: params.cached_shape,
            rerun_let_bang,
            plugin_cache: manifest_caches.get(params.module).cloned(),
        };
        commit.interface = encode_meta(&meta);
        self.metas.push(meta);
        prior_phrases.push(commit);
    }
}

fn kind_label(kind: PhraseKind) -> &'static str {
    match kind {
        PhraseKind::Expression => "expression",
        PhraseKind::Declaration => "declaration",
        PhraseKind::LetBang => "let_bang",
    }
}

fn format_effects(effects: &[String]) -> String {
    if effects.is_empty() {
        "none".to_owned()
    } else {
        effects.join(", ")
    }
}

fn encode_meta(meta: &PriorPhraseMeta) -> Vec<u8> {
    let mut out = Vec::new();
    let _ = ciborium::into_writer(meta, &mut out);
    out
}

/// Extracts optional opaque per-phrase cache entries from a JSON manifest artifact
/// (`"phrase_caches": { "<module>": ... }`) without backend-specific knowledge.
fn extract_manifest_caches(
    entry_artifact: &str,
    artifacts: &[Artifact],
) -> BTreeMap<String, ciborium::Value> {
    let mut out = BTreeMap::new();
    let Some(art) = artifacts.iter().find(|a| a.path == entry_artifact) else {
        return out;
    };
    let Ok(json) = serde_json::from_slice::<serde_json::Value>(&art.bytes) else {
        return out;
    };
    let Some(map) = json
        .get("phrase_caches")
        .and_then(serde_json::Value::as_object)
    else {
        return out;
    };
    for (module, val) in map {
        if let Ok(cbor_val) = ciborium::Value::serialized(val) {
            out.insert(module.clone(), cbor_val);
        }
    }
    out
}
