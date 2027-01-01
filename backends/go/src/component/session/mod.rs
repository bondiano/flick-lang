//! Optional `flick:backend/session@0.1.0` (`replay` mode) implementation for `flick/go` (`#1015`).

mod literal;
#[cfg(test)]
pub(super) mod tests;

use std::collections::{BTreeMap, BTreeSet};

use flick_backend::session::protocol::{ValueShape, WireValue};
use flick_backend::session::{
    BackendSession, PhraseKind, PhraseOutput, PhraseRequest, PriorPhrase, SessionCapability,
    SessionConfig, SessionPlan,
};
use flick_backend::{Artifact, ArtifactKind, Diagnostic, OptionValue, Severity, Span};
use flick_backend_support::Known;
use flick_ir::{IrType, ItemKind, Module, Program};
use serde::{Deserialize, Serialize};

use super::data::{BINDINGS, binding_tables};
use super::{Go, failure};
use crate::codegen::session::{
    CachedPhraseInput, LetBangMode, ModuleGenMeta, SessionCompilePlan, SessionStep, StepAction,
    go_session,
};
use crate::codegen::{GO_SUM, Input, PACKAGES, Package, RUNTIME, Unsupported, go_mod_with_deps};

const RUNNER_GO_MOD: &str = include_str!("../../../session/go.mod");
const RUNNER_CBOR_GO: &str = include_str!("../../../session/cbor.go");
const RUNNER_BUILD_GO: &str = include_str!("../../../session/build.go");
const RUNNER_MAIN_GO: &str = include_str!("../../../session/main.go");
const PROG_REPL_WIRE_GO: &str = include_str!("../../../session/repl_wire.go");

const LET_BANG_VAL: &str = "__repl_let_bang_val";

/// Per-phrase cache metadata persisted by the host inside `PriorPhrase.interface`.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub(crate) struct GoPhraseCacheEntry {
    pub content_hash: u64,
    pub file_hash: u64,
    pub file_name: String,
    pub deps: Vec<String>,
    pub go_imports: Vec<String>,
    pub has_type_shapes: bool,
    #[serde(default)]
    pub skipped: bool,
}

/// Metadata stored inside `PriorPhrase.interface` (CBOR) by the REPL host.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
struct PriorPhraseMeta {
    #[serde(default)]
    kind: String,
    #[serde(default)]
    entry: Option<String>,
    #[serde(default)]
    is_task: bool,
    #[serde(default)]
    action: Option<String>,
    #[serde(default)]
    cached_value: Option<WireValue>,
    #[serde(default)]
    cached_shape: Option<ValueShape>,
    #[serde(default)]
    rerun_let_bang: bool,
    #[serde(default)]
    plugin_cache: Option<GoPhraseCacheEntry>,
}

/// JSON manifest read by the Go session runner (`backends/go/session/build.go`)
/// and inspected by the REPL host for per-phrase cache feedback.
#[derive(Debug, Serialize, Deserialize)]
struct PhraseManifest {
    phrase_id: u32,
    module: String,
    prog_dir: String,
    active_files: Vec<String>,
    cgo: bool,
    phrase_caches: BTreeMap<String, GoPhraseCacheEntry>,
}

impl BackendSession for Go {
    fn session_capability(&self) -> SessionCapability {
        SessionCapability::Replay
    }

    fn session_open(&self, config: &SessionConfig) -> Result<SessionPlan, Vec<Diagnostic>> {
        if config.protocol_version == 0 {
            return Err(failure("P012", "invalid session protocol version 0"));
        }
        let go_bin = opt(&config.options, "session.go")
            .unwrap_or("go")
            .to_owned();
        let mut bootstrap = vec![
            source_artifact("go:runner/go.mod", "runner/go.mod", RUNNER_GO_MOD),
            source_artifact("go:runner/cbor.go", "runner/cbor.go", RUNNER_CBOR_GO),
            source_artifact("go:runner/build.go", "runner/build.go", RUNNER_BUILD_GO),
            source_artifact("go:runner/main.go", "runner/main.go", RUNNER_MAIN_GO),
            source_artifact(
                "go:prog/go.mod",
                "prog/go.mod",
                "module flick.app\n\ngo 1.23\n",
            ),
            source_artifact(
                "go:prog/repl_wire.go",
                "prog/repl_wire.go",
                PROG_REPL_WIRE_GO,
            ),
        ];
        for (name, contents) in RUNTIME {
            bootstrap.push(source_artifact(
                format!("go:prog/flickrt/{name}"),
                format!("prog/flickrt/{name}"),
                contents,
            ));
        }
        let mut env = vec![
            OptionValue {
                key: "FLICK_GO_BIN".to_owned(),
                value: go_bin,
            },
            OptionValue {
                key: "GOTOOLCHAIN".to_owned(),
                value: "local".to_owned(),
            },
        ];
        if let Some(gocache) = opt(&config.options, "session.gocache") {
            env.push(OptionValue {
                key: "GOCACHE".to_owned(),
                value: gocache.to_owned(),
            });
        }
        Ok(SessionPlan {
            command: opt(&config.options, "session.go")
                .unwrap_or("go")
                .to_owned(),
            args: vec![
                "run".to_owned(),
                "-C".to_owned(),
                "runner".to_owned(),
                ".".to_owned(),
            ],
            env,
            protocol_version: config.protocol_version,
            bootstrap,
        })
    }

    #[allow(clippy::too_many_lines)]
    fn session_emit_phrase(
        &self,
        request: &PhraseRequest,
    ) -> Result<PhraseOutput, Vec<Diagnostic>> {
        let program =
            Program::from_cbor(&request.program).map_err(|e| failure("P012", e.to_string()))?;
        let lang = Known::of(&program.lang);
        let own_set = resolve_own_modules(&program, request);
        let own: Vec<&Module> = program
            .modules
            .iter()
            .filter(|m| own_set.contains(m.name.as_str()))
            .collect();
        let builtins: Vec<&Module> = program
            .modules
            .iter()
            .filter(|m| !own_set.contains(m.name.as_str()))
            .collect();
        if !own.iter().any(|m| m.name == request.module) {
            return Err(failure(
                "P012",
                format!("phrase module `{}` not found in IR program", request.module),
            ));
        }

        let all_modules: Vec<&Module> = own.iter().chain(builtins.iter()).copied().collect();
        let (plan, prior_hashes, content_hashes) = build_compile_plan(request, &all_modules, &lang);

        let mut paths = BTreeMap::new();
        for m in &own {
            if let Some(num) = m.name.strip_prefix("Repl.P") {
                paths.insert(m.name.clone(), format!("<repl:{num}>"));
            }
        }
        let (lines_owned, sources_owned) = build_source_line_tables(&program, request);
        let lines: Vec<&[u32]> = lines_owned.iter().map(Vec::as_slice).collect();
        let sources: Vec<&str> = sources_owned.iter().map(String::as_str).collect();
        // the tables of the session's packages, as a build's resources
        let tables = (request.options.iter())
            .filter(|o| o.key.starts_with(BINDINGS))
            .map(|o| (o.key.as_str(), o.value.clone()));
        let bindings = binding_tables(tables)?;
        let foreign = BTreeMap::new();

        let compiled = go_session(
            &Input {
                own: &own,
                builtins: &builtins,
                entry: &request.module,
                suites: &[],
                test: false,
                paths: &paths,
                lines: &lines,
                sources: &sources,
                foreign: &foreign,
                bindings: &bindings,
                lang: &lang,
            },
            &plan,
        );
        if !compiled.diagnostics.is_empty() {
            return Err(compiled.diagnostics.into_iter().map(diagnostic).collect());
        }

        let mut artifacts = Vec::new();
        let mut emitted_file_hashes: BTreeMap<String, u64> = BTreeMap::new();
        let packages: Vec<&Package> = PACKAGES
            .iter()
            .filter(|p| compiled.packages.contains(&p.name))
            .collect();
        if !packages.is_empty() {
            let go_mod = go_mod_with_deps(&packages, &BTreeMap::new());
            artifacts.push(source_artifact("go:prog/go.mod", "prog/go.mod", &go_mod));
            artifacts.push(source_artifact("go:prog/go.sum", "prog/go.sum", GO_SUM));
            for pkg in &packages {
                for (rel, contents) in pkg.files {
                    artifacts.push(source_artifact(
                        format!("go:prog/{rel}"),
                        format!("prog/{rel}"),
                        contents,
                    ));
                }
            }
        }

        for (rel, contents) in compiled.files {
            let hash = fnv1a_64(contents.as_bytes());
            emitted_file_hashes.insert(rel.clone(), hash);
            // Omit unchanged prefix phrase files already cached on disk.
            if prior_hashes.get(&rel).copied() == Some(hash) {
                continue;
            }
            artifacts.push(source_artifact(
                format!("go:prog/{rel}"),
                format!("prog/{rel}"),
                &contents,
            ));
        }

        let phrase_caches = build_phrase_cache_map(
            &compiled.phrase_meta,
            &content_hashes,
            &emitted_file_hashes,
            &prior_hashes,
        );
        let cgo = opt(&request.options, "option.cgo") == Some("true");
        let manifest_path = format!("prog/phrase_p{}.json", request.phrase_id);
        let manifest = PhraseManifest {
            phrase_id: request.phrase_id,
            module: request.module.clone(),
            prog_dir: "prog".to_owned(),
            active_files: compiled.active_files,
            cgo,
            phrase_caches,
        };
        let manifest_bytes =
            serde_json::to_vec(&manifest).map_err(|e| failure("P012", e.to_string()))?;
        artifacts.push(Artifact {
            id: format!("go:manifest:{}", request.phrase_id),
            path: manifest_path.clone(),
            kind: ArtifactKind::Metadata,
            bytes: manifest_bytes,
        });

        Ok(PhraseOutput {
            artifacts,
            entry_artifact: manifest_path,
            entry_symbol: request.entry.clone(),
            diagnostics: Vec::new(),
        })
    }
}

type PlanBuild = (
    SessionCompilePlan,
    BTreeMap<String, u64>,
    BTreeMap<String, u64>,
);

#[allow(clippy::too_many_lines)]
fn build_compile_plan(request: &PhraseRequest, modules: &[&Module], lang: &Known) -> PlanBuild {
    let mut steps = Vec::new();
    let mut let_bangs = BTreeMap::new();
    let mut cached_phrases = BTreeMap::new();
    let mut prior_file_hashes = BTreeMap::new();
    let mut content_hashes = BTreeMap::new();

    for prior in &request.prior_phrases {
        let meta = decode_prior_meta(prior);
        let mut lb_mode: Option<LetBangMode> = None;
        let action = match meta.action.as_deref() {
            Some("install_layer") => StepAction::Provide {
                entry: meta
                    .entry
                    .clone()
                    .unwrap_or_else(|| "__repl_provide".to_owned()),
            },
            Some(style) if style.starts_with("install_handler_") => StepAction::Handle {
                entry: meta
                    .entry
                    .clone()
                    .unwrap_or_else(|| "__repl_handle".to_owned()),
                style: style.to_owned(),
            },
            _ if meta.kind == "let_bang" => {
                if let Some(wire) = meta.cached_value.as_ref() {
                    let val_ty = find_let_bang_val_type(modules, &prior.module);
                    if let Some(go_lit) = literal::wire_to_go_literal(
                        wire,
                        val_ty,
                        meta.cached_shape.as_ref(),
                        modules,
                        lang,
                    ) {
                        lb_mode = Some(LetBangMode::Literal(go_lit));
                        StepAction::InitOnly
                    } else {
                        lb_mode = Some(LetBangMode::Live {
                            is_task: meta.is_task,
                        });
                        StepAction::RerunLetBang
                    }
                } else if meta.rerun_let_bang {
                    lb_mode = Some(LetBangMode::Live {
                        is_task: meta.is_task,
                    });
                    StepAction::RerunLetBang
                } else {
                    StepAction::InitOnly
                }
            }
            _ => StepAction::InitOnly,
        };

        if let Some(mode) = lb_mode.as_ref() {
            let_bangs.insert(prior.module.clone(), mode.clone());
        }
        if let Some(module_ir) = modules.iter().find(|m| m.name == prior.module) {
            let hash = hash_phrase_module(module_ir, lb_mode.as_ref());
            content_hashes.insert(prior.module.clone(), hash);
            if let Some(cache) = meta.plugin_cache
                && cache.content_hash == hash
            {
                prior_file_hashes.insert(cache.file_name.clone(), cache.file_hash);
                cached_phrases.insert(
                    prior.module.clone(),
                    CachedPhraseInput {
                        file_name: cache.file_name,
                        deps: cache.deps.into_iter().collect(),
                        go_imports: cache.go_imports.into_iter().collect(),
                        skip_codegen: !cache.has_type_shapes,
                    },
                );
            }
        }
        steps.push(SessionStep {
            module: prior.module.clone(),
            action,
        });
    }

    let active_lb_mode = (request.kind == PhraseKind::LetBang).then_some(LetBangMode::Live {
        is_task: request.is_task,
    });
    if let Some(mode) = active_lb_mode.as_ref() {
        let_bangs.insert(request.module.clone(), mode.clone());
    }
    if let Some(module_ir) = modules.iter().find(|m| m.name == request.module) {
        content_hashes.insert(
            request.module.clone(),
            hash_phrase_module(module_ir, active_lb_mode.as_ref()),
        );
    }

    let active_action = match request.kind {
        PhraseKind::LetBang => StepAction::ActiveLetBang,
        PhraseKind::Expression => StepAction::ActiveExpr {
            entry: request.entry.clone().unwrap_or_else(|| "it".to_owned()),
            is_task: request.is_task,
            show_entry: request.show_entry.clone(),
        },
        PhraseKind::Declaration => StepAction::ActiveDecl,
    };
    steps.push(SessionStep {
        module: request.module.clone(),
        action: active_action,
    });

    (
        SessionCompilePlan {
            steps,
            let_bangs,
            cached_phrases,
        },
        prior_file_hashes,
        content_hashes,
    )
}

fn build_phrase_cache_map(
    phrase_meta: &BTreeMap<String, ModuleGenMeta>,
    content_hashes: &BTreeMap<String, u64>,
    emitted_file_hashes: &BTreeMap<String, u64>,
    prior_file_hashes: &BTreeMap<String, u64>,
) -> BTreeMap<String, GoPhraseCacheEntry> {
    let mut out = BTreeMap::new();
    for (module, meta) in phrase_meta {
        let file_hash = emitted_file_hashes
            .get(&meta.file_name)
            .or_else(|| prior_file_hashes.get(&meta.file_name))
            .copied()
            .unwrap_or(0);
        out.insert(
            module.clone(),
            GoPhraseCacheEntry {
                content_hash: content_hashes.get(module).copied().unwrap_or(0),
                file_hash,
                file_name: meta.file_name.clone(),
                deps: meta.deps.iter().cloned().collect(),
                go_imports: meta.go_imports.iter().cloned().collect(),
                has_type_shapes: meta.has_type_shapes,
                skipped: meta.skipped,
            },
        );
    }
    out
}

fn decode_prior_meta(prior: &PriorPhrase) -> PriorPhraseMeta {
    if prior.interface.is_empty() {
        return PriorPhraseMeta::default();
    }
    ciborium::from_reader(prior.interface.as_slice()).unwrap_or_default()
}

fn find_let_bang_val_type<'a>(modules: &[&'a Module], module_name: &str) -> Option<&'a IrType> {
    let module = modules.iter().find(|m| m.name == module_name)?;
    for item in &module.items {
        if let ItemKind::Value { name, body, .. } = &item.kind
            && name == LET_BANG_VAL
        {
            return body.ty.as_deref();
        }
    }
    None
}

fn resolve_own_modules(program: &Program, request: &PhraseRequest) -> BTreeSet<String> {
    if let Some(csv) = opt(&request.options, "session.own_modules") {
        let mut set: BTreeSet<String> = csv
            .split(',')
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .collect();
        set.insert(request.module.clone());
        return set;
    }
    let mut set: BTreeSet<String> = program
        .modules
        .iter()
        .filter(|m| m.name.starts_with("Repl."))
        .map(|m| m.name.clone())
        .collect();
    set.insert(request.module.clone());
    set
}

fn build_source_line_tables(
    program: &Program,
    request: &PhraseRequest,
) -> (Vec<Vec<u32>>, Vec<String>) {
    let active_text = opt(&request.options, "session.source_text");
    let active_name = opt(&request.options, "session.source_name");
    let header_lines: usize = opt(&request.options, "session.source_header_lines")
        .and_then(|s| s.parse().ok())
        .unwrap_or(0);
    let mut lines = Vec::with_capacity(program.files.len());
    let mut sources = Vec::with_capacity(program.files.len());
    for name in &program.files {
        if active_name == Some(name.as_str())
            && let Some(text) = active_text
        {
            let starts = adjusted_line_starts(text, header_lines);
            lines.push(starts);
            sources.push(text.to_owned());
        } else {
            lines.push(vec![0]);
            sources.push(String::new());
        }
    }
    (lines, sources)
}

fn adjusted_line_starts(text: &str, header_lines: usize) -> Vec<u32> {
    let mut starts = vec![0_u32];
    for (idx, b) in text.bytes().enumerate() {
        if b == b'\n' {
            starts.push(u32::try_from(idx + 1).unwrap_or(u32::MAX));
        }
    }
    if header_lines > 0 && header_lines < starts.len() {
        starts[header_lines..].to_vec()
    } else {
        starts
    }
}

fn hash_phrase_module(module: &Module, mode: Option<&LetBangMode>) -> u64 {
    let mut bytes = Vec::new();
    let _ = ciborium::into_writer(module, &mut bytes);
    match mode {
        None => bytes.push(0),
        Some(LetBangMode::Literal(lit)) => {
            bytes.push(1);
            bytes.extend_from_slice(lit.as_bytes());
        }
        Some(LetBangMode::Live { is_task }) => {
            bytes.push(2);
            bytes.push(u8::from(*is_task));
        }
    }
    fnv1a_64(&bytes)
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

fn opt<'a>(options: &'a [OptionValue], key: &str) -> Option<&'a str> {
    options
        .iter()
        .find(|o| o.key == key)
        .map(|o| o.value.as_str())
}

fn source_artifact(id: impl Into<String>, path: impl Into<String>, contents: &str) -> Artifact {
    Artifact {
        id: id.into(),
        path: path.into(),
        kind: ArtifactKind::Source,
        bytes: contents.as_bytes().to_vec(),
    }
}

fn diagnostic(unsupported: Unsupported) -> Diagnostic {
    Diagnostic {
        code: "P012".into(),
        severity: Severity::Error,
        message: unsupported.message,
        span: unsupported.span.map(|s| Span {
            file: s.file.index(),
            start: s.start,
            end: s.end,
        }),
        notes: vec![],
    }
}
