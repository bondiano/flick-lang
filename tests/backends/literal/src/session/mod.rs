//! Optional `flick:backend/session@0.1.0` implementation for the `test/literal`
//! fixture backend, supporting both `live` (incremental phrase chunks) and
//! `replay` (whole-session program) modes plus a stdio CBOR runner.

pub mod eval;
mod ops;
#[cfg(not(target_arch = "wasm32"))]
pub mod runner;
pub mod val;

use std::sync::atomic::{AtomicU32, Ordering};

use flick_backend::command;
use flick_backend::session::{
    BackendSession, PhraseKind, PhraseOutput, PhraseRequest, SessionCapability, SessionConfig,
    SessionPlan,
};
use flick_backend::{
    Artifact, ArtifactKind, Backend, BuildRequest, BuildResult, Descriptor, Diagnostic, Inputs,
    OptionValue, Packages, ProjectFile, Severity, TargetSupport,
};
use flick_ir::Program;
use serde::{Deserialize, Serialize};

use crate::Literal;

/// Serialized payload stored inside each emitted phrase artifact.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SessionArtifact {
    pub mode: String,
    pub phrase_id: u32,
    pub module: String,
    pub kind: String,
    pub entry: Option<String>,
    pub is_task: bool,
    pub exports: Vec<String>,
    pub program_cbor: Vec<u8>,
    #[serde(default)]
    pub nonce: u32,
}

fn opt<'a>(options: &'a [OptionValue], key: &str) -> Option<&'a str> {
    options
        .iter()
        .find(|o| o.key == key)
        .map(|o| o.value.as_str())
}

fn session_diag(message: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic {
        code: "P012".into(),
        severity: Severity::Error,
        message: message.into(),
        span: None,
        notes: vec![],
    }]
}

fn kind_label(kind: PhraseKind) -> &'static str {
    match kind {
        PhraseKind::Expression => "expression",
        PhraseKind::Declaration => "declaration",
        PhraseKind::LetBang => "let_bang",
    }
}

fn open_with_mode(
    default_mode: SessionCapability,
    config: &SessionConfig,
) -> Result<SessionPlan, Vec<Diagnostic>> {
    let mode = opt(&config.options, "session.mode").unwrap_or(match default_mode {
        SessionCapability::Live => "live",
        SessionCapability::Replay => "replay",
        SessionCapability::None => "none",
    });
    if mode == "none" {
        return Err(session_diag(
            "literal session fixture configured with capability `none`",
        ));
    }
    let command = opt(&config.options, "session.runner")
        .unwrap_or("flick-literal-runner")
        .to_owned();
    let plan_version = opt(&config.options, "session.protocol_version")
        .and_then(|v| v.parse::<u32>().ok())
        .unwrap_or(config.protocol_version);
    let mut args = vec!["--mode".to_owned(), mode.to_owned()];
    if let Some(runner_ver) = opt(&config.options, "session.runner_protocol_version") {
        args.push("--protocol-version".to_owned());
        args.push(runner_ver.to_owned());
    }
    if opt(&config.options, "session.ignore_interrupt") == Some("true") {
        args.push("--ignore-interrupt".to_owned());
    }
    Ok(SessionPlan {
        command,
        args,
        env: Vec::new(),
        protocol_version: plan_version,
        bootstrap: Vec::new(),
    })
}

fn emit_with_mode(
    default_mode: SessionCapability,
    unstable_default: bool,
    request: &PhraseRequest,
) -> Result<PhraseOutput, Vec<Diagnostic>> {
    let mode = opt(&request.options, "session.mode").unwrap_or(match default_mode {
        SessionCapability::Live => "live",
        SessionCapability::Replay => "replay",
        SessionCapability::None => "none",
    });
    let program = Program::from_cbor(&request.program).map_err(|e| session_diag(e.to_string()))?;
    let mut selected_modules = match mode {
        "live" => program
            .modules
            .into_iter()
            .filter(|m| m.name == request.module)
            .collect::<Vec<_>>(),
        "replay" => {
            let mut repl_modules: Vec<_> = program
                .modules
                .into_iter()
                .filter(|m| m.name.starts_with("Repl."))
                .collect();
            repl_modules.sort_by(|a, b| a.name.cmp(&b.name));
            repl_modules
        }
        other => {
            return Err(session_diag(format!(
                "unsupported literal session mode `{other}`"
            )));
        }
    };
    if selected_modules.is_empty() {
        return Err(session_diag(format!(
            "phrase module `{}` not found in IR program",
            request.module
        )));
    }
    // Keep module order strictly deterministic.
    selected_modules.sort_by(|a, b| a.name.cmp(&b.name));
    let sub_program = Program {
        ir_version: program.ir_version,
        compiler: program.compiler,
        files: program.files,
        lang: program.lang,
        modules: selected_modules,
    };
    let unstable = unstable_default || opt(&request.options, "session.unstable") == Some("true");
    let nonce = if unstable {
        static COUNTER: AtomicU32 = AtomicU32::new(1);
        COUNTER.fetch_add(1, Ordering::Relaxed)
    } else {
        0
    };
    let payload = SessionArtifact {
        mode: mode.to_owned(),
        phrase_id: request.phrase_id,
        module: request.module.clone(),
        kind: kind_label(request.kind).to_owned(),
        entry: request.entry.clone(),
        is_task: request.is_task,
        exports: request.exports.clone(),
        program_cbor: sub_program.to_cbor(),
        nonce,
    };
    let mut bytes = Vec::new();
    ciborium::into_writer(&payload, &mut bytes).map_err(|e| session_diag(e.to_string()))?;
    let (id, path) = if mode == "replay" {
        (
            format!("replay:{}", request.phrase_id),
            format!("replay/session_p{}.cbor", request.phrase_id),
        )
    } else {
        (
            format!("chunk:{}", request.phrase_id),
            format!("chunks/p{}.cbor", request.phrase_id),
        )
    };
    Ok(PhraseOutput {
        artifacts: vec![Artifact {
            id,
            path: path.clone(),
            kind: ArtifactKind::Metadata,
            bytes,
        }],
        entry_artifact: path,
        entry_symbol: request.entry.clone(),
        diagnostics: Vec::new(),
    })
}

impl BackendSession for Literal {
    fn session_capability(&self) -> SessionCapability {
        SessionCapability::Live
    }

    fn session_open(&self, config: &SessionConfig) -> Result<SessionPlan, Vec<Diagnostic>> {
        open_with_mode(SessionCapability::Live, config)
    }

    fn session_emit_phrase(
        &self,
        request: &PhraseRequest,
    ) -> Result<PhraseOutput, Vec<Diagnostic>> {
        emit_with_mode(SessionCapability::Live, false, request)
    }
}

/// Configurable `Literal` wrapper for conformance tests exercising `live`,
/// `replay`, `none`, protocol mismatch, and determinism failure modes.
#[derive(Debug, Clone)]
pub struct LiteralSession {
    pub capability: SessionCapability,
    pub unstable: bool,
    pub protocol_version_override: Option<u32>,
}

impl LiteralSession {
    pub const fn live() -> Self {
        Self {
            capability: SessionCapability::Live,
            unstable: false,
            protocol_version_override: None,
        }
    }

    pub const fn replay() -> Self {
        Self {
            capability: SessionCapability::Replay,
            unstable: false,
            protocol_version_override: None,
        }
    }

    pub const fn none() -> Self {
        Self {
            capability: SessionCapability::None,
            unstable: false,
            protocol_version_override: None,
        }
    }
}

impl Backend for LiteralSession {
    fn describe(&self) -> Descriptor {
        Literal.describe()
    }
    fn check_target(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<TargetSupport, Vec<Diagnostic>> {
        Literal.check_target(request, inputs)
    }
    fn generate(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<BuildResult, Vec<Diagnostic>> {
        Literal.generate(request, inputs)
    }
    fn package_files(&self) -> Vec<String> {
        Literal.package_files()
    }
    fn packages(
        &self,
        files: &[ProjectFile],
        dependencies: &[command::Dependency],
        options: &[OptionValue],
    ) -> Packages {
        Literal.packages(files, dependencies, options)
    }
}

impl BackendSession for LiteralSession {
    fn session_capability(&self) -> SessionCapability {
        self.capability
    }

    fn session_open(&self, config: &SessionConfig) -> Result<SessionPlan, Vec<Diagnostic>> {
        let mut plan = open_with_mode(self.capability, config)?;
        if let Some(ver) = self.protocol_version_override {
            plan.protocol_version = ver;
        }
        Ok(plan)
    }

    fn session_emit_phrase(
        &self,
        request: &PhraseRequest,
    ) -> Result<PhraseOutput, Vec<Diagnostic>> {
        emit_with_mode(self.capability, self.unstable, request)
    }
}
