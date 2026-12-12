//! Dynamic host probing and Wasmtime dispatch for optional `flick:backend/session@0.1.0`.

use flick_wasmtime_host::{Cancellation, describe_trap, prepare};
use wasmtime::component::{Component, HasSelf, Linker};
use wasmtime::{Engine, Store};

use super::component::{Budget, State, bindings as core_bindings};
use crate::session::{
    PhraseKind, PhraseOutput, PhraseRequest, PriorPhrase, SessionCapability, SessionConfig,
    SessionPlan,
};
use crate::{
    Artifact, ArtifactKind, BackendPin, DeclaredInputs, Diagnostic, OptionValue, Profile,
    RuntimeDependency, Severity, Span, Toolchain,
};

#[allow(clippy::all, clippy::pedantic)]
pub mod bindings {
    wasmtime::component::bindgen!({
        world: "repl-session",
        path: "wit",
        imports: { default: trappable },
        with: {
            "flick:backend/types@0.1.0": super::core_bindings::flick::backend::types,
            "flick:command/types@0.1.0": super::core_bindings::flick::command::types,
        },
    });
}

use bindings::exports::flick::backend::session as ws;
use core_bindings::flick::backend::types as wt;

/// Returns `true` when `component` exports `flick:backend/session@<VERSION>`.
pub(super) fn supports_session(component: &Component, engine: &Engine) -> bool {
    let expected = format!("flick:backend/session@{}", crate::VERSION);
    component
        .component_type()
        .exports(engine)
        .any(|(name, _)| name == expected)
}

/// Builds a Wasmtime linker for `world session` if `component` exports `session`.
pub(super) fn build_linker(
    engine: &Engine,
    component: &Component,
) -> Result<Option<Linker<State>>, String> {
    if !supports_session(component, engine) {
        return Ok(None);
    }
    let mut linker = Linker::new(engine);
    linker.allow_shadowing(true);
    linker
        .define_unknown_imports_as_traps(component)
        .map_err(|e| e.to_string())?;
    core_bindings::Backend::add_to_linker::<State, HasSelf<State>>(&mut linker, |s| s)
        .map_err(|e| e.to_string())?;
    Ok(Some(linker))
}

pub(super) fn call_session<T>(
    component: &Component,
    linker: &Linker<State>,
    state: State,
    budget: Budget,
    cancellation: &Cancellation,
    call: impl FnOnce(&bindings::ReplSession, &mut Store<State>) -> wasmtime::Result<T>,
) -> Result<T, String> {
    let mut store = Store::new(component.engine(), state);
    store.limiter(|s| &mut s.limits);
    prepare(&mut store, budget.fuel, budget.output).map_err(|e| describe_trap(&e))?;
    let _active = cancellation.enter(&mut store)?;
    let instance = bindings::ReplSession::instantiate(&mut store, component, linker)
        .map_err(|e| describe_trap(&e))?;
    let result = call(&instance, &mut store).map_err(|e| {
        store
            .data()
            .violation
            .clone()
            .unwrap_or_else(|| describe_trap(&e))
    })?;
    if let Some(violation) = store.data().violation.as_ref() {
        return Err(violation.clone());
    }
    Ok(result)
}

pub(super) fn capability_from_wire(cap: ws::SessionCapability) -> SessionCapability {
    match cap {
        ws::SessionCapability::Live => SessionCapability::Live,
        ws::SessionCapability::Replay => SessionCapability::Replay,
        ws::SessionCapability::None => SessionCapability::None,
    }
}

pub(super) fn config_to_wire(c: &SessionConfig) -> ws::SessionConfig {
    ws::SessionConfig {
        backend: pin_to_wire(&c.backend),
        environment: wt::Environment {
            backend: c.environment.backend.clone(),
            platform: c.environment.platform.clone(),
        },
        tags: c.tags.clone(),
        profile: match c.profile {
            Profile::Debug => wt::Profile::Debug,
            Profile::Release => wt::Profile::Release,
        },
        options: c.options.iter().map(opt_to_wire).collect(),
        toolchains: c.toolchains.iter().map(toolchain_to_wire).collect(),
        runtime_dependencies: c.runtime_dependencies.iter().map(rt_dep_to_wire).collect(),
        protocol_version: c.protocol_version,
    }
}

pub(super) fn plan_from_wire(p: ws::SessionPlan) -> SessionPlan {
    SessionPlan {
        command: p.command,
        args: p.args,
        env: p.env.into_iter().map(opt_from_wire).collect(),
        protocol_version: p.protocol_version,
        bootstrap: p.bootstrap.into_iter().map(artifact_from_wire).collect(),
    }
}

pub(super) fn phrase_request_to_wire(r: &PhraseRequest) -> ws::PhraseRequest {
    ws::PhraseRequest {
        backend: pin_to_wire(&r.backend),
        phrase_id: r.phrase_id,
        module: r.module.clone(),
        kind: match r.kind {
            PhraseKind::Expression => ws::PhraseKind::Expression,
            PhraseKind::Declaration => ws::PhraseKind::Declaration,
            PhraseKind::LetBang => ws::PhraseKind::LetBang,
        },
        entry: r.entry.clone(),
        is_task: r.is_task,
        show_entry: r.show_entry.clone(),
        exports: r.exports.clone(),
        program: r.program.clone(),
        prior_phrases: r.prior_phrases.iter().map(prior_to_wire).collect(),
        options: r.options.iter().map(opt_to_wire).collect(),
    }
}

pub(super) fn phrase_output_from_wire(o: ws::PhraseOutput) -> PhraseOutput {
    PhraseOutput {
        artifacts: o.artifacts.into_iter().map(artifact_from_wire).collect(),
        entry_artifact: o.entry_artifact,
        entry_symbol: o.entry_symbol,
        diagnostics: diagnostics_from_wire(o.diagnostics),
    }
}

pub(super) fn diagnostics_from_wire(ds: Vec<wt::Diagnostic>) -> Vec<Diagnostic> {
    ds.into_iter()
        .map(|d| Diagnostic {
            code: d.code,
            severity: match d.severity {
                wt::Severity::Error => Severity::Error,
                wt::Severity::Warning => Severity::Warning,
                wt::Severity::Note => Severity::Note,
            },
            message: d.message,
            span: d.span.map(|s| Span {
                file: s.file,
                start: s.start,
                end: s.end,
            }),
            notes: d.notes,
        })
        .collect()
}

fn pin_to_wire(p: &BackendPin) -> wt::BackendPin {
    wt::BackendPin {
        identity: wt::BackendId {
            id: p.identity.id.clone(),
            version: p.identity.version.clone(),
        },
        sha256: p.sha256.clone(),
    }
}

fn opt_to_wire(o: &OptionValue) -> wt::OptionValue {
    wt::OptionValue {
        key: o.key.clone(),
        value: o.value.clone(),
    }
}

fn opt_from_wire(o: wt::OptionValue) -> OptionValue {
    OptionValue {
        key: o.key,
        value: o.value,
    }
}

fn toolchain_to_wire(t: &Toolchain) -> wt::Toolchain {
    wt::Toolchain {
        id: t.id.clone(),
        version: t.version.clone(),
        sha256: t.sha256.clone(),
    }
}

fn rt_dep_to_wire(d: &RuntimeDependency) -> wt::RuntimeDependency {
    wt::RuntimeDependency {
        package: d.package.clone(),
        version: d.version.clone(),
        sha256: d.sha256.clone(),
    }
}

fn prior_to_wire(p: &PriorPhrase) -> ws::PriorPhrase {
    ws::PriorPhrase {
        id: p.id,
        module: p.module.clone(),
        exports: p.exports.clone(),
        artifact_path: p.artifact_path.clone(),
        interface: p.interface.clone(),
    }
}

fn artifact_from_wire(a: wt::Artifact) -> Artifact {
    Artifact {
        id: a.id,
        path: a.path,
        kind: match a.kind {
            wt::ArtifactKind::Source => ArtifactKind::Source,
            wt::ArtifactKind::SourceMap => ArtifactKind::SourceMap,
            wt::ArtifactKind::Declaration => ArtifactKind::Declaration,
            wt::ArtifactKind::Object => ArtifactKind::Object,
            wt::ArtifactKind::Executable => ArtifactKind::Executable,
            wt::ArtifactKind::Resource => ArtifactKind::Resource,
            wt::ArtifactKind::Metadata => ArtifactKind::Metadata,
        },
        bytes: a.bytes,
    }
}

pub(super) fn call_capability(
    component: &Component,
    linker: Option<&Linker<State>>,
    budget: Budget,
    cancellation: &Cancellation,
) -> SessionCapability {
    let Some(linker) = linker else {
        return SessionCapability::None;
    };
    let Ok(mut no_inputs) = DeclaredInputs::new(&[], |_| None) else {
        return SessionCapability::None;
    };
    let Ok(state) = State::new(None, &mut no_inputs, budget, cancellation) else {
        return SessionCapability::None;
    };
    match call_session(
        component,
        linker,
        state,
        budget,
        cancellation,
        |i, store| i.flick_backend_session().call_capability(store),
    ) {
        Ok(cap) => capability_from_wire(cap),
        Err(_) => SessionCapability::None,
    }
}

pub(super) fn call_open(
    component: &Component,
    linker: Option<&Linker<State>>,
    pin: &BackendPin,
    budget: Budget,
    cancellation: &Cancellation,
    config: &SessionConfig,
) -> Result<SessionPlan, Vec<Diagnostic>> {
    let Some(linker) = linker else {
        return Err(vec![Diagnostic {
            code: "P012".into(),
            severity: Severity::Error,
            message: format!(
                "backend `{}` does not export `flick:backend/session@{}`",
                pin.identity.id,
                crate::VERSION
            ),
            span: None,
            notes: vec![],
        }]);
    };
    if config.backend != *pin {
        return Err(session_failure(
            pin,
            "session open",
            "session config backend pin differs from the loaded component",
        ));
    }
    let mut no_inputs =
        DeclaredInputs::new(&[], |_| None).map_err(|e| session_failure(pin, "session open", &e))?;
    let state = State::new(None, &mut no_inputs, budget, cancellation)
        .map_err(|e| session_failure(pin, "session open", &e))?;
    let wire = config_to_wire(config);
    match call_session(
        component,
        linker,
        state,
        budget,
        cancellation,
        |i, store| i.flick_backend_session().call_open(store, &wire),
    ) {
        Ok(Ok(plan)) => Ok(plan_from_wire(plan)),
        Ok(Err(diags)) => Err(diagnostics_from_wire(diags)),
        Err(err) => Err(session_failure(pin, "session open", &err)),
    }
}

pub(super) fn call_emit_phrase(
    component: &Component,
    linker: Option<&Linker<State>>,
    pin: &BackendPin,
    budget: Budget,
    cancellation: &Cancellation,
    request: &PhraseRequest,
) -> Result<PhraseOutput, Vec<Diagnostic>> {
    let Some(linker) = linker else {
        return Err(vec![Diagnostic {
            code: "P012".into(),
            severity: Severity::Error,
            message: format!(
                "backend `{}` does not export `flick:backend/session@{}`",
                pin.identity.id,
                crate::VERSION
            ),
            span: None,
            notes: vec![],
        }]);
    };
    if request.backend != *pin {
        return Err(session_failure(
            pin,
            "session emit-phrase",
            "request backend pin differs from the loaded component",
        ));
    }
    let mut no_inputs = DeclaredInputs::new(&[], |_| None)
        .map_err(|e| session_failure(pin, "session emit-phrase", &e))?;
    let state = State::new(None, &mut no_inputs, budget, cancellation)
        .map_err(|e| session_failure(pin, "session emit-phrase", &e))?;
    let wire = phrase_request_to_wire(request);
    match call_session(
        component,
        linker,
        state,
        budget,
        cancellation,
        |i, store| i.flick_backend_session().call_emit_phrase(store, &wire),
    ) {
        Ok(Ok(out)) => Ok(phrase_output_from_wire(out)),
        Ok(Err(diags)) => Err(diagnostics_from_wire(diags)),
        Err(err) => Err(session_failure(pin, "session emit-phrase", &err)),
    }
}

fn session_failure(pin: &BackendPin, phase: &str, error: &str) -> Vec<Diagnostic> {
    vec![Diagnostic {
        code: "P013".into(),
        severity: Severity::Error,
        message: format!(
            "backend {}@{}#{} {phase}: {error}",
            pin.identity.id, pin.identity.version, pin.sha256
        ),
        span: None,
        notes: vec![],
    }]
}
