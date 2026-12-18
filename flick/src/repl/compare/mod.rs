//! Cross-backend phrase comparison (`:compare [--backends ...] [--pure] <expr>`).

mod deps;
pub mod format;
pub mod history;
pub mod literal;
pub mod parse;
#[cfg(test)]
mod tests;

#[cfg(feature = "vm")]
use std::env;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::{Duration, Instant};

use flick_backend::session::SessionCapability;
use flick_core::repl::{PrintOptions, PrintableValue};
use flick_core::types::Type;
#[cfg(feature = "vm")]
use flick_vm::runtime::Runtime;

use super::backend_engine::BackendReplEngine;
#[cfg(feature = "vm")]
use super::backend_prepare::attach_graph;
use super::backend_switch::BackendResolver;
use super::config::ProjectContext;
use super::engine::{EngineResponse, ReplEngine};
#[cfg(feature = "vm")]
use super::vm_engine::VmReplEngine;

/// Candidate component backend names probed during default `:compare` discovery.
const DEFAULT_COMPONENT_BACKENDS: &[&str] = &["js", "go"];

/// One ordered preamble phrase replayed onto each comparison backend.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PreambleStep {
    Decl(String),
    Handle(String),
    Provide(String),
    Redef(String),
}

/// Checked execution plan built from the active session before spawning
/// comparison backends.
#[derive(Debug, Clone)]
pub struct ComparePlan {
    pub expr: String,
    pub is_effectful: bool,
    pub all_effects: Vec<String>,
    pub display_ty: Option<Type>,
    pub preamble: Vec<PreambleStep>,
}

/// Evaluation outcome for one backend row in `:compare`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompareOutcome {
    Value {
        value: PrintableValue,
        formatted: String,
    },
    TypedError(String),
    UnhandledEffect(String),
    Interrupted,
    Error(String),
}

/// One aligned row in the `:compare` table.
#[derive(Debug, Clone)]
pub struct CompareRow {
    pub backend: String,
    pub outcome: CompareOutcome,
    pub stdout: String,
    pub elapsed_ms: u64,
    pub build_ms: Option<u64>,
    pub run_ms: Option<u64>,
}

/// Configuration passed from [`super::backend_switch::SwitchingReplEngine`] into
/// [`run_compare`].
pub struct CompareConfig {
    #[cfg(feature = "vm")]
    pub runtime: Result<Runtime, String>,
    pub print_options: PrintOptions,
    pub max_value_bytes: usize,
    pub timeout: Option<Duration>,
    #[cfg_attr(not(feature = "vm"), allow(dead_code))]
    pub project_context: Option<ProjectContext>,
}

enum TargetBackend {
    #[cfg(feature = "vm")]
    Vm(Box<VmReplEngine>),
    Component {
        name: String,
        engine: Box<BackendReplEngine>,
    },
}

/// Executes `:compare <args>` against the active engine's session state and all
/// selected (or auto-discovered) backends.
pub fn run_compare(
    active: &mut dyn ReplEngine,
    resolver: &mut BackendResolver,
    args_str: &str,
    config: &CompareConfig,
    interrupt: &Arc<AtomicBool>,
) -> EngineResponse {
    let args = match parse::parse_compare_args(args_str) {
        Ok(args) => args,
        Err(message) => {
            return EngineResponse::Error {
                stdout: String::new(),
                message,
            };
        }
    };

    let plan = match active.prepare_compare(&args.expr) {
        Ok(plan) => plan,
        Err(message) => {
            return EngineResponse::Error {
                stdout: String::new(),
                message,
            };
        }
    };

    if args.pure && plan.is_effectful {
        let effects = if plan.all_effects.is_empty() {
            "effects".to_owned()
        } else {
            plan.all_effects.join(", ")
        };
        return EngineResponse::Error {
            stdout: String::new(),
            message: format!("cannot compare with `--pure`: expression performs {effects}"),
        };
    }

    let targets = match open_targets(args.backends.as_deref(), resolver, config) {
        Ok(targets) => targets,
        Err(message) => {
            return EngineResponse::Error {
                stdout: String::new(),
                message,
            };
        }
    };

    let mut rows = Vec::with_capacity(targets.len());
    for target in targets {
        rows.push(execute_target(target, &plan, interrupt));
    }

    let (table, agreed) = format::render_compare_table(&rows, &plan, config.print_options.color);
    if agreed {
        EngineResponse::Output {
            stdout: String::new(),
            result: Some(table),
        }
    } else {
        EngineResponse::Error {
            stdout: table,
            message: "backends disagreed".to_owned(),
        }
    }
}

fn open_targets(
    explicit: Option<&[String]>,
    resolver: &mut BackendResolver,
    config: &CompareConfig,
) -> Result<Vec<TargetBackend>, String> {
    let mut targets = Vec::new();
    if let Some(names) = explicit {
        for name in names {
            targets.push(open_one_target(name, resolver, config)?);
        }
        return Ok(targets);
    }

    #[cfg(feature = "vm")]
    {
        targets.push(open_vm_target(config)?);
    }
    for &name in DEFAULT_COMPONENT_BACKENDS {
        if let Ok(mut engine) = resolver(name, config.print_options) {
            if matches!(
                engine.capability(),
                SessionCapability::Live | SessionCapability::Replay
            ) {
                configure_backend(&mut engine, config);
                targets.push(TargetBackend::Component {
                    name: name.to_owned(),
                    engine,
                });
            } else {
                let _ = engine.shutdown();
            }
        }
    }

    if targets.is_empty() {
        return Err("no comparison backends are available".to_owned());
    }
    Ok(targets)
}

fn open_one_target(
    name: &str,
    resolver: &mut BackendResolver,
    config: &CompareConfig,
) -> Result<TargetBackend, String> {
    if name == "vm" {
        #[cfg(feature = "vm")]
        {
            return open_vm_target(config);
        }
        #[cfg(not(feature = "vm"))]
        {
            return Err("backend `vm` is unavailable: built without VM support".to_owned());
        }
    }
    let mut engine = resolver(name, config.print_options)
        .map_err(|err| format!("backend `{name}` is unavailable: {err}"))?;
    if !matches!(
        engine.capability(),
        SessionCapability::Live | SessionCapability::Replay
    ) {
        let _ = engine.shutdown();
        return Err(format!(
            "backend `{name}` does not support REPL sessions (capability: none)"
        ));
    }
    configure_backend(&mut engine, config);
    Ok(TargetBackend::Component {
        name: name.to_owned(),
        engine,
    })
}

#[cfg(feature = "vm")]
fn open_vm_target(config: &CompareConfig) -> Result<TargetBackend, String> {
    let runtime = config.runtime.clone()?;
    let mut vm = if let Some(mut ctx) = config.project_context.clone() {
        ctx.runtime = runtime;
        VmReplEngine::with_project(config.print_options, ctx)
    } else {
        let mut vm = VmReplEngine::with_print_options(config.print_options);
        vm.host.session_mut().set_runtime(runtime);
        // phrases see what the project declares, or outside one `std` with its
        // prelude, as the other backends' sessions do
        if let Ok(dir) = env::current_dir() {
            attach_graph(&mut vm.session, &dir);
        }
        vm
    };
    vm.set_max_value_bytes(config.max_value_bytes);
    vm.set_timeout(config.timeout);
    Ok(TargetBackend::Vm(Box::new(vm)))
}

fn configure_backend(engine: &mut BackendReplEngine, config: &CompareConfig) {
    engine.set_print_options(config.print_options);
    engine.set_max_value_bytes(config.max_value_bytes);
    engine.set_timeout(config.timeout);
}

fn execute_target(
    target: TargetBackend,
    plan: &ComparePlan,
    interrupt: &Arc<AtomicBool>,
) -> CompareRow {
    match target {
        #[cfg(feature = "vm")]
        TargetBackend::Vm(mut vm) => {
            let row = run_plan_on_engine("vm", vm.as_mut(), plan, interrupt);
            let _ = vm.shutdown();
            row
        }
        TargetBackend::Component { name, mut engine } => {
            let row = run_plan_on_engine(&name, engine.as_mut(), plan, interrupt);
            let _ = engine.shutdown();
            row
        }
    }
}

fn run_plan_on_engine(
    backend_name: &str,
    engine: &mut dyn ReplEngine,
    plan: &ComparePlan,
    interrupt: &Arc<AtomicBool>,
) -> CompareRow {
    let owned_steps;
    let steps: &[PreambleStep] = if !engine.supports_redef()
        && plan
            .preamble
            .iter()
            .any(|s| matches!(s, PreambleStep::Redef(_)))
    {
        owned_steps = super::recovery::flatten_redef_preamble(&plan.preamble);
        &owned_steps
    } else {
        &plan.preamble
    };

    for step in steps {
        let resp = match step {
            PreambleStep::Decl(src) => engine.eval(src, Arc::clone(interrupt)),
            PreambleStep::Handle(src) => engine.handle(src, Arc::clone(interrupt)),
            PreambleStep::Provide(src) => engine.provide(src, Arc::clone(interrupt)),
            PreambleStep::Redef(src) => engine.redef(src),
        };
        if let Some(err_row) = preamble_failure_row(backend_name, resp) {
            return err_row;
        }
    }

    let started = Instant::now();
    let response = engine.eval(&plan.expr, Arc::clone(interrupt));
    let wall_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
    let timing = engine.last_timing();
    let printable = engine.take_last_printable();

    let (outcome, stdout) = match response {
        EngineResponse::Output { stdout, result } => {
            let formatted = result.unwrap_or_else(|| "()".to_owned());
            let value = printable.unwrap_or(PrintableValue::Unit);
            (CompareOutcome::Value { value, formatted }, stdout)
        }
        EngineResponse::TypedError { stdout, message } => {
            (CompareOutcome::TypedError(message), stdout)
        }
        EngineResponse::UnhandledEffect { stdout, hint, .. } => {
            (CompareOutcome::UnhandledEffect(hint), stdout)
        }
        EngineResponse::Interrupted { stdout } => (CompareOutcome::Interrupted, stdout),
        EngineResponse::Error { stdout, message } => (CompareOutcome::Error(message), stdout),
    };

    CompareRow {
        backend: backend_name.to_owned(),
        outcome,
        stdout,
        elapsed_ms: timing.map_or(wall_ms, |t| t.elapsed_ms),
        build_ms: timing.and_then(|t| t.build_ms),
        run_ms: timing.and_then(|t| t.run_ms),
    }
}

fn preamble_failure_row(backend_name: &str, resp: EngineResponse) -> Option<CompareRow> {
    match resp {
        EngineResponse::Output { .. } => None,
        EngineResponse::TypedError { stdout, message } => Some(CompareRow {
            backend: backend_name.to_owned(),
            outcome: CompareOutcome::TypedError(message),
            stdout,
            elapsed_ms: 0,
            build_ms: None,
            run_ms: None,
        }),
        EngineResponse::UnhandledEffect { stdout, hint, .. } => Some(CompareRow {
            backend: backend_name.to_owned(),
            outcome: CompareOutcome::UnhandledEffect(hint),
            stdout,
            elapsed_ms: 0,
            build_ms: None,
            run_ms: None,
        }),
        EngineResponse::Interrupted { stdout } => Some(CompareRow {
            backend: backend_name.to_owned(),
            outcome: CompareOutcome::Interrupted,
            stdout,
            elapsed_ms: 0,
            build_ms: None,
            run_ms: None,
        }),
        EngineResponse::Error { stdout, message } => Some(CompareRow {
            backend: backend_name.to_owned(),
            outcome: CompareOutcome::Error(message),
            stdout,
            elapsed_ms: 0,
            build_ms: None,
            run_ms: None,
        }),
    }
}
