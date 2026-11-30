//! Backend-neutral REPL engine interface.
//!
//! Keeps the line loop and session commands independent of any execution
//! backend so VM and future JS/Lua/Go engines plug in behind one trait.

use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Duration;

use flick_core::repl::{PrintOptions, PrintableValue, ReplCompletion, SearchLimit};

use super::compare::ComparePlan;
use super::config::{RedefMode, ReplayEffectsPolicy};
use super::view::{CodeViewKind, CodeViewOptions};

/// Thread-safe handle querying live-session completions while the interactive
/// editor is waiting for input.
pub type CompletionHandle = Arc<dyn Fn(&str, u32, bool) -> Vec<ReplCompletion> + Send + Sync>;

/// Thread-safe handle triggering `:reload` from a background `--watch` thread.
pub type WatchReloadHandle = Arc<dyn Fn(ReloadMode) -> ReloadOutcome + Send + Sync>;

/// Mode for [`ReplEngine::reload`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReloadMode {
    /// Re-check changed modules and hot-swap compatible definitions in place.
    HotSwap,
    /// Perform a full reload, replaying accepted declarations and handlers.
    ForceFull,
}

/// Structured outcome of [`ReplEngine::reload`].
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(not(feature = "vm"), allow(dead_code))]
pub enum ReloadOutcome {
    /// No tracked project or `:load`ed file changed.
    Unchanged,
    /// Compatible changes were hot-swapped into the live session.
    HotSwapped { summary: String },
    /// A full reload completed and replayed session declarations.
    FullReloaded {
        summary: String,
        notices: Vec<String>,
    },
    /// At least one definition changed incompatibly; old definitions remain
    /// active until the user confirms a full reload.
    NeedsConfirmation { report: String },
    /// Compilation or reload error; previous loaded version remains active.
    Error {
        message: String,
        already_reported: bool,
    },
}

/// Wall-clock timing breakdown reported for the most recent evaluated phrase.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[allow(clippy::struct_field_names)]
pub struct PhraseTiming {
    pub elapsed_ms: u64,
    pub build_ms: Option<u64>,
    pub run_ms: Option<u64>,
}

/// Structured outcome returned by a [`ReplEngine`] for one command or phrase.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EngineResponse {
    /// Successful evaluation or command, with optional captured program stdout
    /// and optional formatted result line (such as `42 : Int`).
    Output {
        stdout: String,
        result: Option<String>,
    },
    /// A task failed with a typed Flick error; the session stays alive.
    TypedError { stdout: String, message: String },
    /// An expression performed an unhandled user effect.
    UnhandledEffect {
        stdout: String,
        effect: String,
        hint: String,
    },
    /// Evaluation was interrupted (Ctrl-C / `SIGINT`); scopes finalized cleanly.
    Interrupted { stdout: String },
    /// Compile diagnostic, invalid command, or runtime fault.
    Error { stdout: String, message: String },
}

/// Preview returned by [`ReplEngine::prepare_fix`] for `:fix` / `:fix!`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FixPreview {
    /// No failed phrase is recorded in the session.
    NothingToFix,
    /// The last failed phrase has no safe fixes (report explains why and lists any unsafe fixes).
    NoSafeFixes { report: String },
    /// Safe fixes produced `rewritten` along with a human-readable diff report.
    Ready { report: String, rewritten: String },
}

/// Shared interface for REPL execution backends.
pub trait ReplEngine {
    /// Evaluates one Flick declaration or expression phrase.
    fn eval(&mut self, input: &str, interrupt: Arc<AtomicBool>) -> EngineResponse;

    /// Installs a session-wide effect handler (`:handle <expr>`).
    fn handle(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse;

    /// Installs a session-wide service layer (`:provide <expr>`).
    fn provide(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse;

    /// Spawns a background task (`:bg <expr>`) and returns immediately.
    fn spawn_bg(&mut self, expr: &str) -> EngineResponse;

    /// Formats the currently tracked background jobs (`:jobs`).
    fn list_jobs(&self) -> Vec<String>;

    /// Stops background job `id` with scope finalization (`:kill <id>`).
    fn kill_job(&mut self, id: u64) -> EngineResponse;

    /// Checks the generalized type of `expr` without evaluating it (`:t <expr>`).
    fn type_of(&mut self, expr: &str) -> EngineResponse;

    /// Infers the kind of type expression `ty` without evaluating anything (`:k <type>`).
    fn kind_of(&mut self, ty: &str) -> EngineResponse;

    /// Describes a symbol, its definition site, shadowing, and instances (`:i <name>`).
    fn info_of(&mut self, name: &str) -> EngineResponse;

    /// Lists exports of `module` (or the current session when empty) (`:browse [Module]`).
    fn browse(&mut self, module: &str) -> EngineResponse;

    /// Renders documentation for `name` (`:doc <name>`).
    fn doc_of(&mut self, name: &str) -> EngineResponse;

    /// Searches visible interfaces by type signature or fuzzy name (`:search [--all] <query>`).
    fn search(&mut self, query: &str, limit: SearchLimit) -> EngineResponse;

    /// Renders generated code or IR/bytecode for a phrase without committing it
    /// (`:js`, `:go`, `:lua`, `:ir`, `:bc`).
    fn code_view(
        &mut self,
        kind: CodeViewKind,
        expr: &str,
        _options: CodeViewOptions,
    ) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: format!(
                "`{}` is not supported by this REPL engine (phrase `{expr}`)",
                kind.command()
            ),
        }
    }

    /// Computes a safe-fix preview for the most recent failed phrase (`:fix` / `:fix!`).
    fn prepare_fix(&self) -> FixPreview {
        FixPreview::NothingToFix
    }

    /// Updates value pretty-printing options (width, depth, color).
    fn set_print_options(&mut self, _options: PrintOptions) {}

    /// Updates the maximum byte length for one formatted REPL value.
    fn set_max_value_bytes(&mut self, _max_bytes: usize) {}

    /// Updates the per-phrase evaluation timeout (`None` disables timeouts).
    fn set_timeout(&mut self, _timeout: Option<Duration>) {}

    /// Updates the policy for re-executing non-serializable `let!` effects on replay backends.
    fn set_replay_effects(&mut self, _policy: ReplayEffectsPolicy) {}

    /// Updates plain-redefinition mode (`shadow` vs `hotswap`).
    fn set_redef_mode(&mut self, _mode: RedefMode) {}

    /// Returns the currently active plain-redefinition mode.
    #[allow(dead_code)]
    fn redef_mode(&self) -> RedefMode {
        RedefMode::Shadow
    }

    /// Notices emitted before/for the most recent phrase (e.g. non-data `let!` replay notices).
    fn replay_notices(&self) -> &[String] {
        &[]
    }

    /// Separate build and run timings reported for the most recent phrase, when available.
    #[allow(dead_code)]
    fn last_timing(&self) -> Option<PhraseTiming> {
        None
    }

    /// Reports the currently active backend name (`:backend` with no arguments).
    #[allow(clippy::unnecessary_literal_bound)]
    fn backend_name(&self) -> &str {
        "vm"
    }

    /// Switches the active execution backend (`:backend <name>`).
    fn switch_backend(&mut self, name: &str) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: format!("switching to backend `{name}` is not supported by this REPL host"),
        }
    }

    /// Optional diagnostic detail for the most recent [`EngineResponse::Interrupted`]
    /// (for example, when an unresponsive runner was killed after its grace period).
    fn interrupt_note(&self) -> Option<&str> {
        None
    }

    /// Probes `expr` against the active session and builds a [`ComparePlan`] for `:compare`.
    fn prepare_compare(&mut self, _expr: &str) -> Result<ComparePlan, String> {
        Err("`:compare` is not supported by this REPL engine".to_owned())
    }

    /// Takes the structured [`PrintableValue`] produced by the most recent expression evaluation.
    fn take_last_printable(&mut self) -> Option<PrintableValue> {
        None
    }

    /// Compares an expression across available or selected backends (`:compare`).
    fn compare(&mut self, _args: &str, _interrupt: Arc<AtomicBool>) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: "`:compare` is not supported by this REPL host".to_owned(),
        }
    }

    /// Completes a pending REPL input at UTF-8 byte offset `at` against the live session.
    #[cfg_attr(not(feature = "vm"), allow(dead_code))]
    fn complete(&self, _input: &str, _at: u32, _dotted: bool) -> Vec<ReplCompletion> {
        Vec::new()
    }

    /// Returns a thread-safe handle for querying live-session completions while
    /// the interactive editor is reading the next line.
    fn completion_handle(&self) -> Option<CompletionHandle> {
        None
    }

    /// Checks and loads a `.fl` file into the live session (`:load <file>`).
    fn load_file(&mut self, path: &str) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: format!("`:load {path}` is not supported by this REPL engine"),
        }
    }

    /// Re-checks changed project/`:load`ed modules and hot-swaps compatible
    /// definitions (`:reload` / `:reload!` / `--watch`).
    fn reload(&mut self, _mode: ReloadMode) -> ReloadOutcome {
        ReloadOutcome::Error {
            message: "`:reload` is not supported by this REPL engine".to_owned(),
            already_reported: false,
        }
    }

    /// Focuses a loaded module's scope including non-exported names (`:module <M>`),
    /// or clears focus when `module` is empty, `"-"`, or `"Repl"`.
    fn set_module(&mut self, module: &str) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: format!("`:module {module}` is not supported by this REPL engine"),
        }
    }

    /// Returns the currently focused `:module <M>` name, if any.
    fn active_module(&self) -> Option<String> {
        None
    }

    /// Returns file paths currently tracked by this session (for `--watch`).
    fn tracked_watch_paths(&self) -> Vec<PathBuf> {
        Vec::new()
    }

    /// Returns a thread-safe handle for triggering background `--watch` reloads.
    fn watch_reload_handle(&self) -> Option<WatchReloadHandle> {
        None
    }

    /// Hot-swaps an existing definition in place (`:redef <decl> [with <fn>]`).
    fn redef(&mut self, decl: &str) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: format!("`:redef {decl}` is not supported by this REPL engine"),
        }
    }

    /// Migrates a live state cell atomically (`:migrate <cell> <fn>`).
    fn migrate(&mut self, cell: &str, expr: &str) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: format!("`:migrate {cell} {expr}` is not supported by this REPL engine"),
        }
    }

    /// Optional one-line startup banner or warning produced when auto-loading a project.
    fn take_startup_notice(&mut self) -> Option<String> {
        None
    }

    /// Stops any running background jobs and verifies clean teardown.
    fn shutdown(&mut self) -> Result<(), String>;
}
