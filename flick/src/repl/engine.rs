//! Backend-neutral REPL engine interface.
//!
//! Keeps the line loop and session commands independent of any execution
//! backend so VM and component engines plug in behind one trait.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::sync::mpsc::Sender;
use std::time::Duration;

use flick_core::repl::{
    CheckedBuffer, DependencyQuery, PrintOptions, PrintableValue, ProjectRevision, ReplCompletion,
    SearchLimit,
};

#[cfg(feature = "vm")]
use super::bytecode::BytecodeView;
use super::compare::ComparePlan;
use super::config::{RedefMode, ReplayEffectsPolicy};
use super::debug_command::{DebugCommand, NEEDS_VM};
pub use super::engine_types::{
    CompletionHandle, EngineResponse, FixPreview, PhraseTiming, ReloadMode, ReloadOutcome,
    StructuredDiag, WatchReloadHandle, extract_structured_diags_with_sources, severity_name,
};
use super::recovery::CommittedPhrase;
use super::view::{CodeViewKind, CodeViewOptions};
use super::watches::{WatchOp, WatchReply};

fn unavailable(backend: &str) -> EngineResponse {
    EngineResponse::Error {
        stdout: String::new(),
        message: format!("not available on {backend}"),
    }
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

    /// Answers `:deps`, `:dependents` or `:impact` about the value `name`.
    fn dependencies(&mut self, query: DependencyQuery, name: &str) -> EngineResponse {
        let _ = name;
        EngineResponse::Error {
            stdout: String::new(),
            message: format!(
                "`{}` is not supported by the {} REPL engine",
                query.command(),
                self.backend_name()
            ),
        }
    }

    /// Lists exports of `module` (or the current session when empty) (`:browse [Module]`).
    fn browse(&mut self, module: &str) -> EngineResponse;

    /// Lists visible names and namespaces, optionally filtered (`:ls [prefix]`).
    fn list_scope(&mut self, query: &str) -> EngineResponse;

    /// Renders documentation for `name` (`:doc <name>`).
    fn doc_of(&mut self, name: &str) -> EngineResponse;

    /// Searches visible interfaces by type signature or fuzzy name (`:search [--all] <query>`).
    fn search(&mut self, query: &str, limit: SearchLimit) -> EngineResponse;

    /// Renders generated code or IR/bytecode for a phrase without committing it
    /// (`:js`, `:go`, `:ir`, `:bc`).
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

    /// Compiles a read-only structured bytecode view for the terminal.
    #[cfg(feature = "vm")]
    fn inspect_bytecode(
        &mut self,
        _phrase: &str,
        _options: CodeViewOptions,
    ) -> Result<BytecodeView, String> {
        Err("bytecode inspection is unavailable on this REPL engine".to_owned())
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

    /// Whether this engine calls [`notify_execution_start`] once compilation
    /// and lowering finish, deferring the `:set timeout` deadline until runtime
    /// execution begins.
    #[cfg_attr(not(any(feature = "vm", test)), allow(dead_code))]
    fn defers_timeout_until_execution(&self) -> bool {
        false
    }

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

    /// Reports the currently active backend name.
    #[allow(clippy::unnecessary_literal_bound)]
    fn backend_name(&self) -> &str {
        "vm"
    }

    /// Lists available REPL engines, their session mode (`live`/`replay`),
    /// versions, and marks the current one (`:backend` with no arguments).
    fn list_backends(&self) -> String {
        self.backend_name().to_owned()
    }

    /// Switches the active execution backend (`:backend <name>`).
    fn switch_backend(&mut self, name: &str) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: format!("switching to backend `{name}` is not supported by this REPL host"),
        }
    }

    /// Restarts the active execution backend and restores the session under the
    /// unified 3-step policy (`:restart`).
    fn restart(&mut self) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: "`:restart` is not supported by this REPL host".to_owned(),
        }
    }

    /// Re-runs a recorded phrase by its 1-based phrase number (`:rerun <N>`).
    fn rerun(&mut self, phrase_id: usize, _interrupt: Arc<AtomicBool>) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: format!("`:rerun {phrase_id}` is not supported by this REPL host"),
        }
    }

    /// Takes metadata for the most recently committed phrase for the host session log.
    fn take_last_committed_phrase(&mut self) -> Option<CommittedPhrase> {
        None
    }

    /// Replays an import or declaration during session restore. Returns `Ok(true)`
    /// when executed on the runtime, `Ok(false)` when purely typechecked as tainted
    /// by an earlier lost binding, or `Err` on compilation failure.
    fn replay_declaration(
        &mut self,
        _original_phrase_id: usize,
        source: &str,
    ) -> Result<bool, String> {
        let interrupt = Arc::new(AtomicBool::new(false));
        match self.eval(source, interrupt) {
            EngineResponse::Output { .. } => Ok(true),
            EngineResponse::TypedError { message, .. } | EngineResponse::Error { message, .. } => {
                Err(message)
            }
            EngineResponse::UnhandledEffect { hint, .. } => Err(hint),
            EngineResponse::Interrupted { .. } => Err("interrupted".to_owned()),
        }
    }

    /// Registers a non-data `let!` phrase purely in the type environment during
    /// restore so `:t` and completion keep its bindings while marking them lost.
    fn restore_lost_let_bang(
        &mut self,
        _original_phrase_id: usize,
        _source: &str,
        _reasons: &BTreeMap<String, String>,
    ) -> Result<(), String> {
        Ok(())
    }

    /// Active directly-lost `let!` binding names in the current session.
    fn lost_binding_names(&self) -> Vec<String> {
        Vec::new()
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
            diagnostics: Vec::new(),
            message: "`:reload` is not supported by this REPL engine".to_owned(),
            already_reported: false,
        }
    }

    /// Pins, lists or unpins pure project expressions (`:watch`,
    /// `:watches`, `:unwatch`); accepted reloads refresh them.
    fn watch(&mut self, _op: WatchOp, _interrupt: Arc<AtomicBool>) -> WatchReply {
        WatchReply::Refused(format!(
            "`:watch` is not supported by the {} REPL engine",
            self.backend_name()
        ))
    }

    /// Returns the currently accepted project/`:load` revision (`0` when no
    /// project or file has been accepted).
    #[allow(dead_code)]
    fn project_revision(&self) -> ProjectRevision {
        ProjectRevision::NONE
    }

    /// Checks an unsaved buffer as the module file at `path` against the
    /// accepted project revision, committing and running nothing.
    fn check_buffer(&mut self, _path: &Path, _text: &str) -> Result<CheckedBuffer, String> {
        Err(format!(
            "checking a buffer is not supported by the {} REPL engine",
            self.backend_name()
        ))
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

    /// Returns `true` when this engine natively supports live `:redef` swaps.
    fn supports_redef(&self) -> bool {
        false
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

    /// Resolves a user-supplied `:load <path>` against the active project root
    /// and launch working directory.
    fn resolve_load_path(&self, path: &Path) -> PathBuf {
        path.to_path_buf()
    }

    /// Optional one-line startup banner or warning produced when auto-loading a project.
    fn take_startup_notice(&mut self) -> Option<String> {
        None
    }

    /// Optional startup error diagnostic `(rendered, fatal)` produced when
    /// project manifest discovery or initial project compilation failed.
    fn take_startup_error(&mut self) -> Option<(String, bool)> {
        None
    }

    /// Measures wall time (and VM counts or replay build/run split) for an expression (`:time`).
    fn measure_time(&mut self, _args: &str, _interrupt: Arc<AtomicBool>) -> EngineResponse {
        unavailable(self.backend_name())
    }

    /// Runs the project's tests as the accepted revision has them (`:test`).
    fn run_tests(&mut self, _args: &str, _interrupt: Arc<AtomicBool>) -> EngineResponse {
        unavailable(self.backend_name())
    }

    /// Measures exact Reference VM heap allocations, frees, FBIP reuse, RC ops, and peak live objects (`:alloc`).
    fn measure_alloc(&mut self, _args: &str, _interrupt: Arc<AtomicBool>) -> EngineResponse {
        unavailable(self.backend_name())
    }

    /// Runs a deterministic VM instruction-interval stack profile (`:profile`).
    fn measure_profile(&mut self, _args: &str, _interrupt: Arc<AtomicBool>) -> EngineResponse {
        unavailable(self.backend_name())
    }

    /// Synthesizes a standalone `.fl` module from committed session declarations
    /// and `let!` phrases (`:save`).
    fn render_saved_module(&mut self, _module_name: &str) -> Result<String, String> {
        Err(format!(
            "`:save` is not supported on {}",
            self.backend_name()
        ))
    }

    /// Returns the source of committed phrase `phrase_id` (or the last phrase when `None`) for `:edit`.
    fn phrase_source(&self, _phrase_id: Option<usize>) -> Option<String> {
        None
    }

    /// Saves the live VM session image to `path` (`:image save <path.fvm>`).
    fn save_image(&mut self, _path: &Path) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: format!(
                "`:image` is only available on vm (active backend: {})",
                self.backend_name()
            ),
        }
    }

    /// Loads a VM session image from `path` (`:image load <path.fvm>`).
    fn load_image(&mut self, _path: &Path) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: format!(
                "`:image` is only available on vm (active backend: {})",
                self.backend_name()
            ),
        }
    }

    /// Structured compile diagnostics from the most recent `eval` failure, if any.
    fn last_diagnostics(&self) -> Vec<StructuredDiag> {
        Vec::new()
    }

    /// Computes completions for a pending phrase at UTF-8 byte offset `at`.
    fn complete_pending(&self, _input: &str, _at: u32) -> Vec<ReplCompletion> {
        Vec::new()
    }

    /// Computes hover/type info `(markdown, (byte_start, byte_end))` at UTF-8 byte offset `at`.
    fn hover_pending(&self, _input: &str, _at: u32) -> Option<(String, (u32, u32))> {
        None
    }

    /// Returns committed session phrases `(id, source)` in chronological order.
    fn session_history(&self) -> Vec<(usize, String)> {
        Vec::new()
    }

    /// Returns a full replayable [`super::recovery::SessionLog`] snapshot of
    /// the active engine (used to resync host/worker journals after `:image load`).
    fn session_log_snapshot(&self) -> Option<super::recovery::SessionLog> {
        None
    }

    /// Performs one bounded operation on the interactive bytecode debugger.
    #[cfg(feature = "vm")]
    fn debug_action(&mut self, _action: super::tui::DebugAction) -> super::tui::DebugReply {
        Err(format!(
            "stepping requires the vm backend (active backend: {})",
            self.backend_name()
        ))
    }

    /// Runs a debugger command, which only the VM engine has.
    fn debugger(&mut self, _command: DebugCommand, _interrupt: Arc<AtomicBool>) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: NEEDS_VM.to_owned(),
        }
    }

    /// Where a paused phrase stopped, `Module.fn:42`, for the prompt.
    fn debug_location(&self) -> Option<String> {
        None
    }

    /// Stops any running background jobs and verifies clean teardown.
    fn shutdown(&mut self) -> Result<(), String>;
}

thread_local! {
    static EXECUTION_START_TX: RefCell<Option<Sender<()>>> = const { RefCell::new(None) };
}

/// RAII scope holding the worker's execution-start channel on the current
/// thread. Dropping the guard without calling [`notify_execution_start`]
/// closes the channel so the caller knows the request finished before runtime
/// execution began.
#[cfg(any(feature = "vm", test))]
pub(super) struct ExecutionStartGuard {
    prev: Option<Sender<()>>,
}

#[cfg(any(feature = "vm", test))]
impl ExecutionStartGuard {
    pub(super) fn enter(tx: Option<Sender<()>>) -> Self {
        let prev = EXECUTION_START_TX.with(|slot| slot.replace(tx));
        Self { prev }
    }
}

#[cfg(any(feature = "vm", test))]
impl Drop for ExecutionStartGuard {
    fn drop(&mut self) {
        let prev = self.prev.take();
        EXECUTION_START_TX.with(|slot| {
            let _ = slot.replace(prev);
        });
    }
}

/// Signals an enclosing [`super::worker::SessionWorker`] that compilation and
/// lowering are done and runtime execution is starting, so `:set timeout`
/// begins counting now.
pub(super) fn notify_execution_start() {
    EXECUTION_START_TX.with(|slot| {
        if let Some(tx) = slot.borrow_mut().take() {
            let _ = tx.send(());
        }
    });
}
