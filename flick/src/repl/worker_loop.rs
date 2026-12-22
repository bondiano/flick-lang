//! Dedicated worker thread request loop and panic handling for [`super::worker`].

use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::atomic::AtomicBool;
use std::sync::mpsc::{Receiver, Sender};
use std::sync::{Arc, Mutex};

use flick_core::ide::Help;
use flick_core::repl::{
    CheckedBuffer, DependencyQuery, DocSection, PrintOptions, ProjectRevision, PromoteCommand,
    Promoted, ReplCompletion, SearchLimit, SearchOutcome,
};

#[cfg(feature = "vm")]
use super::bytecode::BytecodeView;
use super::compare::ComparePlan;
use super::config::{RedefMode, ReplayEffectsPolicy};
use super::debug_command::DebugCommand;
use super::engine::{
    EngineResponse, FixPreview, ReloadMode, ReloadOutcome, ReplEngine, StructuredDiag,
};
use super::recovery::{CommittedPhrase, SessionLog};
use super::view::{CodeViewKind, CodeViewOptions};
use super::watches::{WatchOp, WatchReply};
use super::worker_dispatch::dispatch_guarded;
use super::worker_helpers::panic_message;

pub(super) type WorkerTxSlot = Arc<Mutex<Option<Sender<WorkerRequest>>>>;
type HoverResult = Option<(String, (u32, u32))>;

pub(super) enum WorkerRequest {
    Eval {
        input: String,
        interrupt: Arc<AtomicBool>,
        exec_started: Option<Sender<()>>,
        reply: Sender<Result<EngineResponse, String>>,
    },
    Handle {
        expr: String,
        interrupt: Arc<AtomicBool>,
        exec_started: Option<Sender<()>>,
        reply: Sender<Result<EngineResponse, String>>,
    },
    Provide {
        expr: String,
        interrupt: Arc<AtomicBool>,
        exec_started: Option<Sender<()>>,
        reply: Sender<Result<EngineResponse, String>>,
    },
    SpawnBg {
        expr: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    ListJobs {
        reply: Sender<Result<Vec<String>, String>>,
    },
    KillJob {
        id: u64,
        reply: Sender<Result<EngineResponse, String>>,
    },
    TypeOf {
        expr: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    KindOf {
        ty: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    InfoOf {
        name: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    Dependencies {
        query: DependencyQuery,
        name: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    Browse {
        module: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    ListScope {
        query: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    SearchOutcome {
        query: String,
        limit: SearchLimit,
        reply: Sender<Result<Result<SearchOutcome, EngineResponse>, String>>,
    },
    DocSections {
        name: String,
        reply: Sender<Result<Option<Vec<DocSection>>, String>>,
    },
    DocOf {
        name: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    Search {
        query: String,
        limit: SearchLimit,
        reply: Sender<Result<EngineResponse, String>>,
    },
    CodeView {
        kind: CodeViewKind,
        expr: String,
        options: CodeViewOptions,
        reply: Sender<Result<EngineResponse, String>>,
    },
    #[cfg(feature = "vm")]
    InspectBytecode {
        phrase: String,
        options: CodeViewOptions,
        reply: Sender<Result<Result<BytecodeView, String>, String>>,
    },
    MeasureTime {
        args: String,
        interrupt: Arc<AtomicBool>,
        exec_started: Option<Sender<()>>,
        reply: Sender<Result<EngineResponse, String>>,
    },
    RunTests {
        args: String,
        interrupt: Arc<AtomicBool>,
        exec_started: Option<Sender<()>>,
        reply: Sender<Result<EngineResponse, String>>,
    },
    MeasureAlloc {
        args: String,
        interrupt: Arc<AtomicBool>,
        exec_started: Option<Sender<()>>,
        reply: Sender<Result<EngineResponse, String>>,
    },
    MeasureProfile {
        args: String,
        interrupt: Arc<AtomicBool>,
        exec_started: Option<Sender<()>>,
        reply: Sender<Result<EngineResponse, String>>,
    },
    PrepareFix {
        reply: Sender<Result<FixPreview, String>>,
    },
    PrepareCompare {
        expr: String,
        reply: Sender<Result<Result<ComparePlan, String>, String>>,
    },
    Complete {
        input: String,
        at: u32,
        dotted: bool,
        reply: Sender<Result<Vec<ReplCompletion>, String>>,
    },
    LoadFile {
        path: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    Reload {
        mode: ReloadMode,
        reply: Sender<Result<ReloadOutcome, String>>,
    },
    ProjectRevision {
        reply: Sender<Result<ProjectRevision, String>>,
    },
    Watch {
        op: WatchOp,
        interrupt: Arc<AtomicBool>,
        reply: Sender<Result<WatchReply, String>>,
    },
    CheckBuffer {
        path: PathBuf,
        text: String,
        reply: Sender<Result<Result<CheckedBuffer, String>, String>>,
    },
    SetModule {
        module: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    ActiveModule {
        reply: Sender<Result<Option<String>, String>>,
    },
    Debugger {
        command: DebugCommand,
        interrupt: Arc<AtomicBool>,
        exec_started: Option<Sender<()>>,
        reply: Sender<Result<EngineResponse, String>>,
    },
    DebugLocation {
        reply: Sender<Result<Option<String>, String>>,
    },
    TrackedWatchPaths {
        reply: Sender<Result<Vec<PathBuf>, String>>,
    },
    TakeStartupNotice {
        reply: Sender<Result<Option<String>, String>>,
    },
    TakeStartupError {
        reply: Sender<Result<Option<(String, bool)>, String>>,
    },
    ResolveLoadPath {
        path: PathBuf,
        reply: Sender<Result<PathBuf, String>>,
    },
    SupportsRedef {
        reply: Sender<Result<bool, String>>,
    },
    Redef {
        decl: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    Migrate {
        cell: String,
        expr: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    SetRedefMode(RedefMode),
    RedefMode {
        reply: Sender<Result<RedefMode, String>>,
    },
    SetReplayEffects(ReplayEffectsPolicy),
    TakeLastCommitted {
        reply: Sender<Result<Option<CommittedPhrase>, String>>,
    },
    ReplayDeclaration {
        original_phrase_id: usize,
        source: String,
        reply: Sender<Result<Result<bool, String>, String>>,
    },
    RestoreLostLetBang {
        original_phrase_id: usize,
        source: String,
        reasons: BTreeMap<String, String>,
        reply: Sender<Result<Result<(), String>, String>>,
    },
    LostBindingNames {
        reply: Sender<Result<Vec<String>, String>>,
    },
    RenderSavedModule {
        module_name: String,
        reply: Sender<Result<Result<String, String>, String>>,
    },
    Promote {
        command: PromoteCommand,
        reply: Sender<Result<Result<Promoted, String>, String>>,
    },
    PhraseSource {
        phrase_id: Option<usize>,
        reply: Sender<Result<Option<String>, String>>,
    },
    SaveImage {
        path: PathBuf,
        reply: Sender<Result<EngineResponse, String>>,
    },
    LoadImage {
        path: PathBuf,
        reply: Sender<Result<EngineResponse, String>>,
    },
    LastDiagnostics {
        reply: Sender<Result<Vec<StructuredDiag>, String>>,
    },
    SignatureHelp {
        input: String,
        at: u32,
        reply: Sender<Result<Option<Help>, String>>,
    },
    HoverPending {
        input: String,
        at: u32,
        reply: Sender<Result<HoverResult, String>>,
    },
    SessionHistory {
        reply: Sender<Result<Vec<(usize, String)>, String>>,
    },
    SessionLogSnapshot {
        reply: Sender<Result<Option<SessionLog>, String>>,
    },
    #[cfg(feature = "vm")]
    Debug {
        action: super::tui::DebugAction,
        reply: Sender<Result<super::tui::DebugReply, String>>,
    },
    SetPrintOptions(PrintOptions),
    SetMaxValueBytes(usize),
    Shutdown {
        reply: Sender<Result<(), String>>,
    },
}

#[allow(clippy::too_many_lines)]
pub(super) fn worker_main<E, F>(
    factory: &F,
    print_options: PrintOptions,
    max_value_bytes: usize,
    rx: &Receiver<WorkerRequest>,
) where
    E: ReplEngine,
    F: Fn() -> E,
{
    let mut engine = factory();
    engine.set_print_options(print_options);
    engine.set_max_value_bytes(max_value_bytes);

    while let Ok(request) = rx.recv() {
        match request {
            WorkerRequest::SetPrintOptions(opts) => engine.set_print_options(opts),
            WorkerRequest::SetMaxValueBytes(max_bytes) => engine.set_max_value_bytes(max_bytes),
            WorkerRequest::SetReplayEffects(policy) => engine.set_replay_effects(policy),
            WorkerRequest::SetRedefMode(mode) => engine.set_redef_mode(mode),
            WorkerRequest::RedefMode { reply } => {
                if send_guarded(&reply, || engine.redef_mode()) {
                    return;
                }
            }
            WorkerRequest::SupportsRedef { reply } => {
                if send_guarded(&reply, || engine.supports_redef()) {
                    return;
                }
            }
            WorkerRequest::Shutdown { reply } => {
                let res = catch_unwind(AssertUnwindSafe(|| engine.shutdown()))
                    .unwrap_or_else(|p| Err(panic_message(&p)));
                let _ = reply.send(res);
                return;
            }
            WorkerRequest::SearchOutcome {
                query,
                limit,
                reply,
            } => {
                if send_guarded(&reply, || engine.search_outcome(&query, limit)) {
                    return;
                }
            }
            WorkerRequest::DocSections { name, reply } => {
                if send_guarded(&reply, || engine.doc_sections(&name)) {
                    return;
                }
            }
            WorkerRequest::ListJobs { reply } => {
                if send_guarded(&reply, || engine.list_jobs()) {
                    return;
                }
            }
            WorkerRequest::PrepareFix { reply } => {
                if send_guarded(&reply, || engine.prepare_fix()) {
                    return;
                }
            }
            #[cfg(feature = "vm")]
            WorkerRequest::InspectBytecode {
                phrase,
                options,
                reply,
            } => {
                if send_guarded(&reply, || engine.inspect_bytecode(&phrase, options)) {
                    return;
                }
            }
            WorkerRequest::PrepareCompare { expr, reply } => {
                if send_guarded(&reply, || engine.prepare_compare(&expr)) {
                    return;
                }
            }
            WorkerRequest::Complete {
                input,
                at,
                dotted,
                reply,
            } => {
                if send_guarded(&reply, || engine.complete(&input, at, dotted)) {
                    return;
                }
            }
            WorkerRequest::Reload { mode, reply } => {
                if send_guarded(&reply, || engine.reload(mode)) {
                    return;
                }
            }
            WorkerRequest::ProjectRevision { reply } => {
                if send_guarded(&reply, || engine.project_revision()) {
                    return;
                }
            }
            WorkerRequest::Watch {
                op,
                interrupt,
                reply,
            } => {
                if send_guarded(&reply, || engine.watch(op, interrupt)) {
                    return;
                }
            }
            WorkerRequest::CheckBuffer { path, text, reply } => {
                if send_guarded(&reply, || engine.check_buffer(&path, &text)) {
                    return;
                }
            }
            WorkerRequest::ActiveModule { reply } => {
                if send_guarded(&reply, || engine.active_module()) {
                    return;
                }
            }
            WorkerRequest::DebugLocation { reply } => {
                if send_guarded(&reply, || engine.debug_location()) {
                    return;
                }
            }
            WorkerRequest::TrackedWatchPaths { reply } => {
                if send_guarded(&reply, || engine.tracked_watch_paths()) {
                    return;
                }
            }
            WorkerRequest::TakeStartupNotice { reply } => {
                if send_guarded(&reply, || engine.take_startup_notice()) {
                    return;
                }
            }
            WorkerRequest::TakeStartupError { reply } => {
                if send_guarded(&reply, || engine.take_startup_error()) {
                    return;
                }
            }
            WorkerRequest::ResolveLoadPath { path, reply } => {
                if send_guarded(&reply, || engine.resolve_load_path(&path)) {
                    return;
                }
            }
            WorkerRequest::TakeLastCommitted { reply } => {
                if send_guarded(&reply, || engine.take_last_committed_phrase()) {
                    return;
                }
            }
            WorkerRequest::ReplayDeclaration {
                original_phrase_id,
                source,
                reply,
            } => {
                if send_guarded(&reply, || {
                    engine.replay_declaration(original_phrase_id, &source)
                }) {
                    return;
                }
            }
            WorkerRequest::RestoreLostLetBang {
                original_phrase_id,
                source,
                reasons,
                reply,
            } => {
                if send_guarded(&reply, || {
                    engine.restore_lost_let_bang(original_phrase_id, &source, &reasons)
                }) {
                    return;
                }
            }
            WorkerRequest::LostBindingNames { reply } => {
                if send_guarded(&reply, || engine.lost_binding_names()) {
                    return;
                }
            }
            WorkerRequest::RenderSavedModule { module_name, reply } => {
                if send_guarded(&reply, || engine.render_saved_module(&module_name)) {
                    return;
                }
            }
            WorkerRequest::Promote { command, reply } => {
                if send_guarded(&reply, || engine.promote(command)) {
                    return;
                }
            }
            WorkerRequest::PhraseSource { phrase_id, reply } => {
                if send_guarded(&reply, || engine.phrase_source(phrase_id)) {
                    return;
                }
            }
            WorkerRequest::LastDiagnostics { reply } => {
                if send_guarded(&reply, || engine.last_diagnostics()) {
                    return;
                }
            }
            WorkerRequest::SignatureHelp { input, at, reply } => {
                if send_guarded(&reply, || engine.signature_help_pending(&input, at)) {
                    return;
                }
            }
            WorkerRequest::HoverPending { input, at, reply } => {
                if send_guarded(&reply, || engine.hover_pending(&input, at)) {
                    return;
                }
            }
            WorkerRequest::SessionHistory { reply } => {
                if send_guarded(&reply, || engine.session_history()) {
                    return;
                }
            }
            WorkerRequest::SessionLogSnapshot { reply } => {
                if send_guarded(&reply, || engine.session_log_snapshot()) {
                    return;
                }
            }
            #[cfg(feature = "vm")]
            WorkerRequest::Debug { action, reply } => {
                if send_guarded(&reply, || engine.debug_action(action)) {
                    return;
                }
            }
            other => {
                let failed = dispatch_guarded(&mut engine, other);
                if failed {
                    return;
                }
            }
        }
    }
}

fn send_guarded<T>(reply: &Sender<Result<T, String>>, f: impl FnOnce() -> T) -> bool {
    let res = catch_unwind(AssertUnwindSafe(f)).map_err(|p| panic_message(&p));
    let failed = res.is_err();
    let _ = reply.send(res);
    failed
}
