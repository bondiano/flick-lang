//! Dedicated worker thread request loop and panic handling for [`super::worker`].

use std::any::Any;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::atomic::AtomicBool;
use std::sync::mpsc::{self, Receiver, Sender};
use std::sync::{Arc, Mutex};

use flick_core::repl::{PrintOptions, ReplCompletion, SearchLimit};

use super::compare::ComparePlan;
use super::config::{RedefMode, ReplayEffectsPolicy};
use super::engine::{EngineResponse, FixPreview, ReloadMode, ReloadOutcome, ReplEngine};
use super::view::{CodeViewKind, CodeViewOptions};

pub(super) type WorkerTxSlot = Arc<Mutex<Option<Sender<WorkerRequest>>>>;

pub(super) enum WorkerRequest {
    Eval {
        input: String,
        interrupt: Arc<AtomicBool>,
        reply: Sender<Result<EngineResponse, String>>,
    },
    Handle {
        expr: String,
        interrupt: Arc<AtomicBool>,
        reply: Sender<Result<EngineResponse, String>>,
    },
    Provide {
        expr: String,
        interrupt: Arc<AtomicBool>,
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
    Browse {
        module: String,
        reply: Sender<Result<EngineResponse, String>>,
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
    SetModule {
        module: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    ActiveModule {
        reply: Sender<Result<Option<String>, String>>,
    },
    TrackedWatchPaths {
        reply: Sender<Result<Vec<PathBuf>, String>>,
    },
    TakeStartupNotice {
        reply: Sender<Result<Option<String>, String>>,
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
    SetReplayEffects(ReplayEffectsPolicy),
    SetPrintOptions(PrintOptions),
    SetMaxValueBytes(usize),
    Shutdown {
        reply: Sender<Result<(), String>>,
    },
}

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
            WorkerRequest::Shutdown { reply } => {
                let res = catch_unwind(AssertUnwindSafe(|| engine.shutdown()))
                    .unwrap_or_else(|p| Err(panic_message(&p)));
                let _ = reply.send(res);
                return;
            }
            WorkerRequest::ListJobs { reply } => {
                let res = catch_unwind(AssertUnwindSafe(|| engine.list_jobs()))
                    .map_err(|p| panic_message(&p));
                let failed = res.is_err();
                let _ = reply.send(res);
                if failed {
                    return;
                }
            }
            WorkerRequest::PrepareFix { reply } => {
                let res = catch_unwind(AssertUnwindSafe(|| engine.prepare_fix()))
                    .map_err(|p| panic_message(&p));
                let failed = res.is_err();
                let _ = reply.send(res);
                if failed {
                    return;
                }
            }
            WorkerRequest::PrepareCompare { expr, reply } => {
                let res = catch_unwind(AssertUnwindSafe(|| engine.prepare_compare(&expr)))
                    .map_err(|p| panic_message(&p));
                let failed = res.is_err();
                let _ = reply.send(res);
                if failed {
                    return;
                }
            }
            WorkerRequest::Complete {
                input,
                at,
                dotted,
                reply,
            } => {
                let res = catch_unwind(AssertUnwindSafe(|| engine.complete(&input, at, dotted)))
                    .map_err(|p| panic_message(&p));
                let failed = res.is_err();
                let _ = reply.send(res);
                if failed {
                    return;
                }
            }
            WorkerRequest::Reload { mode, reply } => {
                let res = catch_unwind(AssertUnwindSafe(|| engine.reload(mode)))
                    .map_err(|p| panic_message(&p));
                let failed = res.is_err();
                let _ = reply.send(res);
                if failed {
                    return;
                }
            }
            WorkerRequest::ActiveModule { reply } => {
                let res = catch_unwind(AssertUnwindSafe(|| engine.active_module()))
                    .map_err(|p| panic_message(&p));
                let failed = res.is_err();
                let _ = reply.send(res);
                if failed {
                    return;
                }
            }
            WorkerRequest::TrackedWatchPaths { reply } => {
                let res = catch_unwind(AssertUnwindSafe(|| engine.tracked_watch_paths()))
                    .map_err(|p| panic_message(&p));
                let failed = res.is_err();
                let _ = reply.send(res);
                if failed {
                    return;
                }
            }
            WorkerRequest::TakeStartupNotice { reply } => {
                let res = catch_unwind(AssertUnwindSafe(|| engine.take_startup_notice()))
                    .map_err(|p| panic_message(&p));
                let failed = res.is_err();
                let _ = reply.send(res);
                if failed {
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

#[allow(clippy::too_many_lines)]
fn dispatch_guarded<E: ReplEngine>(engine: &mut E, request: WorkerRequest) -> bool {
    let (reply, result) = match request {
        WorkerRequest::Eval {
            input,
            interrupt,
            reply,
        } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.eval(&input, interrupt))),
        ),
        WorkerRequest::Handle {
            expr,
            interrupt,
            reply,
        } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.handle(&expr, interrupt))),
        ),
        WorkerRequest::Provide {
            expr,
            interrupt,
            reply,
        } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.provide(&expr, interrupt))),
        ),
        WorkerRequest::SpawnBg { expr, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.spawn_bg(&expr))),
        ),
        WorkerRequest::KillJob { id, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.kill_job(id))),
        ),
        WorkerRequest::TypeOf { expr, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.type_of(&expr))),
        ),
        WorkerRequest::KindOf { ty, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.kind_of(&ty))),
        ),
        WorkerRequest::InfoOf { name, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.info_of(&name))),
        ),
        WorkerRequest::Browse { module, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.browse(&module))),
        ),
        WorkerRequest::DocOf { name, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.doc_of(&name))),
        ),
        WorkerRequest::Search {
            query,
            limit,
            reply,
        } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.search(&query, limit))),
        ),
        WorkerRequest::CodeView {
            kind,
            expr,
            options,
            reply,
        } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.code_view(kind, &expr, options))),
        ),
        WorkerRequest::LoadFile { path, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.load_file(&path))),
        ),
        WorkerRequest::SetModule { module, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.set_module(&module))),
        ),
        WorkerRequest::Redef { decl, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.redef(&decl))),
        ),
        WorkerRequest::Migrate { cell, expr, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.migrate(&cell, &expr))),
        ),
        WorkerRequest::SetPrintOptions(_)
        | WorkerRequest::SetMaxValueBytes(_)
        | WorkerRequest::SetReplayEffects(_)
        | WorkerRequest::SetRedefMode(_)
        | WorkerRequest::ListJobs { .. }
        | WorkerRequest::PrepareFix { .. }
        | WorkerRequest::PrepareCompare { .. }
        | WorkerRequest::Complete { .. }
        | WorkerRequest::Reload { .. }
        | WorkerRequest::ActiveModule { .. }
        | WorkerRequest::TrackedWatchPaths { .. }
        | WorkerRequest::TakeStartupNotice { .. }
        | WorkerRequest::Shutdown { .. } => return false,
    };
    let failed = result.is_err();
    let _ = reply.send(result.map_err(|p| panic_message(&p)));
    failed
}

fn panic_message(payload: &Box<dyn Any + Send>) -> String {
    if let Some(msg) = payload.downcast_ref::<&str>() {
        (*msg).to_owned()
    } else if let Some(msg) = payload.downcast_ref::<String>() {
        msg.clone()
    } else {
        "unknown panic payload".to_owned()
    }
}

pub(super) fn format_panic_report(phrase: &str, panic_msg: &str) -> String {
    let snippet: String = phrase
        .lines()
        .next()
        .unwrap_or(phrase)
        .chars()
        .take(60)
        .collect();
    format!(
        "internal REPL error while evaluating `{snippet}`: {panic_msg}\n\
         session restarted and previous declarations restored (run with RUST_BACKTRACE=1 for a backtrace)"
    )
}

pub(super) fn complete_via_slot(
    slot: &WorkerTxSlot,
    input: &str,
    at: u32,
    dotted: bool,
) -> Vec<ReplCompletion> {
    let Some(tx) = slot.lock().ok().and_then(|g| g.clone()) else {
        return Vec::new();
    };
    let (reply_tx, reply_rx) = mpsc::channel();
    if tx
        .send(WorkerRequest::Complete {
            input: input.to_owned(),
            at,
            dotted,
            reply: reply_tx,
        })
        .is_err()
    {
        return Vec::new();
    }
    reply_rx
        .recv()
        .ok()
        .and_then(Result::ok)
        .unwrap_or_default()
}

pub(super) fn reload_via_slot(slot: &WorkerTxSlot, mode: ReloadMode) -> ReloadOutcome {
    let Some(tx) = slot.lock().ok().and_then(|g| g.clone()) else {
        return ReloadOutcome::Error {
            message: "REPL worker is not running".to_owned(),
            already_reported: false,
        };
    };
    let (reply_tx, reply_rx) = mpsc::channel();
    if tx
        .send(WorkerRequest::Reload {
            mode,
            reply: reply_tx,
        })
        .is_err()
    {
        return ReloadOutcome::Error {
            message: "REPL worker disconnected during reload".to_owned(),
            already_reported: false,
        };
    }
    match reply_rx.recv() {
        Ok(Ok(outcome)) => outcome,
        Ok(Err(panic_msg)) => ReloadOutcome::Error {
            message: format_panic_report(":reload", &panic_msg),
            already_reported: false,
        },
        Err(_) => ReloadOutcome::Error {
            message: "REPL worker exited during reload".to_owned(),
            already_reported: false,
        },
    }
}
