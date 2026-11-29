//! Dedicated worker thread request loop and panic handling for [`super::worker`].

use std::any::Any;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::sync::mpsc::{Receiver, Sender};

use flick_core::repl::{PrintOptions, SearchLimit};

use super::compare::ComparePlan;
use super::engine::{EngineResponse, FixPreview, ReplEngine};
use super::view::{CodeViewKind, CodeViewOptions};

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
            other => {
                let failed = dispatch_guarded(&mut engine, other);
                if failed {
                    return;
                }
            }
        }
    }
}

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
        WorkerRequest::SetPrintOptions(_)
        | WorkerRequest::SetMaxValueBytes(_)
        | WorkerRequest::ListJobs { .. }
        | WorkerRequest::PrepareFix { .. }
        | WorkerRequest::PrepareCompare { .. }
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
