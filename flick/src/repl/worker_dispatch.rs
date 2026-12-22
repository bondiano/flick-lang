//! Runs one request on the worker's engine under `catch_unwind`, so a
//! panicking command answers its caller instead of ending the worker loop.

use std::any::Any;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::mpsc::Sender;

use super::engine::{EngineResponse, ExecutionStartGuard, ReplEngine};
use super::worker_helpers::panic_message;
use super::worker_loop::WorkerRequest;

#[allow(clippy::too_many_lines)]
pub(super) fn dispatch_guarded<E: ReplEngine>(engine: &mut E, request: WorkerRequest) -> bool {
    let (reply, result) = match request {
        #[cfg(feature = "vm")]
        WorkerRequest::Debug { .. } => return false,
        WorkerRequest::Eval {
            input,
            interrupt,
            exec_started,
            reply,
        } => (
            reply,
            run_timed(engine, exec_started, |eng| eng.eval(&input, interrupt)),
        ),
        WorkerRequest::Debugger {
            command,
            interrupt,
            exec_started,
            reply,
        } => (
            reply,
            run_timed(engine, exec_started, |eng| eng.debugger(command, interrupt)),
        ),
        WorkerRequest::Handle {
            expr,
            interrupt,
            exec_started,
            reply,
        } => (
            reply,
            run_timed(engine, exec_started, |eng| eng.handle(&expr, interrupt)),
        ),
        WorkerRequest::Provide {
            expr,
            interrupt,
            exec_started,
            reply,
        } => (
            reply,
            run_timed(engine, exec_started, |eng| eng.provide(&expr, interrupt)),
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
        WorkerRequest::Dependencies { query, name, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.dependencies(query, &name))),
        ),
        WorkerRequest::Browse { module, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.browse(&module))),
        ),
        WorkerRequest::ListScope { query, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.list_scope(&query))),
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
        WorkerRequest::MeasureTime {
            args,
            interrupt,
            exec_started,
            reply,
        } => (
            reply,
            run_timed(engine, exec_started, |eng| {
                eng.measure_time(&args, interrupt)
            }),
        ),
        WorkerRequest::RunTests {
            args,
            interrupt,
            exec_started,
            reply,
        } => (
            reply,
            run_timed(engine, exec_started, |eng| eng.run_tests(&args, interrupt)),
        ),
        WorkerRequest::MeasureAlloc {
            args,
            interrupt,
            exec_started,
            reply,
        } => (
            reply,
            run_timed(engine, exec_started, |eng| {
                eng.measure_alloc(&args, interrupt)
            }),
        ),
        WorkerRequest::MeasureProfile {
            args,
            interrupt,
            exec_started,
            reply,
        } => (
            reply,
            run_timed(engine, exec_started, |eng| {
                eng.measure_profile(&args, interrupt)
            }),
        ),
        WorkerRequest::SaveImage { path, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.save_image(&path))),
        ),
        WorkerRequest::LoadImage { path, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.load_image(&path))),
        ),
        #[cfg(feature = "vm")]
        WorkerRequest::InspectBytecode { .. } => return false,
        WorkerRequest::SetPrintOptions(_)
        | WorkerRequest::SetMaxValueBytes(_)
        | WorkerRequest::SetReplayEffects(_)
        | WorkerRequest::SetRedefMode(_)
        | WorkerRequest::RedefMode { .. }
        | WorkerRequest::SupportsRedef { .. }
        | WorkerRequest::SearchOutcome { .. }
        | WorkerRequest::DocSections { .. }
        | WorkerRequest::ListJobs { .. }
        | WorkerRequest::PrepareFix { .. }
        | WorkerRequest::PrepareCompare { .. }
        | WorkerRequest::Complete { .. }
        | WorkerRequest::Reload { .. }
        | WorkerRequest::ProjectRevision { .. }
        | WorkerRequest::Watch { .. }
        | WorkerRequest::CheckBuffer { .. }
        | WorkerRequest::ActiveModule { .. }
        | WorkerRequest::DebugLocation { .. }
        | WorkerRequest::TrackedWatchPaths { .. }
        | WorkerRequest::TakeStartupNotice { .. }
        | WorkerRequest::TakeStartupError { .. }
        | WorkerRequest::ResolveLoadPath { .. }
        | WorkerRequest::TakeLastCommitted { .. }
        | WorkerRequest::ReplayDeclaration { .. }
        | WorkerRequest::RestoreLostLetBang { .. }
        | WorkerRequest::LostBindingNames { .. }
        | WorkerRequest::RenderSavedModule { .. }
        | WorkerRequest::Promote { .. }
        | WorkerRequest::PhraseSource { .. }
        | WorkerRequest::LastDiagnostics { .. }
        | WorkerRequest::SignatureHelp { .. }
        | WorkerRequest::HoverPending { .. }
        | WorkerRequest::SessionHistory { .. }
        | WorkerRequest::SessionLogSnapshot { .. }
        | WorkerRequest::Shutdown { .. } => return false,
    };
    let failed = result.is_err();
    let _ = reply.send(result.map_err(|p| panic_message(&p)));
    failed
}

fn run_timed<E: ReplEngine>(
    engine: &mut E,
    exec_started: Option<Sender<()>>,
    f: impl FnOnce(&mut E) -> EngineResponse,
) -> Result<EngineResponse, Box<dyn Any + Send>> {
    let guard_tx = if engine.defers_timeout_until_execution() {
        exec_started
    } else {
        if let Some(tx) = exec_started {
            let _ = tx.send(());
        }
        None
    };
    let _guard = ExecutionStartGuard::enter(guard_tx);
    catch_unwind(AssertUnwindSafe(|| f(engine)))
}
