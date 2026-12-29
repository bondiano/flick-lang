//! Dispatch of the `:` commands that run code on the engine: effect
//! handlers, background jobs, backend switches and restarts, `:rerun`,
//! `:compare`, measurement and `:test`.

use std::io::{self, Write};
use std::sync::Arc;
use std::sync::atomic::Ordering;

use super::dispatch::{finish_response, record_error, write_error_message, write_notices};
use super::engine::ReplEngine;
use super::spinner::{WaitSpinner, with_spinner};
use super::{DispatchOutcome, DispatchState, InterruptHandle};

#[expect(
    clippy::too_many_arguments,
    reason = "REPL runtime command dispatch state"
)]
#[allow(clippy::too_many_lines)]
pub(super) fn dispatch_runtime_command<E, WOut, WErr>(
    engine: &mut E,
    cmd: &str,
    rest: &str,
    spinner: WaitSpinner,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    match cmd {
        ":handle" => {
            if rest.is_empty() {
                write_error_message(state, stderr, "usage: :handle <handler expr>")?;
                return Ok(record_error(state));
            }
            interrupt.store(false, Ordering::Release);
            let outcome = with_spinner(spinner, "evaluating", || {
                engine.handle(rest, Arc::clone(interrupt))
            });
            interrupt.store(false, Ordering::Release);
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(
                engine,
                outcome,
                engine.interrupt_note(),
                state,
                stdout,
                stderr,
            )
        }
        ":provide" => {
            if rest.is_empty() {
                write_error_message(state, stderr, "usage: :provide <layer expr>")?;
                return Ok(record_error(state));
            }
            interrupt.store(false, Ordering::Release);
            let outcome = with_spinner(spinner, "evaluating", || {
                engine.provide(rest, Arc::clone(interrupt))
            });
            interrupt.store(false, Ordering::Release);
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(
                engine,
                outcome,
                engine.interrupt_note(),
                state,
                stdout,
                stderr,
            )
        }
        ":bg" => {
            if rest.is_empty() {
                write_error_message(state, stderr, "usage: :bg <task expr>")?;
                return Ok(record_error(state));
            }
            let outcome = engine.spawn_bg(rest);
            finish_response(engine, outcome, None, state, stdout, stderr)
        }
        ":jobs" => {
            let jobs = engine.list_jobs();
            if jobs.is_empty() {
                writeln!(stdout, "(no background jobs)")?;
            } else {
                for job in jobs {
                    writeln!(stdout, "{job}")?;
                }
            }
            stdout.flush()?;
            Ok(DispatchOutcome::Continue)
        }
        ":kill" => {
            if let Ok(id) = rest.parse::<u64>() {
                let outcome = engine.kill_job(id);
                return finish_response(engine, outcome, None, state, stdout, stderr);
            }
            write_error_message(state, stderr, "usage: :kill <job-id>")?;
            Ok(record_error(state))
        }
        ":backend" => {
            if rest.is_empty() {
                writeln!(stdout, "{}", engine.list_backends())?;
                stdout.flush()?;
                return Ok(DispatchOutcome::Continue);
            }
            let outcome =
                with_spinner(spinner, "switching backend", || engine.switch_backend(rest));
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(engine, outcome, None, state, stdout, stderr)
        }
        ":restart" => {
            if !rest.is_empty() {
                write_error_message(state, stderr, "usage: :restart")?;
                return Ok(record_error(state));
            }
            let outcome = with_spinner(spinner, "restarting", || engine.restart());
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(engine, outcome, None, state, stdout, stderr)
        }
        ":rerun" => {
            let Ok(id) = rest.parse::<usize>() else {
                write_error_message(state, stderr, "usage: :rerun <phrase-number>")?;
                return Ok(record_error(state));
            };
            if id == 0 {
                write_error_message(state, stderr, "usage: :rerun <phrase-number>")?;
                return Ok(record_error(state));
            }
            interrupt.store(false, Ordering::Release);
            let outcome = with_spinner(spinner, "running", || {
                engine.rerun(id, Arc::clone(interrupt))
            });
            interrupt.store(false, Ordering::Release);
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(
                engine,
                outcome,
                engine.interrupt_note(),
                state,
                stdout,
                stderr,
            )
        }
        ":compare" => {
            interrupt.store(false, Ordering::Release);
            let outcome = with_spinner(spinner, "comparing", || {
                engine.compare(rest, Arc::clone(interrupt))
            });
            interrupt.store(false, Ordering::Release);
            finish_response(
                engine,
                outcome,
                engine.interrupt_note(),
                state,
                stdout,
                stderr,
            )
        }
        ":time" => {
            interrupt.store(false, Ordering::Release);
            let outcome = with_spinner(spinner, "timing", || {
                engine.measure_time(rest, Arc::clone(interrupt))
            });
            interrupt.store(false, Ordering::Release);
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(
                engine,
                outcome,
                engine.interrupt_note(),
                state,
                stdout,
                stderr,
            )
        }
        ":test" => {
            interrupt.store(false, Ordering::Release);
            let outcome = with_spinner(spinner, "testing", || {
                engine.run_tests(rest, Arc::clone(interrupt))
            });
            interrupt.store(false, Ordering::Release);
            finish_response(
                engine,
                outcome,
                engine.interrupt_note(),
                state,
                stdout,
                stderr,
            )
        }
        ":alloc" => {
            interrupt.store(false, Ordering::Release);
            let outcome = with_spinner(spinner, "measuring", || {
                engine.measure_alloc(rest, Arc::clone(interrupt))
            });
            interrupt.store(false, Ordering::Release);
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(
                engine,
                outcome,
                engine.interrupt_note(),
                state,
                stdout,
                stderr,
            )
        }
        ":profile" => {
            interrupt.store(false, Ordering::Release);
            let outcome = with_spinner(spinner, "profiling", || {
                engine.measure_profile(rest, Arc::clone(interrupt))
            });
            interrupt.store(false, Ordering::Release);
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(
                engine,
                outcome,
                engine.interrupt_note(),
                state,
                stdout,
                stderr,
            )
        }
        _ => Ok(DispatchOutcome::Continue),
    }
}
