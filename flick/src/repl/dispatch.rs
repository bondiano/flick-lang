//! Shared REPL phrase and `:` command dispatch, `:fix` confirmation, and
//! bounded response rendering.

use std::io::{self, BufRead, Write};
use std::sync::Arc;
use std::sync::atomic::Ordering;

use flick_core::repl::SearchLimit;

use super::config;
use super::engine::{EngineResponse, FixPreview, ReplEngine};
use super::output::OutputBuffer;
use super::project_cmds::dispatch_project_command;
use super::view::{CodeViewKind, parse_view_args};
use super::{DispatchOutcome, DispatchState, InterruptHandle};

#[derive(Clone, Copy)]
enum FixMode {
    Confirm,
    Force,
}

pub(crate) fn dispatch_input<E, WOut, WErr>(
    engine: &mut E,
    phrase: &str,
    confirm_reader: Option<&mut dyn BufRead>,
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
    let trimmed = phrase.trim();
    if trimmed.is_empty() {
        return Ok(DispatchOutcome::Continue);
    }
    // Refresh live terminal width and settings before every phrase.
    state.sync_engine(engine);
    if trimmed.starts_with(':') {
        return dispatch_command(
            engine,
            trimmed,
            confirm_reader,
            state,
            stdout,
            stderr,
            interrupt,
        );
    }
    interrupt.store(false, Ordering::Release);
    let response = engine.eval(trimmed, Arc::clone(interrupt));
    interrupt.store(false, Ordering::Release);
    write_notices(engine.replay_notices(), stderr)?;
    finish_response(response, engine.interrupt_note(), state, stdout, stderr)
}

fn dispatch_command<E, WOut, WErr>(
    engine: &mut E,
    line: &str,
    confirm_reader: Option<&mut dyn BufRead>,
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
    let (cmd, rest) = match line.find(char::is_whitespace) {
        Some(idx) => (&line[..idx], line[idx..].trim()),
        None => (line, ""),
    };
    match cmd {
        ":quit" | ":q" => Ok(DispatchOutcome::Quit),
        ":help" | ":h" => {
            write_help(stdout)?;
            Ok(DispatchOutcome::Continue)
        }
        ":output" => {
            state.output.show_last(stdout, stderr)?;
            Ok(DispatchOutcome::Continue)
        }
        ":set" => dispatch_set_command(engine, rest, state, stdout, stderr),
        ":t" | ":type" | ":k" | ":kind" | ":i" | ":info" | ":browse" | ":b" | ":doc"
        | ":search" => dispatch_inspect_command(engine, cmd, rest, state, stdout, stderr),
        ":js" | ":go" | ":lua" | ":ir" | ":bc" => {
            dispatch_view_command(engine, cmd, rest, state, stdout, stderr)
        }
        ":fix" => dispatch_fix_command(
            engine,
            FixMode::Confirm,
            confirm_reader,
            state,
            stdout,
            stderr,
            interrupt,
        ),
        ":fix!" => dispatch_fix_command(
            engine,
            FixMode::Force,
            confirm_reader,
            state,
            stdout,
            stderr,
            interrupt,
        ),
        ":load" | ":reload" | ":reload!" | ":module" | ":redef" | ":migrate" => {
            dispatch_project_command(engine, cmd, rest, confirm_reader, state, stdout, stderr)
        }
        ":handle" | ":provide" | ":bg" | ":jobs" | ":kill" | ":backend" | ":compare" => {
            dispatch_runtime_command(engine, cmd, rest, state, stdout, stderr, interrupt)
        }
        other => {
            writeln!(stderr, "unknown command `{other}` (try `:help`)")?;
            Ok(record_error(state))
        }
    }
}

fn dispatch_set_command<E, WOut, WErr>(
    engine: &mut E,
    rest: &str,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    match config::apply_set_session(rest, &mut state.settings, state.config_path.as_deref()) {
        config::SetOutcome::Ok {
            message,
            changed_mode,
        } => {
            state.sync_engine(engine);
            writeln!(stdout, "{message}")?;
            stdout.flush()?;
            Ok(changed_mode.map_or(DispatchOutcome::Continue, DispatchOutcome::SwitchEditMode))
        }
        config::SetOutcome::Error(msg) => {
            writeln!(stderr, "{msg}")?;
            stderr.flush()?;
            Ok(record_error(state))
        }
    }
}

fn dispatch_runtime_command<E, WOut, WErr>(
    engine: &mut E,
    cmd: &str,
    rest: &str,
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
                writeln!(stderr, "usage: :handle <handler expr>")?;
                return Ok(record_error(state));
            }
            interrupt.store(false, Ordering::Release);
            let outcome = engine.handle(rest, Arc::clone(interrupt));
            interrupt.store(false, Ordering::Release);
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(outcome, engine.interrupt_note(), state, stdout, stderr)
        }
        ":provide" => {
            if rest.is_empty() {
                writeln!(stderr, "usage: :provide <layer expr>")?;
                return Ok(record_error(state));
            }
            interrupt.store(false, Ordering::Release);
            let outcome = engine.provide(rest, Arc::clone(interrupt));
            interrupt.store(false, Ordering::Release);
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(outcome, engine.interrupt_note(), state, stdout, stderr)
        }
        ":bg" => {
            if rest.is_empty() {
                writeln!(stderr, "usage: :bg <task expr>")?;
                return Ok(record_error(state));
            }
            let outcome = engine.spawn_bg(rest);
            finish_response(outcome, None, state, stdout, stderr)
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
                return finish_response(outcome, None, state, stdout, stderr);
            }
            writeln!(stderr, "usage: :kill <job-id>")?;
            Ok(record_error(state))
        }
        ":backend" => {
            if rest.is_empty() {
                writeln!(stdout, "{}", engine.backend_name())?;
                stdout.flush()?;
                return Ok(DispatchOutcome::Continue);
            }
            let outcome = engine.switch_backend(rest);
            finish_response(outcome, None, state, stdout, stderr)
        }
        ":compare" => {
            interrupt.store(false, Ordering::Release);
            let outcome = engine.compare(rest, Arc::clone(interrupt));
            interrupt.store(false, Ordering::Release);
            finish_response(outcome, engine.interrupt_note(), state, stdout, stderr)
        }
        _ => Ok(DispatchOutcome::Continue),
    }
}

fn write_help<WOut: Write>(stdout: &mut WOut) -> io::Result<()> {
    writeln!(
        stdout,
        "commands:\n  \
         :t <expr>        print the type of an expression without evaluating it\n  \
         :k <type>        print the kind of a type expression\n  \
         :i <name>        inspect a name, its definition, and instances in scope\n  \
         :browse [Mod]    list exports of a module (or the current session)\n  \
         :doc <name>      render documentation for a name or module\n  \
         :search [--all] <q> search functions by type signature or name\n  \
         :load <file.fl>  check and load a module file into the session\n  \
         :reload          re-check changed modules and hot-swap compatible definitions\n  \
         :reload!         confirm a full reload and replay session declarations\n  \
         :module [M|-]    focus module M (with private names) or `-` to reset\n  \
         :redef <decl>    hot-swap an existing definition in place (or `with <fn>` to migrate)\n  \
         :migrate <c> <f> atomically migrate live state cell <c> with pure function <f>\n  \
         :js [flags] <p>  show emitted JavaScript for a phrase (`--all`, `--debug`, `--release`)\n  \
         :go [flags] <p>  show emitted Go for a phrase (`--all`, `--debug`, `--release`)\n  \
         :lua [flags] <p> show emitted Lua for a phrase (`--all`, `--debug`, `--release`)\n  \
         :ir [flags] <p>  show portable IR (`--opt` for optimized IR, `--all`)\n  \
         :bc [flags] <p>  show prepared VM bytecode (`--all`, `--debug`, `--release`)\n  \
         :fix             preview safe fixes for the last failed phrase and confirm\n  \
         :fix!            apply safe fixes for the last failed phrase immediately\n  \
         :handle <expr>   install a session-wide effect handler\n  \
         :provide <expr>  install a session-wide service layer\n  \
         :bg <expr>       run a task in the background\n  \
         :jobs            list background jobs\n  \
         :kill <n>        stop background job <n> with finalization\n  \
         :backend [name]  show or switch the active REPL execution backend\n  \
         :compare [opts] <expr>  compare an expression across backends (--backends, --pure)\n  \
         :output          show full stdout buffered from the last truncated phrase\n  \
         :paste           read raw lines until Ctrl-D or `:end` and evaluate together\n  \
         :set [opt val]   configure `editmode`, `print-depth`, `print-width`, `timeout`, `replay-effects`, `redef-mode`\n  \
         :quit / :q       exit the REPL"
    )?;
    stdout.flush()
}

fn dispatch_fix_command<E, WOut, WErr>(
    engine: &mut E,
    mode: FixMode,
    confirm_reader: Option<&mut dyn BufRead>,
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
    match engine.prepare_fix() {
        FixPreview::NothingToFix => {
            writeln!(stderr, "no failed phrase to fix")?;
            stderr.flush()?;
            Ok(record_error(state))
        }
        FixPreview::NoSafeFixes { report } => {
            writeln!(stderr, "{report}")?;
            stderr.flush()?;
            Ok(record_error(state))
        }
        FixPreview::Ready { report, rewritten } => {
            writeln!(stdout, "{report}")?;
            let confirmed = match mode {
                FixMode::Force => true,
                FixMode::Confirm => {
                    write!(stdout, "Apply fix and resubmit? [y/N] ")?;
                    stdout.flush()?;
                    let mut reply = String::new();
                    let read = if let Some(reader) = confirm_reader {
                        reader.read_line(&mut reply)?
                    } else if state.is_interactive() {
                        io::stdin().lock().read_line(&mut reply)?
                    } else {
                        0
                    };
                    read > 0 && matches!(reply.trim().to_ascii_lowercase().as_str(), "y" | "yes")
                }
            };
            stdout.flush()?;
            if !confirmed {
                writeln!(stderr, "fix cancelled")?;
                stderr.flush()?;
                return Ok(DispatchOutcome::Continue);
            }
            interrupt.store(false, Ordering::Release);
            let outcome = engine.eval(&rewritten, Arc::clone(interrupt));
            interrupt.store(false, Ordering::Release);
            finish_response(outcome, engine.interrupt_note(), state, stdout, stderr)
        }
    }
}

fn dispatch_inspect_command<E, WOut, WErr>(
    engine: &mut E,
    cmd: &str,
    rest: &str,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    let outcome = match cmd {
        ":t" | ":type" => {
            if rest.is_empty() {
                writeln!(stderr, "usage: :t <expr>")?;
                return Ok(record_error(state));
            }
            engine.type_of(rest)
        }
        ":k" | ":kind" => {
            if rest.is_empty() {
                writeln!(stderr, "usage: :k <type>")?;
                return Ok(record_error(state));
            }
            engine.kind_of(rest)
        }
        ":i" | ":info" => {
            if rest.is_empty() {
                writeln!(stderr, "usage: :i <name>")?;
                return Ok(record_error(state));
            }
            engine.info_of(rest)
        }
        ":browse" | ":b" => engine.browse(rest),
        ":doc" => {
            if rest.is_empty() {
                writeln!(stderr, "usage: :doc <name>")?;
                return Ok(record_error(state));
            }
            engine.doc_of(rest)
        }
        ":search" => {
            let (query, limit) = parse_search_args(rest);
            if query.is_empty() {
                writeln!(stderr, "usage: :search [--all] <type-or-name>")?;
                return Ok(record_error(state));
            }
            engine.search(query, limit)
        }
        _ => return Ok(DispatchOutcome::Continue),
    };
    finish_response(outcome, None, state, stdout, stderr)
}

fn parse_search_args(rest: &str) -> (&str, SearchLimit) {
    let trimmed = rest.trim();
    if let Some(after) = trimmed.strip_prefix("--all")
        && (after.is_empty() || after.starts_with(char::is_whitespace))
    {
        return (after.trim(), SearchLimit::All);
    }
    if let Some(before) = trimmed.strip_suffix("--all")
        && (before.is_empty() || before.ends_with(char::is_whitespace))
    {
        return (before.trim(), SearchLimit::All);
    }
    (trimmed, SearchLimit::Default)
}

fn dispatch_view_command<E, WOut, WErr>(
    engine: &mut E,
    cmd: &str,
    rest: &str,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    let Some(kind) = CodeViewKind::from_command(cmd) else {
        return Ok(DispatchOutcome::Continue);
    };
    let (expr, options) = match parse_view_args(kind, rest) {
        Ok(parsed) => parsed,
        Err(message) => {
            writeln!(stderr, "{message}")?;
            stderr.flush()?;
            return Ok(record_error(state));
        }
    };
    let outcome = engine.code_view(kind, expr, options);
    finish_response(outcome, None, state, stdout, stderr)
}

pub(super) fn write_notices<WErr: Write>(notices: &[String], stderr: &mut WErr) -> io::Result<()> {
    for notice in notices {
        writeln!(stderr, "{notice}")?;
    }
    if !notices.is_empty() {
        stderr.flush()?;
    }
    Ok(())
}

pub(super) fn finish_response<WOut: Write, WErr: Write>(
    response: EngineResponse,
    interrupt_note: Option<&str>,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> io::Result<DispatchOutcome> {
    let errored = matches!(
        response,
        EngineResponse::TypedError { .. }
            | EngineResponse::UnhandledEffect { .. }
            | EngineResponse::Error { .. }
    );
    write_response(response, interrupt_note, &mut state.output, stdout, stderr)?;
    if errored {
        return Ok(record_error(state));
    }
    Ok(DispatchOutcome::Continue)
}

pub(super) fn record_error(state: &mut DispatchState) -> DispatchOutcome {
    state.had_error = true;
    if state.stop_on_error() {
        DispatchOutcome::Quit
    } else {
        DispatchOutcome::Continue
    }
}

fn write_response<WOut: Write, WErr: Write>(
    response: EngineResponse,
    interrupt_note: Option<&str>,
    output: &mut OutputBuffer,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> io::Result<()> {
    match response {
        EngineResponse::Output {
            stdout: captured,
            result,
        } => {
            output.write_stdout(&captured, stdout)?;
            if let Some(line) = result {
                writeln!(stdout, "{line}")?;
            }
            stdout.flush()?;
        }
        EngineResponse::TypedError {
            stdout: captured,
            message,
        } => {
            output.write_stdout(&captured, stdout)?;
            writeln!(stderr, "error: {message}")?;
            stderr.flush()?;
        }
        EngineResponse::UnhandledEffect {
            stdout: captured,
            hint,
            ..
        } => {
            output.write_stdout(&captured, stdout)?;
            writeln!(stderr, "{hint}")?;
            stderr.flush()?;
        }
        EngineResponse::Interrupted { stdout: captured } => {
            output.write_stdout(&captured, stdout)?;
            if let Some(note) = interrupt_note {
                writeln!(stderr, "interrupted ({note})")?;
            } else {
                writeln!(stderr, "interrupted")?;
            }
            stderr.flush()?;
        }
        EngineResponse::Error {
            stdout: captured,
            message,
        } => {
            output.write_stdout(&captured, stdout)?;
            writeln!(stderr, "{message}")?;
            stderr.flush()?;
        }
    }
    Ok(())
}
