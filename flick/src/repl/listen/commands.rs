//! Colon commands and inspect shortcuts sent as `eval` text over `flick-repl/0.1`.

use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::repl::{DependencyQuery, SearchLimit};

use crate::repl::debug_command;
use crate::repl::engine::{EngineResponse, ReloadMode, ReloadOutcome, ReplEngine};
use crate::repl::help;
use crate::repl::view::{CodeViewKind, parse_view_args};

fn split_command(input: &str) -> (&str, &str) {
    match input.find(char::is_whitespace) {
        Some(idx) => (&input[..idx], input[idx..].trim()),
        None => (input, ""),
    }
}

pub(super) fn eval_phrase_or_command<E: ReplEngine>(
    engine: &mut E,
    phrase: &str,
    interrupt: Arc<AtomicBool>,
) -> EngineResponse {
    let trimmed = phrase.trim();
    if trimmed.starts_with(':') {
        let (cmd, rest) = split_command(trimmed);
        return eval_colon_command(engine, cmd, rest, interrupt);
    }
    engine.eval(trimmed, interrupt)
}

fn command_error(message: impl Into<String>) -> EngineResponse {
    EngineResponse::Error {
        stdout: String::new(),
        message: message.into(),
    }
}

fn reload_outcome_to_response(outcome: ReloadOutcome) -> EngineResponse {
    match outcome {
        ReloadOutcome::Unchanged => EngineResponse::Output {
            stdout: String::new(),
            result: Some("no changes to reload".to_owned()),
        },
        ReloadOutcome::HotSwapped { summary, .. } => EngineResponse::Output {
            stdout: String::new(),
            result: Some(summary),
        },
        ReloadOutcome::FullReloaded {
            summary, notices, ..
        } => {
            let mut out = String::new();
            for notice in notices {
                out.push_str(&notice);
                out.push('\n');
            }
            out.push_str(&summary);
            EngineResponse::Output {
                stdout: String::new(),
                result: Some(out),
            }
        }
        ReloadOutcome::NeedsConfirmation { report, .. } => command_error(format!(
            "{report}\nre-run with `:reload!` or `:reload --force` to confirm a full reload"
        )),
        ReloadOutcome::Error { message, .. } => command_error(message),
    }
}

#[allow(clippy::too_many_lines)]
fn eval_colon_command<E: ReplEngine>(
    engine: &mut E,
    cmd: &str,
    rest: &str,
    interrupt: Arc<AtomicBool>,
) -> EngineResponse {
    if let Some(resp) = try_inspect_command(engine, cmd, rest, false) {
        return resp;
    }
    match cmd {
        ":handle" => {
            if rest.is_empty() {
                return command_error("usage: :handle <handler expr>");
            }
            engine.handle(rest, interrupt)
        }
        ":provide" => {
            if rest.is_empty() {
                return command_error("usage: :provide <layer expr>");
            }
            engine.provide(rest, interrupt)
        }
        ":redef" => {
            if rest.is_empty() {
                return command_error("usage: :redef <declaration> [with <Old -> New>]");
            }
            engine.redef(rest)
        }
        ":migrate" => {
            let Some((cell, expr)) = rest.split_once(char::is_whitespace) else {
                return command_error("usage: :migrate <cell> <migration_fn>");
            };
            let expr = expr.trim();
            if cell.is_empty() || expr.is_empty() {
                return command_error("usage: :migrate <cell> <migration_fn>");
            }
            engine.migrate(cell, expr)
        }
        ":reload" => {
            let mode = if rest == "--force" || rest == "-f" {
                ReloadMode::ForceFull
            } else if rest.is_empty() {
                ReloadMode::HotSwap
            } else {
                return command_error("usage: :reload [--force]  (or `:reload!`)");
            };
            reload_outcome_to_response(engine.reload(mode))
        }
        ":reload!" => {
            if !rest.is_empty() {
                return command_error("usage: :reload!");
            }
            reload_outcome_to_response(engine.reload(ReloadMode::ForceFull))
        }
        ":module" => engine.set_module(rest),
        ":load" => {
            if rest.is_empty() {
                return command_error("usage: :load <file.fl>");
            }
            engine.load_file(rest)
        }
        ":bg" => {
            if rest.is_empty() {
                return command_error("usage: :bg <task expr>");
            }
            engine.spawn_bg(rest)
        }
        ":jobs" => {
            let jobs = engine.list_jobs();
            let text = if jobs.is_empty() {
                "(no background jobs)".to_owned()
            } else {
                jobs.join("\n")
            };
            EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            }
        }
        ":kill" => match rest.parse::<u64>() {
            Ok(id) => engine.kill_job(id),
            Err(_) => command_error("usage: :kill <job-id>"),
        },
        ":rerun" => match rest.parse::<usize>() {
            Ok(id) if id > 0 => engine.rerun(id, interrupt),
            _ => command_error("usage: :rerun <phrase-number>"),
        },
        ":time" => engine.measure_time(rest, interrupt),
        ":test" => engine.run_tests(rest, interrupt),
        ":alloc" => engine.measure_alloc(rest, interrupt),
        ":profile" => engine.measure_profile(rest, interrupt),
        ":compare" => engine.compare(rest, interrupt),
        ":backend" => {
            if rest.is_empty() {
                EngineResponse::Output {
                    stdout: String::new(),
                    result: Some(engine.list_backends()),
                }
            } else {
                engine.switch_backend(rest)
            }
        }
        ":restart" => {
            if !rest.is_empty() {
                return command_error("usage: :restart");
            }
            engine.restart()
        }
        ":tui" | ":debug" => {
            command_error(format!("`{cmd}` requires a local interactive terminal"))
        }
        ":paste" | ":edit" | ":stash" | ":save" | ":output" | ":set" | ":fix" | ":fix!"
        | ":image" | ":quit" | ":q" => command_error(format!(
            "`{cmd}` is only available in a local interactive REPL session"
        )),
        other => match debug_command::parse(other, rest) {
            Some(Ok(command)) => engine.debugger(command, interrupt),
            Some(Err(usage)) => command_error(usage),
            None => command_error(format!("unknown command `{other}` (try `:help`)")),
        },
    }
}

pub(super) fn parse_search_target(raw: &str, all_param: bool) -> (&str, SearchLimit) {
    let trimmed = raw.trim();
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
    let limit = if all_param {
        SearchLimit::All
    } else {
        SearchLimit::Default
    };
    (trimmed, limit)
}

pub(super) fn try_inspect_command<E: ReplEngine>(
    engine: &mut E,
    kind: &str,
    target: &str,
    all_param: bool,
) -> Option<EngineResponse> {
    let resp = match kind {
        "type" | ":t" | ":type" => {
            if target.trim().is_empty() {
                command_error("usage: :t <expr>")
            } else {
                engine.type_of(target)
            }
        }
        "kind" | ":k" | ":kind" => {
            if target.trim().is_empty() {
                command_error("usage: :k <type>")
            } else {
                engine.kind_of(target)
            }
        }
        "info" | ":i" | ":info" => {
            if target.trim().is_empty() {
                command_error("usage: :i <name>")
            } else {
                engine.info_of(target)
            }
        }
        "browse" | ":browse" | ":b" => engine.browse(target),
        "ls" | ":ls" | "env" | ":env" => engine.list_scope(target),
        "doc" | ":doc" => {
            if target.trim().is_empty() {
                command_error("usage: :doc <name>")
            } else {
                engine.doc_of(target)
            }
        }
        "deps" | ":deps" => {
            if target.trim().is_empty() {
                command_error("usage: :deps <name>")
            } else {
                engine.dependencies(DependencyQuery::Uses, target)
            }
        }
        "dependents" | ":dependents" => {
            if target.trim().is_empty() {
                command_error("usage: :dependents <name>")
            } else {
                engine.dependencies(DependencyQuery::UsedBy, target)
            }
        }
        "impact" | ":impact" => {
            if target.trim().is_empty() {
                command_error("usage: :impact <name>")
            } else {
                engine.dependencies(DependencyQuery::Impact, target)
            }
        }
        "help" | ":help" | ":h" | ":?" => EngineResponse::Output {
            stdout: String::new(),
            result: Some(help::HELP.to_owned()),
        },
        "backends" => EngineResponse::Output {
            stdout: String::new(),
            result: Some(engine.list_backends()),
        },
        ":backend" if target.trim().is_empty() => EngineResponse::Output {
            stdout: String::new(),
            result: Some(engine.list_backends()),
        },
        "search" | ":search" => {
            let (query, limit) = parse_search_target(target, all_param);
            if query.is_empty() {
                command_error("usage: :search [--all] <type-or-name>")
            } else {
                engine.search(query, limit)
            }
        }
        "js" | ":js" | "go" | ":go" | "ir" | ":ir" | "bc" | ":bc" | "bytecode" | ":bytecode" => {
            let cmd = if kind.starts_with(':') {
                kind.to_owned()
            } else {
                format!(":{kind}")
            };
            let view_kind = CodeViewKind::from_command(&cmd)?;
            match parse_view_args(view_kind, target) {
                Ok((expr, options)) => engine.code_view(view_kind, expr, options),
                Err(message) => command_error(message),
            }
        }
        _ => return None,
    };
    Some(resp)
}
