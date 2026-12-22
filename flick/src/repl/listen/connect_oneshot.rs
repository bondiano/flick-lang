//! Shared one-shot interface for a fresh local engine or a connected client.

use std::io::{self, Read, Write};
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::{fs, path::Path};

use crate::args::DiagnosticsFormat;
use crate::report;
use flick_core::diagnostics::render::SCHEMA_VERSION;
use serde_json::{Value, json};

use super::connect::{ConnectAction, ConnectCommandRoute, ConnectOptions, route_connect_line};
use super::connect_stream::format_diagnostic_line;
use super::handlers;
use super::phrase::phrase_at_line;
use crate::repl::engine::ReplEngine;

pub(super) fn run_local<E: ReplEngine>(
    engine: &mut E,
    options: &ConnectOptions,
    interrupt: &Arc<AtomicBool>,
) -> io::Result<u8> {
    let clients = Arc::default();
    let startup = engine.take_startup_error();
    let result = if let Some((message, true)) = &startup {
        Err(io::Error::other(message.clone()))
    } else {
        execute(options, |method, params| {
            let response = match method {
                "eval" => handlers::handle_eval(engine, params, interrupt, &clients),
                "evalBuffer" => handlers::handle_eval_buffer(engine, params, interrupt, &clients),
                "inspect" => handlers::handle_inspect(engine, params),
                "complete" => handlers::handle_complete(engine, params),
                "restart" => Ok(handlers::handle_restart(engine, &clients)),
                "setBackend" => handlers::handle_set_backend(engine, params, &clients),
                _ => return Err(io::Error::other("operation requires --connect")),
            };
            Ok(response.unwrap_or_else(|(_, message)| failure(&message)))
        })
    };
    let shutdown = engine.shutdown();
    let mut reply = result?;
    shutdown.map_err(io::Error::other)?;
    if let Some((warning, false)) = startup {
        if options.json {
            let stderr = reply["stderr"].as_str().unwrap_or_default();
            reply["stderr"] = json!(format!("{warning}\n{stderr}"));
        } else {
            match options.diagnostics {
                DiagnosticsFormat::Human => eprintln!("{warning}"),
                DiagnosticsFormat::Json => write_diagnostic(
                    &mut io::stderr(),
                    &json!({"message": warning, "severity":"warning"}),
                )?,
            }
        }
    }
    emit(options, &reply)
}

fn read_file(file: &Path) -> io::Result<String> {
    fs::read_to_string(file).map_err(|err| {
        io::Error::new(
            err.kind(),
            format!("failed to read `{}`: {err}", file.display()),
        )
    })
}

fn failure(message: &str) -> Value {
    json!({ "ok": false, "error": message })
}

/// Send the same payload over the socket or directly to the local handler.
pub(super) fn execute(
    options: &ConnectOptions,
    mut request: impl FnMut(&str, &Value) -> io::Result<Value>,
) -> io::Result<Value> {
    let mut submit = |method: &str, mut params: Value| -> io::Result<Value> {
        if matches!(method, "eval" | "evalBuffer")
            && let Some(timeout) = options.timeout
        {
            params["timeoutMs"] = json!(timeout.as_millis());
        }
        if method == "evalBuffer" {
            params["stopOnError"] = json!(!options.keep_going);
        }
        request(method, &params)
    };
    let reply = match &options.action {
        ConnectAction::TestAffected => {
            let text = if options.json {
                ":test --affected --reporter json"
            } else {
                ":test --affected"
            };
            let mut reply = submit("eval", json!({"text": text}))?;
            if options.json {
                extract_test_report(&mut reply);
            }
            reply
        }
        ConnectAction::Status => submit("describe", json!({}))?,
        ConnectAction::Interrupt => submit("interrupt", json!({}))?,
        ConnectAction::Restart => {
            let mut reply = submit("restart", json!({}))?;
            if !options.json
                && reply["ok"] != false
                && reply["summary"].as_str().is_none_or(str::is_empty)
            {
                let backend = reply["backend"].as_str().unwrap_or("vm");
                reply["summary"] = json!(format!("restarted [{backend}]"));
            }
            reply
        }
        ConnectAction::Inspect { kind, target } => {
            submit("inspect", json!({"kind":kind, "target":target}))?
        }
        ConnectAction::Complete(text) => submit("complete", json!({"text": text}))?,
        ConnectAction::EvalPhraseAt { file, line } => {
            let source = read_file(file)?;
            let phrase = line
                .checked_sub(1)
                .and_then(|n| phrase_at_line(&source, n))
                .ok_or_else(|| {
                    io::Error::new(
                        io::ErrorKind::InvalidInput,
                        format!(
                            "no evaluable Flick phrase found at `{}:{line}` (lines start at 1)",
                            file.display()
                        ),
                    )
                })?;
            submit(
                "eval",
                json!({
                    "file": file.display().to_string(),
                    "range": phrase.lsp_range(&source),
                    "text": phrase.text,
                }),
            )?
        }
        ConnectAction::EvalFile(file) => submit(
            "evalBuffer",
            json!({
                "file": file.display().to_string(), "text": read_file(file)?,
            }),
        )?,
        ConnectAction::Eval(phrases) => eval_sequence(phrases, options, submit)?,
        ConnectAction::Interactive => unreachable!("interactive sessions have their own loop"),
    };
    let mut reply = reply;
    if reply.get("status").is_none() {
        normalize(&mut reply);
    }
    Ok(reply)
}

pub(super) fn emit(options: &ConnectOptions, reply: &Value) -> io::Result<u8> {
    if options.json {
        writeln!(io::stdout(), "{reply}")?;
    } else if !matches!(options.action, ConnectAction::Eval(_)) {
        print_human(reply, options.diagnostics)?;
    }
    Ok(exit_code(reply["status"].as_str().unwrap_or("error")))
}

fn eval_sequence(
    phrases: &[String],
    options: &ConnectOptions,
    mut submit: impl FnMut(&str, Value) -> io::Result<Value>,
) -> io::Result<Value> {
    let mut replies = Vec::new();
    for phrase in phrases {
        let mut reply = if phrase == "-" {
            let mut source = String::new();
            io::stdin().read_to_string(&mut source)?;
            submit("evalBuffer", json!({"text":source, "file":"<stdin>"}))?
        } else {
            match route_connect_line(phrase, false) {
                ConnectCommandRoute::LocalError(message) => failure(&message),
                ConnectCommandRoute::Rpc { method, params, .. } => submit(method, params)?,
            }
        };
        normalize(&mut reply);
        let failed = reply["ok"] == false;
        if !options.json {
            print_human(&reply, options.diagnostics)?;
        }
        replies.push(reply);
        if failed && !options.keep_going {
            break;
        }
    }
    Ok(if phrases.len() == 1 {
        replies.pop().expect("single phrase evaluated")
    } else {
        let status = replies
            .iter()
            .map(|r| r["status"].as_str().unwrap_or("ok"))
            .max_by_key(|s| exit_code(s))
            .unwrap_or("ok");
        let stdout: String = replies
            .iter()
            .filter_map(|r| r["stdout"].as_str())
            .collect();
        let stderr = replies
            .iter()
            .filter_map(|r| r["stderr"].as_str())
            .filter(|s| !s.is_empty())
            .collect::<Vec<_>>()
            .join("\n");
        let diagnostics: Vec<_> = replies
            .iter()
            .filter_map(|r| r["diagnostics"].as_array())
            .flatten()
            .collect();
        json!({
            "status": status, "ok": status == "ok", "results": replies,
            "stdout": stdout, "stderr": stderr, "diagnostics": diagnostics,
        })
    })
}

/// The test runner appends its JSON report after the revision and the
/// explanation of which suites were selected. No suites means no report.
fn extract_test_report(reply: &mut Value) {
    let stdout = reply["stdout"].as_str().unwrap_or("");
    if let Some(start) = stdout.find("\n{").map(|i| i + 1)
        && let Ok(report) = serde_json::from_str::<Value>(&stdout[start..])
    {
        reply["stdout"] = json!(&stdout[..start]);
        reply["report"] = report;
    } else {
        reply["report"] = Value::Null;
    }
}

fn exit_code(status: &str) -> u8 {
    match status {
        "ok" => 0,
        "timeout" => 124,
        _ => 1,
    }
}

fn normalize(reply: &mut Value) {
    let status = if reply["timedOut"] == true {
        "timeout"
    } else if reply["ok"] == false {
        if reply["interrupted"] == true {
            "interrupted"
        } else {
            "error"
        }
    } else {
        "ok"
    };
    reply["status"] = json!(status);
    reply["ok"] = json!(status == "ok");
    if reply["stdout"].is_null() {
        reply["stdout"] = json!("");
    }
    if reply["diagnostics"].is_null() {
        reply["diagnostics"] = json!([]);
    }
    reply["stderr"] = json!(reply["error"].as_str().unwrap_or(""));
}

fn print_human(reply: &Value, diagnostics: DiagnosticsFormat) -> io::Result<()> {
    let mut out = io::stdout().lock();
    if let Some(items) = reply["results"].as_array() {
        for item in items {
            print_value(&mut out, item)?;
        }
        if let Some(stdout) = reply["failedStdout"].as_str() {
            write!(out, "{stdout}")?;
        }
    } else {
        print_value(&mut out, reply)?;
    }
    if let Some(protocol) = reply["protocol"].as_str() {
        let backend = reply["backend"].as_str().unwrap_or("unknown");
        let version = reply["version"].as_str().unwrap_or("unknown");
        writeln!(out, "backend: {backend} ({protocol}, flick {version})")?;
    }
    if let Some(items) = reply["items"].as_array() {
        for item in items {
            let label = item["label"].as_str().unwrap_or_default();
            let kind = item["kind"].as_str().unwrap_or_default();
            let detail = item["detail"].as_str().unwrap_or_default();
            writeln!(out, "{label}\t{kind}\t{detail}")?;
        }
    }
    if let Some(lost) = reply["lostBindings"].as_array()
        && !lost.is_empty()
    {
        let names: Vec<_> = lost.iter().filter_map(Value::as_str).collect();
        writeln!(out, "lost bindings: {}", names.join(", "))?;
    }
    out.flush()?;
    if reply["ok"] == false {
        let mut err = io::stderr().lock();
        if let Some(diags) = reply["diagnostics"].as_array()
            && !diags.is_empty()
        {
            for diag in diags {
                match diagnostics {
                    DiagnosticsFormat::Human => writeln!(err, "{}", format_diagnostic_line(diag))?,
                    DiagnosticsFormat::Json => write_diagnostic(&mut err, diag)?,
                }
            }
        } else {
            let message = match reply["status"].as_str() {
                Some("timeout") => "evaluation timed out",
                Some("interrupted") => "interrupted",
                _ => reply["error"].as_str().unwrap_or("evaluation failed"),
            };
            match diagnostics {
                DiagnosticsFormat::Human => writeln!(err, "{message}")?,
                DiagnosticsFormat::Json => write_diagnostic(&mut err, &json!({"message":message}))?,
            }
        }
    }
    Ok(())
}

fn write_diagnostic(out: &mut impl Write, diag: &Value) -> io::Result<()> {
    if let Some(event) = diag.get("event") {
        return writeln!(out, "{event}");
    }
    let event = json!({
        "schema-version":SCHEMA_VERSION, "type":"diagnostic", "code":diag["code"],
        "message":report::strip_ansi(diag["message"].as_str().unwrap_or_default()),
        "severity":diag["severity"].as_str().unwrap_or("error"),
        "path":diag["file"], "range":diag["byteRange"], "related":[], "fixes":[]
    });
    writeln!(out, "{event}")
}

fn print_value(out: &mut impl Write, item: &Value) -> io::Result<()> {
    if let Some(stdout) = item["stdout"].as_str() {
        write!(out, "{stdout}")?;
    }
    if let Some(display) = item
        .get("display")
        .or_else(|| item.get("output"))
        .or_else(|| item.get("summary"))
        .and_then(Value::as_str)
        && !display.is_empty()
    {
        writeln!(out, "{display}")?;
    }
    Ok(())
}
