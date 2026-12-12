//! One-shot RPC commands for `flick repl --connect` (`#1023`, `#1024`).

use std::fs;
use std::io::{self, BufReader, ErrorKind, Write};
use std::path::Path;

use serde_json::{Value, json};

use super::connect::{ClientConn, parse_inspect_shortcut, send_request_sync};
use super::connect_stream::format_diagnostic_line;
use super::phrase::phrase_at_line;

pub(super) fn run_status(
    writer: &mut ClientConn,
    reader: &mut BufReader<ClientConn>,
) -> io::Result<bool> {
    let resp = send_request_sync(writer, reader, "describe", &json!({}))?;
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    if let Some(err) = resp.get("error") {
        writeln!(
            stderr,
            "{}",
            err.get("message")
                .and_then(Value::as_str)
                .unwrap_or("RPC error")
        )?;
        stderr.flush()?;
        return Ok(true);
    }
    let result = resp.get("result").cloned().unwrap_or(Value::Null);
    let backend = result
        .get("backend")
        .and_then(Value::as_str)
        .unwrap_or("unknown");
    let protocol = result
        .get("protocol")
        .and_then(Value::as_str)
        .unwrap_or("unknown");
    let version = result
        .get("version")
        .and_then(Value::as_str)
        .unwrap_or("unknown");
    writeln!(stdout, "backend: {backend} ({protocol}, flick {version})")?;
    stdout.flush()?;
    Ok(false)
}

pub(super) fn run_interrupt(
    writer: &mut ClientConn,
    reader: &mut BufReader<ClientConn>,
) -> io::Result<bool> {
    let resp = send_request_sync(writer, reader, "interrupt", &json!({}))?;
    if let Some(err) = resp.get("error") {
        let mut stderr = io::stderr();
        writeln!(
            stderr,
            "{}",
            err.get("message")
                .and_then(Value::as_str)
                .unwrap_or("interrupt RPC error")
        )?;
        stderr.flush()?;
        return Ok(true);
    }
    Ok(false)
}

pub(super) fn run_restart(
    writer: &mut ClientConn,
    reader: &mut BufReader<ClientConn>,
) -> io::Result<bool> {
    let resp = send_request_sync(writer, reader, "restart", &json!({}))?;
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    if let Some(err) = resp.get("error") {
        writeln!(
            stderr,
            "{}",
            err.get("message")
                .and_then(Value::as_str)
                .unwrap_or("restart RPC error")
        )?;
        stderr.flush()?;
        return Ok(true);
    }
    let result = resp.get("result").cloned().unwrap_or(Value::Null);
    let ok = result.get("ok").and_then(Value::as_bool).unwrap_or(true);
    if !ok {
        let msg = result
            .get("error")
            .and_then(Value::as_str)
            .unwrap_or("restart failed");
        writeln!(stderr, "{msg}")?;
        stderr.flush()?;
        return Ok(true);
    }
    let backend = result
        .get("backend")
        .and_then(Value::as_str)
        .unwrap_or("vm");
    let summary = result.get("summary").and_then(Value::as_str).unwrap_or("");
    if summary.is_empty() {
        writeln!(stdout, "restarted [{backend}]")?;
    } else {
        writeln!(stdout, "{summary}")?;
    }
    if let Some(lost) = result.get("lostBindings").and_then(Value::as_array)
        && !lost.is_empty()
    {
        let names: Vec<&str> = lost.iter().filter_map(Value::as_str).collect();
        writeln!(stdout, "lost bindings: {}", names.join(", "))?;
    }
    stdout.flush()?;
    Ok(false)
}

pub(super) fn run_eval_phrase_at(
    writer: &mut ClientConn,
    reader: &mut BufReader<ClientConn>,
    file: &Path,
    line_1based: usize,
) -> io::Result<bool> {
    if line_1based == 0 {
        return Err(io::Error::new(
            ErrorKind::InvalidInput,
            "`--line` is 1-based and must be >= 1",
        ));
    }
    let source = fs::read_to_string(file).map_err(|err| {
        io::Error::new(
            err.kind(),
            format!("failed to read `{}`: {err}", file.display()),
        )
    })?;
    let Some(phrase) = phrase_at_line(&source, line_1based - 1) else {
        return Err(io::Error::new(
            ErrorKind::InvalidInput,
            format!(
                "no evaluable Flick phrase found at `{}:{line_1based}`",
                file.display()
            ),
        ));
    };
    let params = json!({
        "file": file.display().to_string(),
        "range": phrase.lsp_range(&source),
        "text": phrase.text,
    });
    let resp = send_request_sync(writer, reader, "eval", &params)?;
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    print_oneshot_eval_response(&resp, &mut stdout, &mut stderr).map(|ok| !ok)
}

pub(super) fn run_eval_file(
    writer: &mut ClientConn,
    reader: &mut BufReader<ClientConn>,
    file: &Path,
) -> io::Result<bool> {
    let source = fs::read_to_string(file).map_err(|err| {
        io::Error::new(
            err.kind(),
            format!("failed to read `{}`: {err}", file.display()),
        )
    })?;
    let params = json!({
        "file": file.display().to_string(),
        "text": source,
    });
    let resp = send_request_sync(writer, reader, "evalBuffer", &params)?;
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    if let Some(err) = resp.get("error") {
        writeln!(
            stderr,
            "{}",
            err.get("message")
                .and_then(Value::as_str)
                .unwrap_or("RPC error")
        )?;
        stderr.flush()?;
        return Ok(true);
    }
    let result = resp.get("result").cloned().unwrap_or(Value::Null);
    if let Some(results) = result.get("results").and_then(Value::as_array) {
        for item in results {
            if let Some(out) = item.get("stdout").and_then(Value::as_str)
                && !out.is_empty()
            {
                write!(stdout, "{out}")?;
            }
            if let Some(display) = item.get("display").and_then(Value::as_str)
                && !display.is_empty()
            {
                writeln!(stdout, "{display}")?;
            }
        }
    }
    stdout.flush()?;
    if let Some(diags) = result.get("diagnostics").and_then(Value::as_array) {
        for diag in diags {
            writeln!(stderr, "{}", format_diagnostic_line(diag))?;
        }
        stderr.flush()?;
    }
    let ok = result.get("ok").and_then(Value::as_bool).unwrap_or(false);
    Ok(!ok)
}

pub(super) fn run_eval_list(
    writer: &mut ClientConn,
    reader: &mut BufReader<ClientConn>,
    phrases: &[String],
    keep_going: bool,
) -> io::Result<bool> {
    let mut had_error = false;
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    for phrase in phrases {
        if !run_one_line_sync(phrase, writer, reader, &mut stdout, &mut stderr)? {
            had_error = true;
            if !keep_going {
                break;
            }
        }
    }
    Ok(had_error)
}

fn run_one_line_sync(
    line: &str,
    writer: &mut ClientConn,
    reader: &mut BufReader<ClientConn>,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> io::Result<bool> {
    let (method, params) = if line == ":restart" {
        ("restart", json!({}))
    } else if let Some(rest) = line.strip_prefix(":backend ") {
        ("setBackend", json!({ "backend": rest.trim() }))
    } else if let Some((cmd, arg)) = parse_inspect_shortcut(line) {
        ("inspect", json!({ "kind": cmd, "target": arg }))
    } else {
        ("eval", json!({ "text": line }))
    };

    let resp = send_request_sync(writer, reader, method, &params)?;
    print_oneshot_eval_response(&resp, stdout, stderr)
}

fn print_oneshot_eval_response(
    resp: &Value,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> io::Result<bool> {
    if let Some(err) = resp.get("error") {
        writeln!(
            stderr,
            "{}",
            err.get("message")
                .and_then(Value::as_str)
                .unwrap_or("RPC error")
        )?;
        stderr.flush()?;
        return Ok(false);
    }
    let result = resp.get("result").cloned().unwrap_or(Value::Null);
    if let Some(out) = result.get("stdout").and_then(Value::as_str)
        && !out.is_empty()
    {
        write!(stdout, "{out}")?;
    }
    if result.get("ok").and_then(Value::as_bool) == Some(false) {
        if let Some(diags) = result.get("diagnostics").and_then(Value::as_array)
            && !diags.is_empty()
        {
            for diag in diags {
                writeln!(stderr, "{}", format_diagnostic_line(diag))?;
            }
        } else if result.get("interrupted").and_then(Value::as_bool) == Some(true) {
            writeln!(stderr, "interrupted")?;
        } else {
            let msg = result
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("evaluation failed");
            writeln!(stderr, "{msg}")?;
        }
        stderr.flush()?;
        return Ok(false);
    }
    if let Some(display) = result
        .get("display")
        .or_else(|| result.get("output"))
        .or_else(|| result.get("summary"))
        .and_then(Value::as_str)
        && !display.is_empty()
    {
        writeln!(stdout, "{display}")?;
    }
    stdout.flush()?;
    Ok(true)
}
