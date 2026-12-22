//! One-shot REPL arguments, output format and process exit status.

use std::io::{self, IsTerminal as _};
use std::path::PathBuf;
use std::process::ExitCode;

use flick_core::diagnostics::{Diagnostic, Severity, codes, render};
use flick_core::source::SourceMap;

use super::resolve_repl_color;
use crate::args::{DiagnosticsFormat, GlobalArguments, ReplArguments};
use crate::repl::listen::connect::{ConnectAction, ConnectOptions};

pub(super) fn one_shot_options(
    options: &ReplArguments,
    global: &GlobalArguments,
) -> Result<ConnectOptions, &'static str> {
    let query = [
        ("type", &options.type_expr),
        ("doc", &options.doc),
        ("search", &options.search),
        ("deps", &options.deps),
        ("impact", &options.impact),
    ]
    .into_iter()
    .find_map(|(kind, target)| {
        target.as_ref().map(|name| ConnectAction::Inspect {
            kind,
            target: name.clone(),
        })
    });
    let action = if let Some(query) = query {
        query
    } else if let Some(text) = &options.complete {
        ConnectAction::Complete(text.clone())
    } else if options.test_affected {
        ConnectAction::TestAffected
    } else if options.interrupt {
        ConnectAction::Interrupt
    } else if options.restart {
        ConnectAction::Restart
    } else if options.status {
        ConnectAction::Status
    } else if let Some(path) = options.eval_file.clone() {
        ConnectAction::EvalFile(path)
    } else if let (Some(file), Some(line)) = (options.file.clone(), options.line) {
        ConnectAction::EvalPhraseAt { file, line }
    } else if !options.eval.is_empty() {
        ConnectAction::Eval(options.eval.clone())
    } else if options.format == Some(DiagnosticsFormat::Json) || options.timeout.is_some() {
        if io::stdin().is_terminal() {
            return Err("use --format json or --timeout with a one-shot operation or piped input");
        }
        ConnectAction::Eval(vec!["-".to_owned()])
    } else {
        ConnectAction::Interactive
    };
    Ok(ConnectOptions {
        action,
        auto_start: options.start,
        keep_going: options.keep_going,
        target_backend: options.target.clone(),
        explicit_project: global.project.as_deref().map(PathBuf::from),
        color: resolve_repl_color(
            global.color,
            io::stdin().is_terminal(),
            io::stdout().is_terminal(),
        ),
        json: options.format == Some(DiagnosticsFormat::Json),
        diagnostics: global.diagnostics,
        timeout: options.timeout,
    })
}

pub(super) fn finish_action(result: io::Result<u8>, batch: &ConnectOptions) -> ExitCode {
    match result {
        Ok(code) => ExitCode::from(code),
        Err(err) => {
            if batch.json {
                println!(
                    "{}",
                    serde_json::json!({"ok":false, "status":"error", "error":err.to_string(), "stderr":err.to_string(), "stdout":"", "diagnostics":[]})
                );
            } else if batch.diagnostics == DiagnosticsFormat::Json {
                let diag = Diagnostic::new(codes::P007, Severity::Error, err.to_string());
                eprint!("{}", render::render_json(&SourceMap::default(), &[diag]));
            } else {
                eprintln!("repl error: {err}");
            }
            ExitCode::from(match err.kind() {
                io::ErrorKind::NotConnected => 3,
                io::ErrorKind::InvalidInput => 2,
                _ => 1,
            })
        }
    }
}
