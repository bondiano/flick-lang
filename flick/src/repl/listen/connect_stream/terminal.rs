//! Translate live session queries and notifications at the transport boundary.
//! The editor, key bindings, history, and highlighting are the local REPL's.

use std::io::{self, Write};
use std::ops::Range;
use std::path::Path;
use std::sync::atomic::Ordering;
use std::sync::{Arc, mpsc};
use std::time::Instant;

use flick_core::ide::Help;
use flick_core::repl::ReplCompletion;
use reedline::ExternalOutput;
use serde_json::{Value, json};

use super::{StreamSession, submit_stream_line};
use crate::lsp::protocol;
use crate::repl::config::{self, SetOutcome};
use crate::repl::editor::{TerminalEditor, read_paste_block_tty};
use crate::repl::engine::SignatureHandle;
use crate::repl::session_io::edit_phrase_in_editor;
use crate::repl::{DispatchOutcome, DispatchState};

/// A reader must never block on a full message queue while the editor waits
/// for the RPC reply following those messages.
pub(super) struct Notifications(pub mpsc::Receiver<String>);

impl ExternalOutput for Notifications {
    fn drain(&mut self) -> io::Result<Vec<String>> {
        Ok(self.0.try_iter().collect())
    }
}

fn completion(item: &Value) -> Option<ReplCompletion> {
    const KINDS: &[&str] = &[
        "local",
        "value",
        "constructor",
        "type",
        "module",
        "field",
        "operation",
        "keyword",
        "command",
        "option",
        "file",
        "dir",
    ];
    let kind = item["kind"].as_str()?;
    Some(ReplCompletion {
        label: item["label"].as_str()?.to_owned(),
        kind: KINDS
            .iter()
            .copied()
            .find(|k| *k == kind)
            .unwrap_or("symbol"),
        detail: item["detail"].as_str().map(str::to_owned),
        documentation: item["documentation"].as_str().map(str::to_owned),
    })
}

fn signature(value: &Value) -> Option<Help> {
    let params = value["params"]
        .as_array()?
        .iter()
        .map(|p| {
            Some((
                u32::try_from(p["from"].as_u64()?).ok()?,
                u32::try_from(p["to"].as_u64()?).ok()?,
            ))
        })
        .collect::<Option<_>>()?;
    Some(Help {
        label: value["label"].as_str()?.to_owned(),
        params,
        active: usize::try_from(value["active"].as_u64()?).ok()?,
    })
}

pub(super) fn error_range(phrase: &str, diag: &Value) -> Option<Range<usize>> {
    if diag["severity"] != "error" {
        return None;
    }
    let at = |key: &str| protocol::offset(phrase.trim(), &diag["range"][key]) as usize;
    Some(at("start")..at("end"))
}

pub(super) fn run(
    session: &Arc<StreamSession>,
    project_root: &Path,
    color: bool,
    messages: Notifications,
    capabilities: &Value,
) -> io::Result<()> {
    let mut stderr = io::stderr();
    let (mut state, warning) = DispatchState::load(color, true, false, None);
    if let Some(warning) = warning {
        writeln!(stderr, "{warning}")?;
    }
    let completions = Arc::clone(session);
    let signatures = Arc::clone(session);
    let mut editor = TerminalEditor::open(
        &state,
        Some(project_root.to_owned()),
        Arc::clone(&session.epoch),
        Arc::clone(&session.module),
        Some(Arc::new(move |text, at, dotted| {
            let params = json!({"text": text, "offset": at.saturating_add(u32::from(dotted))});
            let Ok(reply) = completions.send_request("complete", &params) else {
                return Vec::new();
            };
            reply["result"]["items"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(completion)
                .collect()
        })),
        (capabilities["signatureHelp"] == true).then(|| {
            Arc::new(move |text: &str, at: u32| {
                let params = json!({"text":text, "offset":at});
                signature(&signatures.send_request("signatureHelp", &params).ok()?["result"])
            }) as SignatureHandle
        }),
        &mut stderr,
    )?;
    editor.line = editor
        .line
        .with_external_printer(messages)
        .with_break_signal(Arc::clone(&session.break_signal));
    while let Some(mut line) = editor.read(&mut stderr)? {
        let input = line.trim();
        let (cmd, rest) = input.split_once(char::is_whitespace).unwrap_or((input, ""));
        match cmd {
            ":q" | ":quit" => break,
            ":set" => {
                if rest.split_whitespace().next() == Some("timeout")
                    && capabilities["timeoutMs"] != true
                {
                    writeln!(
                        stderr,
                        "the connected server does not support timeouts, restart it with an updated flick"
                    )?;
                } else {
                    apply_setting(&mut editor, &mut state, rest.trim())?;
                }
                continue;
            }
            ":paste" if rest.is_empty() => {
                session.interrupt.store(false, Ordering::Release);
                let Some(block) = read_paste_block_tty(&mut stderr, &session.interrupt)? else {
                    continue;
                };
                line = block;
            }
            ":edit" => match edit(session, rest.trim())? {
                Ok(Some(edited)) => line = edited,
                Ok(None) => continue,
                Err(msg) => {
                    writeln!(stderr, "{msg}")?;
                    continue;
                }
            },
            _ => {}
        }
        if line.trim().is_empty() {
            continue;
        }
        let started = Instant::now();
        submit_stream_line(session, &line, Some((&editor, &state)))?;
        if let Ok(backend) = session.backend.lock() {
            editor.finished(&line, &backend, started);
        }
    }
    Ok(())
}

fn apply_setting(
    editor: &mut TerminalEditor,
    state: &mut DispatchState,
    args: &str,
) -> io::Result<()> {
    if args.is_empty() {
        for setting in ["editmode", "timeout"] {
            apply_setting(editor, state, setting)?;
        }
        return Ok(());
    }
    if !matches!(args.split_whitespace().next(), Some("editmode" | "timeout")) {
        eprintln!("connected terminal settings: editmode, timeout");
        return Ok(());
    }
    match config::apply_set_session(args, &mut state.settings, state.config_path.as_deref()) {
        SetOutcome::Ok {
            message,
            changed_mode,
        } => {
            if let Some(mode) = changed_mode {
                editor.apply(DispatchOutcome::SwitchEditMode(mode));
            }
            writeln!(io::stdout(), "{message}")?;
            Ok(())
        }
        SetOutcome::Error(msg) => {
            writeln!(io::stderr(), "{msg}")?;
            Ok(())
        }
    }
}

fn edit(session: &StreamSession, args: &str) -> io::Result<Result<Option<String>, String>> {
    if !args.is_empty() && args.parse::<usize>().is_err() {
        return Ok(edit_phrase_in_editor(args));
    }
    let id = args.parse::<usize>().ok();
    let params = if id.is_none() {
        json!({"limit":1})
    } else {
        json!({})
    };
    let reply = session.send_request("history", &params)?;
    let source = reply["result"]["entries"]
        .as_array()
        .into_iter()
        .flatten()
        .find(|e| id.is_none_or(|id| e["id"] == id))
        .and_then(|e| e["source"].as_str());
    if source.is_none() && id.is_some() {
        return Ok(Err(format!("no phrase {args} in session history")));
    }
    Ok(edit_phrase_in_editor(source.unwrap_or_default()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replies_preserve_kinds_docs_and_utf8_parameters() {
        let item = completion(
            &json!({"label":"name","kind":"field","detail":"String","documentation":"Name"}),
        )
        .expect("completion item");
        assert_eq!(
            (item.kind, item.documentation.as_deref()),
            ("field", Some("Name"))
        );
        let sig = json!({"label":"id : α -> α","params":[{"from":5,"to":7}],"active":0});
        let help = signature(&sig).expect("valid signature");
        assert_eq!(help.params, [(5, 7)]);
        assert!(signature(&Value::Null).is_none());
    }

    #[test]
    fn diagnostic_positions_restore_the_submitted_line_after_a_non_bmp_character() {
        let line = "let f x =\n  \"🐝\" ++ 1";
        let d = json!({"severity":"error","range":{"start":{"line":1,"character":10},"end":{"line":1,"character":11}}});
        let range = error_range(line, &d).expect("error range");
        assert_eq!(&line[range], "1");
    }
}
