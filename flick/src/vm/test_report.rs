//! VM test result classification and JSON/human report rendering.

use std::env;
use std::fmt::Write as _;
use std::io::{self, IsTerminal as _};

use flick_vm::reference::TestCaseResult;

use crate::args::{Color, GlobalArguments, Reporter};

#[derive(Clone)]
pub(super) struct ReportItem {
    pub(super) name: String,
    pub(super) status: &'static str,
    pub(super) place: Option<String>,
    pub(super) kind: Option<&'static str>,
    pub(super) message: Option<String>,
}

pub(super) fn push_suite_results(
    results: Vec<TestCaseResult>,
    ran: &mut Vec<ReportItem>,
    skipped: &mut Vec<ReportItem>,
) {
    for case in results {
        if case.skipped {
            skipped.push(ReportItem {
                name: case.name,
                status: "skipped",
                place: None,
                kind: None,
                message: None,
            });
        } else if case.passed {
            ran.push(ReportItem {
                name: case.name,
                status: "passed",
                place: None,
                kind: None,
                message: None,
            });
        } else {
            let (kind, message) = classify_failure(case.message.unwrap_or_default());
            ran.push(ReportItem {
                name: case.name,
                status: "failed",
                place: case.place,
                kind: Some(kind),
                message: Some(message),
            });
        }
    }
}

fn classify_failure(message: String) -> (&'static str, String) {
    if message.starts_with("timed out after ") {
        ("timeout", message)
    } else if message.starts_with("die: ") {
        ("defect", message)
    } else if message == "interrupted" {
        ("interrupted", message)
    } else if message.starts_with("fail: ") {
        ("failure", message)
    } else {
        ("assertion", message)
    }
}

pub(super) fn use_color(global: &GlobalArguments) -> bool {
    match global.color {
        Color::Always => true,
        Color::Never => false,
        Color::Auto => {
            io::stdout().is_terminal()
                && env::var_os("NO_COLOR").is_none()
                && env::var_os("TERM").is_none_or(|term| term != "dumb")
        }
    }
}

/// The report of a run as `reporter` writes it.
#[allow(clippy::too_many_lines)]
pub(super) fn render_report(
    ran: &[ReportItem],
    skipped: &[ReportItem],
    seed: u32,
    reporter: Reporter,
    color: bool,
    elapsed_ms: u128,
) -> String {
    let failed = ran.iter().filter(|r| r.status == "failed").count();
    let passed = ran.len() - failed;
    let mut out = String::new();
    match reporter {
        Reporter::Json => {
            let _ = write!(
                out,
                "{{\"seed\":{seed},\"passed\":{passed},\"failed\":{failed}"
            );
            if !skipped.is_empty() {
                let _ = write!(out, ",\"skipped\":{}", skipped.len());
            }
            out.push_str(",\"tests\":[");
            for (idx, item) in ran.iter().chain(skipped).enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                let name_json = serde_json::to_string(&item.name).expect("string json");
                let status_json = serde_json::to_string(item.status).expect("status json");
                let _ = write!(out, "{{\"name\":{name_json},\"status\":{status_json}");
                if let Some(place) = &item.place {
                    let place_json = serde_json::to_string(place).expect("place json");
                    let _ = write!(out, ",\"place\":{place_json}");
                }
                if let Some(kind) = item.kind {
                    let kind_json = serde_json::to_string(kind).expect("kind json");
                    let _ = write!(out, ",\"kind\":{kind_json}");
                }
                if let Some(msg) = &item.message {
                    let msg_json = serde_json::to_string(msg).expect("message json");
                    let _ = write!(out, ",\"message\":{msg_json}");
                }
                out.push('}');
            }
            out.push_str("]}\n");
        }
        Reporter::Human => {
            let reset = if color { "\x1b[0m" } else { "" };
            let dim = if color { "\x1b[2m" } else { "" };
            let title = if color {
                "\x1b[1;36mflick test\x1b[0m"
            } else {
                "flick test"
            };
            let _ = writeln!(out, "  {title}  {} tests\n", ran.len());
            for (idx, item) in ran.iter().enumerate() {
                let marker = if item.status == "passed" {
                    format!("{}✓{reset}", if color { "\x1b[32m" } else { "" })
                } else {
                    format!("{}✗{reset}", if color { "\x1b[31m" } else { "" })
                };
                let _ = writeln!(
                    out,
                    "  {marker} {dim}[{}/{}]{reset} {}  {dim}(0 ms){reset}",
                    idx + 1,
                    ran.len(),
                    item.name
                );
                if item.status == "failed" {
                    if let Some(place) = &item.place {
                        let _ = writeln!(out, "    {dim}{place}{reset}");
                    }
                    let kind = item.kind.unwrap_or("failure");
                    let msg = item
                        .message
                        .as_deref()
                        .unwrap_or("")
                        .replace('\n', "\n    ");
                    let _ = writeln!(out, "    {kind}: {msg}");
                }
            }
            if !skipped.is_empty() {
                let _ = writeln!(out);
                for item in skipped {
                    let _ = writeln!(out, "  {dim}- {}  (skipped){reset}", item.name);
                }
            }
            let pass_color = if color && passed > 0 { "\x1b[32m" } else { dim };
            let fail_color = if color && failed > 0 { "\x1b[31m" } else { dim };
            let also = if skipped.is_empty() {
                String::new()
            } else {
                format!(" · {dim}{}{reset} skipped", skipped.len())
            };
            let total = ran.len() + skipped.len();
            let _ = writeln!(
                out,
                "\n  Tests  {pass_color}{passed}{reset} passed · {fail_color}{failed}{reset} failed{also} · {total} total"
            );
            let _ = writeln!(out, "  Time   {dim}{elapsed_ms} ms{reset}");
            if failed > 0 {
                let _ = writeln!(out, "seed: {seed} (rerun with --seed {seed})");
            }
        }
    }
    out
}
