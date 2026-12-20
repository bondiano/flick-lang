//! File-writing and human/JSON reporting for `flick migrate unified-effects`.

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::Host;
use serde_json::json;

use super::unified_effects::FilePlan;
use crate::command::Outcome;
use crate::sources::FsHost;

pub(super) fn write_plans(plans: &[FilePlan], outcome: &mut Outcome) -> Vec<PathBuf> {
    let mut written = Vec::new();
    for plan in plans {
        let error = |message: String| Diagnostic::new(codes::P004, Severity::Error, message);
        let shown = plan.path.display();
        if fs::read_to_string(&plan.path).ok().as_deref() != Some(plan.original.as_str()) {
            outcome.diagnostics.push(error(format!(
                "`{shown}` changed while it was migrated; run the migration again"
            )));
            continue;
        }
        match fs::write(&plan.path, &plan.migrated) {
            Ok(()) => written.push(plan.path.clone()),
            Err(err) => outcome
                .diagnostics
                .push(error(format!("cannot write `{shown}`: {err}"))),
        }
    }
    written
}

pub(super) fn human_report(
    plans: &[FilePlan],
    written: &[PathBuf],
    remaining: &[String],
    write: bool,
) -> String {
    let mut out = String::new();
    if plans.is_empty() && remaining.is_empty() {
        return "nothing to migrate: unified effects are already up to date\n".into();
    }
    for plan in plans {
        let _ = writeln!(
            out,
            "{}: {} effect edit(s), {} empty arrow(s) stripped",
            plan.shown, plan.edits_applied, plan.empty_arrows_stripped
        );
    }
    let total_edits: usize = plans.iter().map(|p| p.edits_applied).sum();
    let total_stripped: usize = plans.iter().map(|p| p.empty_arrows_stripped).sum();
    if !plans.is_empty() {
        if write {
            let _ = writeln!(
                out,
                "applied {total_edits} effect edit(s) and stripped {total_stripped} empty arrow(s) across {} file(s)",
                written.len()
            );
        } else {
            let _ = writeln!(
                out,
                "{total_edits} effect edit(s) and {total_stripped} empty arrow(s) across {} file(s); run with `--write` to apply",
                plans.len()
            );
        }
    }
    if !remaining.is_empty() {
        let _ = writeln!(out, "remaining manual items ({}):", remaining.len());
        for item in remaining {
            let _ = writeln!(out, "  {item}");
        }
    }
    out
}

pub(super) fn json_report(
    host: &FsHost,
    plans: &[FilePlan],
    written: &[PathBuf],
    remaining: &[String],
) -> String {
    let files: Vec<_> = plans
        .iter()
        .map(|p| {
            json!({
                "path": p.shown,
                "edits_applied": p.edits_applied,
                "empty_arrows_stripped": p.empty_arrows_stripped,
            })
        })
        .collect();
    let written: Vec<_> = written.iter().map(|p| host.display(p)).collect();
    let mut out = json!({
        "files": files,
        "written": written,
        "remaining": remaining,
    })
    .to_string();
    out.push('\n');
    out
}
