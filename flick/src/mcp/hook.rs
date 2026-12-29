//! What a hook that runs after an edit tells the model: nothing when there is
//! nothing to know. Claude Code reads it from the output of a command and
//! from the one text item of a tool result.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use super::answer::{Found, Question, Refusal, content, limit};
use super::fix::{Repaired, Verdict, Wanted, said};
use super::target::{Paths, invalid};
use super::tools::Arguments;
use crate::commands::agent::envelope::Outcome;

/// How many diagnostics a hook lists: its text is cut at 10,000 characters.
const LISTED: usize = 10;

/// The longest list of `flick_fix`, as that of the other tools.
const LIMIT: usize = 40;

impl Question<'_> {
    pub fn fix(&mut self, asked: &Arguments) -> Result<Found, Refusal> {
        let Some(path) = &asked.path else {
            return Err(invalid("`flick_fix` needs a `path`".to_owned()).into());
        };
        let (hook, preview) = (asked.hook == Some(true), asked.preview == Some(true));
        if hook && preview {
            return Err(invalid("a `hook` has no `preview`".to_owned()).into());
        }
        if hook {
            let answer = self.after_edit(path)?;
            return Ok(Found {
                bare: Some(content(&answer, false)),
                ..Value::Null.into()
            });
        }
        let done = self.repair(&Wanted {
            path,
            preview,
            revision: asked.revision.as_deref(),
        })?;
        let partial = done.is_partial();
        let mut left: Vec<_> = done.left.iter().collect();
        let omitted = limit(&mut left, LIMIT);
        Ok(Found {
            payload: json!(done.payload),
            partial,
            errors: (left.into_iter())
                .map(|d| self.event(&done.snapshot, d))
                .collect(),
            omitted,
            bare: None,
        })
    }

    /// The Flick file of a project at `path`, which a hook is about.
    pub fn edited(&self, path: &str) -> Option<PathBuf> {
        if Path::new(path).extension().is_none_or(|e| e != "fl") {
            return None;
        }
        let full = self.paths.resolve(path).ok()?;
        (full.is_file() && self.session.manifest_of(&full) != full).then_some(full)
    }

    /// Fixes the file at `path`, which an edit has just saved, and answers as
    /// a hook. An edit of what is no module of a project is not its concern.
    pub fn after_edit(&mut self, path: &str) -> Result<Value, Refusal> {
        let quiet = json!({});
        let Some(full) = self.edited(path) else {
            return Ok(quiet);
        };
        // the disk has the newer text
        if self.session.is_open(&full) {
            self.session.buffer(&full, None);
        }
        let wanted = Wanted {
            path,
            preview: false,
            revision: None,
        };
        match self.repair(&wanted) {
            Ok(done) => Ok(answer(&done, self.paths)),
            Err(Refusal::Failed { failure, .. }) if failure.outcome == Outcome::Missing => {
                Ok(quiet)
            }
            Err(refusal) => Err(refusal),
        }
    }
}

/// The JSON of a `PostToolUse` hook for `done`; empty when the edit stands
/// as it was made.
fn answer(done: &Repaired, paths: &Paths) -> Value {
    let payload = &done.payload;
    let mut said_so = Vec::new();
    match (payload.result, &payload.refusal) {
        (Verdict::Fixed, _) => {
            let codes: BTreeSet<&str> = payload.fixes.iter().map(|fix| fix.code.as_str()).collect();
            let codes: Vec<&str> = codes.into_iter().collect();
            let lines: Vec<String> = payload.changes.iter().map(|p| p.line.to_string()).collect();
            said_so.push(format!(
                "Flick applied its safe fixes ({}) to `{}` after this edit, so the file differs from the edit at line{} {}.",
                codes.join(", "),
                payload.path,
                if lines.len() == 1 { "" } else { "s" },
                lines.join(", ")
            ));
        }
        (_, Some(refused)) => said_so.push(format!(
            "Flick left `{}` as the edit wrote it: {}.",
            payload.path, refused.message
        )),
        _ => {}
    }
    if !done.left.is_empty() {
        said_so.push("Left in this file and in the modules that use it:".to_owned());
        let listed = done.left.iter().take(LISTED);
        said_so.extend(listed.map(|d| said(&done.snapshot, paths, d)));
        let more = done.left.len().saturating_sub(LISTED);
        if more > 0 {
            said_so.push(format!("and {more} more; `flick check` lists them"));
        }
    }
    let text = said_so.join("\n");
    if done.is_partial() {
        json!({ "decision": "block", "reason": text })
    } else if text.is_empty() {
        json!({})
    } else {
        json!({ "hookSpecificOutput": { "hookEventName": "PostToolUse", "additionalContext": text } })
    }
}
