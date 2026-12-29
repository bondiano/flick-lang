//! `flick agent fix`: what the tool `flick_fix` does, for a person, a script
//! or a hook that runs a command.

use std::env;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::AtomicBool;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::source::SourceMap;
use serde_json::{Value, json};

use crate::args::{FixArguments, GlobalArguments};
use crate::builtins;
use crate::lsp::canonical;
use crate::lsp::session::Session;
use crate::mcp::{self, Paths, Question, Refusal, Repair, Wanted};

use super::envelope::Outcome;
use super::{Answer, Failure};

pub fn fix(options: &FixArguments, global: &GlobalArguments) -> Result<Answer<Repair>, Failure> {
    let paths = paths(&env::current_dir().unwrap_or_default(), global)?;
    let wanted = Wanted {
        path: options.path.as_deref().unwrap_or_default(),
        preview: options.preview,
        revision: None,
    };
    let done = ask(&paths, |question| {
        prepare()?;
        question.repair(&wanted)
    })?;
    let outcome = if done.is_partial() {
        Outcome::Partial
    } else {
        Outcome::Success
    };
    Ok(Answer {
        outcome,
        sources: done.sources(&paths),
        diagnostics: done.left,
        payload: done.payload,
    })
}

/// The answer to the hook whose JSON is on stdin: `PostToolUse` of Claude
/// Code, after a tool that writes the file `tool_input.file_path`.
pub fn hook(global: &GlobalArguments) -> Result<Answer<Value>, Failure> {
    let input: Value = serde_json::from_reader(io::stdin().lock()).map_err(|why| {
        let message = format!("`--hook` reads the JSON of a hook from stdin: {why}");
        failed(Diagnostic::new(codes::P018, Severity::Error, message))
    })?;
    let cwd = input["cwd"].as_str().map(PathBuf::from);
    let cwd = cwd.or_else(|| env::current_dir().ok()).unwrap_or_default();
    let mut answer = json!({});
    if let Some(path) = input["tool_input"]["file_path"].as_str() {
        let paths = paths(&cwd, global)?;
        answer = ask(&paths, |question| {
            // most edits are of other files, which need no packages
            if question.edited(path).is_some() {
                prepare()?;
            }
            question.after_edit(path)
        })?;
    }
    Ok(Answer {
        outcome: Outcome::Success,
        payload: answer,
        sources: SourceMap::default(),
        diagnostics: Vec::new(),
    })
}

fn paths(cwd: &Path, global: &GlobalArguments) -> Result<Paths, Failure> {
    let cwd = canonical(cwd);
    let root = mcp::root(&cwd, global.project.as_deref()).map_err(failed)?;
    Ok(Paths { root, cwd })
}

/// Checks the built-in packages, as a server does when it starts.
fn prepare() -> Result<(), Failure> {
    builtins::validate_fallback().map_err(failed)
}

fn ask<T>(
    paths: &Paths,
    answer: impl FnOnce(&mut Question<'_>) -> Result<T, Refusal>,
) -> Result<T, Failure> {
    let mut session = Session::new(paths.root.clone());
    let mut question = Question {
        session: &mut session,
        paths,
        cancelled: &AtomicBool::new(false),
        read: Vec::new(),
    };
    answer(&mut question).map_err(|refusal| match refusal {
        Refusal::Failed { failure, .. } => failure,
        Refusal::Cancelled => unreachable!("nobody cancels a command"),
    })
}

fn failed(diagnostic: Diagnostic) -> Failure {
    Failure::new(SourceMap::default(), vec![diagnostic])
}
