//! `flick agent`: what coding agents ask about a project, the fixes they
//! need no model for, and what the project tells them about Flick. An answer
//! goes to stdout, and the errors behind an incomplete one to stderr; with
//! `--json` both are one value on stdout.

mod claude;
mod context;
pub(crate) mod diff;
pub(crate) mod envelope;
mod fix;
mod init;
mod insert;
mod render;
mod section;

pub(crate) use context::{missed, missing};

use std::any::Any;
use std::ffi::OsString;
use std::io::{self, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::process::ExitCode;
use std::slice;

use clap::CommandFactory;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::source::SourceMap;
use serde::Serialize;

use crate::args::{AgentArguments, AgentQuery, CommandArguments, GlobalArguments};
use crate::{command, report};
use envelope::{Candidates, Outcome};

/// What a query found.
struct Answer<P> {
    outcome: Outcome,
    payload: P,
    sources: SourceMap,
    diagnostics: Vec<Diagnostic>,
}

/// Why a query has no answer.
pub(crate) struct Failure {
    pub outcome: Outcome,
    /// What the target could have meant.
    pub candidates: Vec<String>,
    pub sources: Box<SourceMap>,
    pub diagnostics: Vec<Diagnostic>,
}

impl Failure {
    pub fn new(sources: SourceMap, diagnostics: Vec<Diagnostic>) -> Self {
        Self {
            outcome: Outcome::of(&diagnostics),
            candidates: Vec::new(),
            sources: sources.into(),
            diagnostics,
        }
    }

    fn report(self, command: &str, json: bool, global: &GlobalArguments) -> ExitCode {
        if json {
            let missed = matches!(self.outcome, Outcome::Missing | Outcome::Ambiguous);
            let payload = missed.then_some(Candidates {
                candidates: self.candidates,
            });
            let diagnostics = report::promoted(global, &self.diagnostics);
            envelope::print(
                Some(command),
                self.outcome,
                payload,
                &self.sources,
                &diagnostics,
            );
        } else {
            report::render(global, &self.sources, &self.diagnostics);
        }
        self.outcome.code()
    }
}

pub fn agent(options: &AgentArguments, global: &GlobalArguments) -> ExitCode {
    let (name, json) = (options.query.name(), options.json);
    match &options.query {
        AgentQuery::Context(options) => {
            let found = guarded(|| context::context(options, global));
            respond(name, json, global, found, render::context)
        }
        AgentQuery::Init(options) => {
            let done = guarded(|| init::init(options, global));
            respond(name, json, global, done, render::init)
        }
        AgentQuery::Fix(options) if options.hook => {
            let done = guarded(|| fix::hook(global));
            // the form of the hook, whatever `--json` says
            respond(name, false, global, done, render::hook)
        }
        AgentQuery::Fix(options) => {
            let done = guarded(|| fix::fix(options, global));
            respond(name, json, global, done, render::fix)
        }
    }
}

/// Reports what stopped `options` before its query ran.
pub fn refused(
    options: &AgentArguments,
    global: &GlobalArguments,
    stopped: command::Outcome,
) -> ExitCode {
    Failure::new(stopped.sources, stopped.diagnostics).report(
        options.query.name(),
        options.json,
        global,
    )
}

/// Reports arguments clap rejects as JSON when they ask `flick agent` for
/// it; `None` when they do not.
pub fn rejected(argv: &[OsString], error: &clap::Error) -> Option<ExitCode> {
    let given = |word: &str| argv.iter().any(|arg| arg == word);
    if !given("--json") {
        return None;
    }
    let read = (CommandArguments::command().ignore_errors(true))
        .try_get_matches_from(argv)
        .ok()?;
    let query = match read.subcommand() {
        Some(("agent", agent)) => agent.subcommand_name(),
        // a wrong option before the command hides it
        None if given("agent") => None,
        _ => return None,
    };
    let text = error.render().to_string();
    // the usage and the way to the help are for a person
    let end = ["\n\nUsage:", "\n\nFor more information"]
        .iter()
        .filter_map(|hint| text.find(hint))
        .min();
    let message = text[..end.unwrap_or(text.len())].trim();
    let message = message.strip_prefix("error: ").unwrap_or(message);
    let diagnostic = Diagnostic::new(codes::P018, Severity::Error, message);
    envelope::print(
        query,
        Outcome::Invalid,
        None::<()>,
        &SourceMap::default(),
        slice::from_ref(&diagnostic),
    );
    Some(Outcome::Invalid.code())
}

fn respond<P: Serialize>(
    command: &str,
    json: bool,
    global: &GlobalArguments,
    found: Result<Answer<P>, Failure>,
    text: impl FnOnce(&P) -> String,
) -> ExitCode {
    let answer = match found {
        Ok(answer) => answer,
        Err(failure) => return failure.report(command, json, global),
    };
    if json {
        let diagnostics = report::promoted(global, &answer.diagnostics);
        envelope::print(
            Some(command),
            answer.outcome,
            Some(answer.payload),
            &answer.sources,
            &diagnostics,
        );
    } else {
        report::render(global, &answer.sources, &answer.diagnostics);
        let text = text(&answer.payload);
        let _ = io::stdout().lock().write_all(text.as_bytes());
    }
    answer.outcome.code()
}

/// `query`, with a panic of the compiler as a failure: a caller that reads
/// stdout gets an answer either way.
fn guarded<P>(query: impl FnOnce() -> Result<Answer<P>, Failure>) -> Result<Answer<P>, Failure> {
    catch_unwind(AssertUnwindSafe(query)).unwrap_or_else(|panic| {
        let message = format!("internal error: {}", said(panic.as_ref()));
        let diagnostic = Diagnostic::new(codes::P003, Severity::Error, message);
        Err(Failure::new(SourceMap::default(), vec![diagnostic]))
    })
}

fn said(panic: &(dyn Any + Send)) -> &str {
    (panic.downcast_ref::<&str>().copied())
        .or_else(|| panic.downcast_ref::<String>().map(String::as_str))
        .unwrap_or("the compiler stopped")
}

#[cfg(test)]
mod tests {
    use super::{Answer, Outcome, guarded};

    #[test]
    fn a_panic_is_an_internal_failure_with_its_message() {
        let failure = guarded(|| -> Result<Answer<()>, _> { panic!("lost {}", "the plot") })
            .err()
            .expect("a failure");
        assert_eq!(failure.outcome, Outcome::Internal);
        assert_eq!(
            failure.diagnostics[0].message,
            "internal error: lost the plot"
        );
    }
}
