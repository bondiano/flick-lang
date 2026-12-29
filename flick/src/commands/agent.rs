//! `flick agent`: what coding agents ask about a project. Answers go to
//! stdout, the errors behind an incomplete one to stderr.

mod context;
mod render;

use std::io::{self, Write};
use std::process::ExitCode;

use crate::args::{AgentArguments, AgentQuery, GlobalArguments};
use crate::report;

pub fn agent(options: &AgentArguments, global: &GlobalArguments) -> ExitCode {
    match &options.query {
        AgentQuery::Context(options) => match context::context(options, global) {
            Ok(answer) => {
                report::render(global, &answer.sources, &answer.errors);
                let text = render::context(&answer.context);
                let _ = io::stdout().lock().write_all(text.as_bytes());
                // an unfinished edit is what the question is about: the
                // answer says so itself, and `flick check` judges the project
                ExitCode::SUCCESS
            }
            Err(failure) => {
                report::render(
                    global,
                    &failure.outcome.sources,
                    &failure.outcome.diagnostics,
                );
                failure.code()
            }
        },
    }
}
