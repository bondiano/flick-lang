//! `:test`: the project's tests, as the accepted revision has them, run by the
//! runner of `flick test --target vm` in VMs apart from the live session.

use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::{env, iter};

use clap::Parser;
use flick_core::diagnostics::Severity;
use flick_core::project::normalize;
use flick_vm::stdlib::with_host_interrupt;

use super::engine::notify_execution_start;
use super::engine_types::EngineResponse;
use super::vm_breakpoints::error;
use super::vm_engine::VmReplEngine;
use crate::args::TestArguments;
use crate::commands::build::hooks;
use crate::vm::test::{TestError, run_compiled, setup};

/// The options of `flick test` that `:test` takes.
#[derive(Parser)]
#[command(name = ":test")]
struct TestCommand {
    /// Runs only the suites the change of the last accepted revision reaches.
    #[arg(long)]
    affected: bool,
    #[command(flatten)]
    options: TestArguments,
}

/// `args` as `flick test` reads them, with the VM's `--native on|off` that
/// the CLI attaches from the backend's declared options, and whether to run
/// only the affected suites.
fn parse(args: &str) -> Result<(TestArguments, bool), String> {
    // shortcut: words split on whitespace, no quoting; quote support when a filter needs spaces
    let mut words = args.split_whitespace();
    let mut rest = Vec::new();
    let mut backend_options = BTreeMap::new();
    while let Some(word) = words.next() {
        let native = match word.strip_prefix("--native") {
            Some("") => words.next(),
            Some(value) => value.strip_prefix('='),
            None => {
                rest.push(word);
                continue;
            }
        };
        let Some(value @ ("on" | "off")) = native else {
            return Err("`--native` takes `on` or `off`".to_owned());
        };
        backend_options.insert("native".to_owned(), vec![value.to_owned()]);
    }
    let TestCommand {
        affected,
        mut options,
    } = TestCommand::try_parse_from(iter::once(":test").chain(rest))
        .map_err(|err| err.to_string().trim_end().to_owned())?;
    if options.watch {
        return Err("`:test` does not take `--watch`; run `:reload` and `:test` again".to_owned());
    }
    if options
        .target
        .as_deref()
        .is_some_and(|target| target != "vm")
    {
        return Err("`:test` runs tests on the VM only".to_owned());
    }
    options.backend_options = backend_options;
    Ok((options, affected))
}

impl VmReplEngine {
    pub(super) fn vm_run_tests(
        &mut self,
        args: &str,
        interrupt: &Arc<AtomicBool>,
    ) -> EngineResponse {
        if !self.session.has_external_project() {
            return error("`:test` needs a project: start the REPL in a project directory");
        }
        let (options, affected) = match parse(args) {
            Ok(parsed) => parsed,
            Err(message) => return error(message),
        };
        let cwd = env::current_dir().unwrap_or_default();
        let wanted = options
            .paths
            .iter()
            .map(|p| normalize(&cwd.join(p)))
            .collect();
        let mut setup = match setup(&options, self.session.project(), wanted) {
            Ok(setup) => setup,
            Err(diagnostics) => return error(self.render_diagnostics(&diagnostics)),
        };
        let revision = self.session.project_revision();
        let (mut diagnostics, mut compilation) =
            self.session.compile_accepted_tests(setup.target());
        hooks::ir(
            Some(self.session.project()),
            &mut compilation,
            &mut diagnostics,
        );
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            return error(self.render_diagnostics(&diagnostics));
        }
        let mut stdout = format!("tests of {revision}");
        if self.session.accepted_sources_changed() {
            stdout.push_str(" (the files changed since; `:reload` to test them)");
        }
        stdout.push('\n');
        if affected {
            let affected = self.session.affected_tests(&compilation);
            stdout.push_str(&affected.explanation);
            if let Some(suites) = affected.suites
                && !setup.narrow(suites)
            {
                return EngineResponse::Output {
                    stdout,
                    result: None,
                };
            }
        }
        let color = self.print_options.color;
        let sources = self.session.sources();
        notify_execution_start();
        let project = self.session.project();
        let run = with_host_interrupt(Arc::clone(interrupt), || {
            run_compiled(
                &setup,
                Some(project),
                &compilation,
                &options,
                color,
                sources,
            )
        });
        let report = match run {
            Ok(report) => report,
            Err(TestError::Diagnostics(diagnostics)) => {
                return error(self.render_diagnostics(&diagnostics));
            }
            Err(TestError::Runner(message)) => return error(message),
        };
        stdout.push_str(&report.text);
        // the VM takes the flag back when it stops the running test
        if report.interrupted {
            EngineResponse::Interrupted { stdout }
        } else if report.failed {
            EngineResponse::Error {
                stdout,
                message: format!("tests of {revision} failed"),
            }
        } else {
            EngineResponse::Output {
                stdout,
                result: None,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::parse;

    #[test]
    fn native_is_taken_apart_from_the_cli_options() {
        let (options, affected) =
            parse("--native on --filter doubles test/App/CalcTest.fl").expect("options");
        assert!(!affected);
        assert_eq!(options.backend_options["native"], ["on"]);
        assert_eq!(options.filter.as_deref(), Some("doubles"));
        assert_eq!(options.paths, ["test/App/CalcTest.fl"]);
        assert!(parse("--native=off").is_ok());
        assert!(parse("--native maybe").is_err());
        assert!(parse("--watch").is_err());
        assert!(parse("--target js").is_err());
        assert!(parse("--bogus").is_err());
        assert!(
            parse("--affected --seed 3")
                .is_ok_and(|(options, affected)| affected && options.seed == Some(3))
        );
    }
}
