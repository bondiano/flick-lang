//! The result of an IR hook in a file of the project: a build checks it and
//! takes it from there, and `flick build --freeze` writes it.

use std::path::{Path, PathBuf};
use std::{fmt, fs};

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::identity::ArtifactHash;
use flick_core::ir::region::certified::Accepted;
use flick_core::ir::region::run::{Estimate, Outcome, Report, Request, Run};
use flick_core::project::Project;
use flick_ir::{ItemKind, Module};

use super::ir::{Evidence, Given, Made, certified, installed};

/// The file that `[plugins.<package>]` names.
pub(super) struct Frozen<'a> {
    package: &'a str,
    /// As the manifest writes it.
    name: &'a str,
    path: PathBuf,
    required: bool,
}

impl<'a> Frozen<'a> {
    pub(super) fn of(project: &'a Project, package: &'a str) -> Option<Self> {
        let grants = project.config.plugins.get(package)?;
        let name = grants.frozen.as_deref()?;
        Some(Self {
            package,
            name,
            path: project.root.join(name),
            required: grants.frozen_required,
        })
    }

    /// The program of the file, if the installed `component` made it of the program
    /// of this build. Nobody runs the component.
    ///
    /// # Errors
    ///
    /// What the build says of a file that gives it no program: it is no answer
    /// for this build, or the plugin found nothing to change.
    pub(super) fn replay(
        &self,
        component: Option<&Path>,
        given: &Given,
    ) -> Result<Made, Vec<Diagnostic>> {
        let read = || {
            let bytes = fs::read(&self.path).map_err(|why| format!("it cannot be read: {why}"))?;
            let run = Run::decode(&bytes).map_err(|why| format!("it is damaged: {why}"))?;
            let component = installed(component)
                .map_err(|why| format!("the plugin of the package cannot be read: {why}"))?;
            let wanted = self.request(component, given);
            let check = |result: &_| certified(result, given);
            let accepted = (run.replay(&wanted, check)).map_err(|why| why.to_string())?;
            Ok::<_, String>((run, accepted))
        };
        let (run, accepted) = read().map_err(|why| vec![self.unused(&why)])?;
        match (run.outcome, accepted) {
            (Outcome::Program { result, .. }, Some(accepted)) => {
                let evidence = Evidence { result, accepted };
                Ok(Made::checked(run.request.component, evidence))
            }
            (Outcome::Nothing(why), _) => Err(vec![self.nothing(&why)]),
            (Outcome::Program { .. }, None) | (Outcome::Machines(_), _) => {
                unreachable!("a replay gives the program that it checked")
            }
        }
    }

    fn request(&self, component: ArtifactHash, given: &Given) -> Request {
        Request {
            plugin: self.package.into(),
            component,
            input: ArtifactHash::from_payload(given.input),
        }
    }

    /// Writes what the plugin made of the program, once it was checked.
    ///
    /// # Errors
    ///
    /// When there is no evidence to write, or the file cannot be written.
    pub(super) fn write(&self, made: &Made, given: &Given) -> Result<(), Diagnostic> {
        let Some(Evidence { result, accepted }) = &made.evidence else {
            return Err(self.unwritten());
        };
        let claims = accepted.claims().to_vec();
        let run = Run {
            request: self.request(made.component, given),
            report: report(given, accepted),
            outcome: if claims.is_empty() {
                Outcome::Nothing("the plugin changed nothing".into())
            } else {
                Outcome::Program {
                    result: result.clone(),
                    claims,
                }
            },
        };
        let bytes = run.encode().ok_or_else(|| self.unwritten())?;
        let directory = self.path.parent().map_or(Ok(()), fs::create_dir_all);
        (directory.and_then(|()| fs::write(&self.path, bytes))).map_err(|why| {
            let message = format!("cannot write `{}`: {why}", self.name);
            Diagnostic::new(codes::P013, Severity::Error, message)
        })
    }

    /// That `--freeze` left the file as it was.
    pub(super) fn unwritten(&self) -> Diagnostic {
        let Self { package, name, .. } = self;
        let message = format!(
            "`{name}` was not written: plugin `{package}` gave no result with evidence that holds"
        );
        Diagnostic::new(codes::P047, Severity::Warning, message)
    }

    /// That the file changes nothing. Nobody can check that there is nothing to
    /// find, so the build says what it goes by.
    fn nothing(&self, why: &str) -> Diagnostic {
        let message = format!("{self} replaced nothing in the IR of this build: it says `{why}`");
        Diagnostic::new(codes::P048, Severity::Note, message)
    }

    fn unused(&self, why: &str) -> Diagnostic {
        let (severity, then) = if self.required {
            (Severity::Error, "the project requires it")
        } else {
            (Severity::Warning, "the build goes on without it")
        };
        let message = format!(
            "{self} is not used: {why}; {then}, and `flick build --freeze` makes a new one"
        );
        Diagnostic::new(codes::P047, severity, message)
    }
}

impl fmt::Display for Frozen<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self { package, name, .. } = self;
        write!(f, "the frozen result of plugin `{package}` in `{name}`")
    }
}

/// What a build can say of the quality: the size of the program. It measures
/// nothing, and does not know what the plugin searched.
fn report(given: &Given, accepted: &Accepted) -> Report {
    Report {
        estimates: vec![Estimate {
            metric: "IR nodes".into(),
            before: nodes(&given.program.modules),
            after: nodes(accepted.program()),
        }],
        ..Report::default()
    }
}

fn nodes(modules: &[Module]) -> u64 {
    let mut count = 0;
    let mut left = Vec::new();
    for item in modules.iter().flat_map(|module| &module.items) {
        match &item.kind {
            ItemKind::Value { body, .. } => left.push(body),
            ItemKind::Instance { methods, .. } => left.extend(methods.iter().map(|(_, it)| it)),
            _ => {}
        }
    }
    while let Some(node) = left.pop() {
        count += 1;
        node.each_child(&mut |child| left.push(child));
    }
    count
}
