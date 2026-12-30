//! `flick spec`: what the specs of the project say of its machines. The code
//! is read as `flick inspect --emit machine` reads it, and nothing is built.

use std::process::ExitCode;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::{Compilation, Descriptions, FoundMachine, FoundSpec, TargetOverride};
use flick_core::source::SourceMap;
use flick_explore::{Run, Spec, Verdict, run, spec as read};
use flick_spec::{Machine, Place, Reader, Unsupported, declared};

use super::inspect::compile_on;
use crate::args::{GlobalArguments, SpecCommand};
use crate::command::Outcome;
use crate::sources::FsHost;

/// Runs the command; an error is why the project does not compile, or names
/// no such spec.
pub fn spec(command: &SpecCommand, global: &GlobalArguments) -> Result<ExitCode, Outcome> {
    // a clause for a target is only a promise to do what the body does
    let bodies = TargetOverride {
        disable_native_overrides: true,
        ..TargetOverride::default()
    };
    let (sources, _, compilation) = compile_on(
        &FsHost::without_backends(),
        global.project.as_deref(),
        &[],
        &[],
        Some(&bodies),
    )?;
    let names = match command {
        SpecCommand::Check(options) | SpecCommand::Test(options) => &options.names,
    };
    let report = Report::new(&compilation, &sources, names);
    if let Some(unknown) = report.unknown(names) {
        return Err(Outcome {
            diagnostics: vec![Diagnostic::new(codes::P018, Severity::Error, unknown)],
            sources,
        });
    }
    if report.specs.is_empty() {
        println!("no specs: no module has a `spec` block");
        return Ok(ExitCode::SUCCESS);
    }
    let good = match command {
        SpecCommand::Check(_) => report.check(),
        SpecCommand::Test(_) => report.test(),
    };
    Ok(ExitCode::from(u8::from(!good)))
}

struct Report<'a> {
    sources: &'a SourceMap,
    code: Descriptions<'a>,
    machines: Vec<FoundMachine>,
    specs: Vec<FoundSpec>,
    all: Vec<String>,
}

/// The name in the source of the value a block gives.
fn named(name: &str) -> &str {
    name.split('$').next().unwrap_or(name)
}

impl<'a> Report<'a> {
    fn new(compilation: &'a Compilation, sources: &'a SourceMap, names: &[String]) -> Self {
        let code = Descriptions::new(&compilation.modules);
        let mut specs = code.specs();
        // the specs of a package are its own to check
        specs.retain(|spec| spec.value.package.is_none());
        let all = (specs.iter()).map(|spec| named(&spec.value.name).to_owned());
        let all = all.collect();
        specs.retain(|spec| {
            names.is_empty() || names.iter().any(|name| name == named(&spec.value.name))
        });
        Self {
            sources,
            machines: code.machines(),
            code,
            specs,
            all,
        }
    }

    /// What to say of the names that no spec has.
    fn unknown(&self, names: &[String]) -> Option<String> {
        let name = names.iter().find(|name| !self.all.contains(name))?;
        Some(if self.all.is_empty() {
            format!("no spec is named `{name}`: no module has a `spec` block")
        } else {
            let all = self.all.join("`, `");
            format!("no spec is named `{name}`; the project has `{all}`")
        })
    }

    /// The machine of a spec, the spec itself, or what keeps them from being
    /// checked.
    fn read(
        &self,
        reader: &mut Reader<'_>,
        spec: &FoundSpec,
    ) -> Result<(&Machine, Spec), Unsupported> {
        let refused = |what: String| Unsupported {
            what,
            at: Place::default(),
        };
        let found = (self.machines.iter())
            .find(|found| {
                let types = declared(reader, &found.value.code, &found.value.name);
                types.is_some_and(|(types, _)| types.first() == Some(&spec.state))
            })
            .ok_or_else(|| refused("a machine that has no `machine` block".into()))?;
        let machine = found.machine.as_ref().map_err(Clone::clone)?;
        if let (Some(package), false) = (&found.value.package, machine.publish) {
            return Err(refused(format!(
                "a machine whose rules `{package}` keeps to itself: its block does not say `publish model`"
            )));
        }
        Ok((machine, read(reader, &spec.value.code, &spec.value.name)?))
    }

    /// Whether every rule of the machines can be checked.
    fn check(&self) -> bool {
        let mut reader = self.code.reader();
        let mut good = true;
        for spec in &self.specs {
            println!("{}", self.title(spec));
            let unsupported = match self.read(&mut reader, spec) {
                Ok((machine, spec)) => {
                    let count = |n: usize, what: &str| match n {
                        1 => format!("1 {what}"),
                        n => format!("{n} {what}s"),
                    };
                    println!(
                        "  {}, {}, {}",
                        count(machine.rules.len(), "decision"),
                        count(spec.scenarios.len(), "scenario"),
                        count(spec.properties.len(), "condition"),
                    );
                    self.unsupported(machine)
                }
                Err(why) => vec![self.say(&why, &Place::default())],
            };
            good &= unsupported.is_empty();
            for line in unsupported {
                println!("  {line}");
            }
        }
        good
    }

    /// The code of the rules that no tool can check, each once.
    fn unsupported(&self, machine: &Machine) -> Vec<String> {
        let mut lines = Vec::new();
        for rule in &machine.rules {
            for why in rule.cases.iter().filter_map(|case| case.unsupported()) {
                let rule = format!("in `{} + {}`", rule.phase, rule.input);
                let line = format!("{}, {rule}", self.say(why, &Place::default()));
                if !lines.contains(&line) {
                    lines.push(line);
                }
            }
        }
        lines
    }

    fn test(&self) -> bool {
        let mut reader = self.code.reader();
        let [mut passed, mut failed] = [0, 0];
        for spec in &self.specs {
            println!("{}", self.title(spec));
            let (machine, spec) = match self.read(&mut reader, spec) {
                Ok(read) => read,
                Err(why) => {
                    println!("  {}", self.say(&why, &Place::default()));
                    failed += 1;
                    continue;
                }
            };
            for scenario in &spec.scenarios {
                let ran = run(machine, &mut reader, scenario);
                if ran.verdict == Verdict::Passed {
                    passed += 1;
                    println!("  ok    {}", scenario.name);
                } else {
                    failed += 1;
                    println!("  FAIL  {}", scenario.name);
                    self.show(&ran, &scenario.at);
                }
            }
        }
        println!("\n{passed} passed, {failed} failed");
        failed == 0
    }

    /// Why a scenario did not pass, after what led to it.
    fn show(&self, ran: &Run, scenario: &Place) {
        let why = match &ran.verdict {
            Verdict::Passed => return,
            Verdict::Failed { what, at } | Verdict::Error { what, at } => {
                format!("{}{what}", self.place(at))
            }
            Verdict::Unsupported(why) => self.say(why, scenario),
        };
        println!("        {why}");
        for (i, occurrence) in ran.occurrences.iter().enumerate() {
            println!("        {}. {occurrence}", i + 1);
        }
    }

    fn title(&self, spec: &FoundSpec) -> String {
        format!("{} in {}", named(&spec.value.name), spec.value.module)
    }

    fn say(&self, why: &Unsupported, or: &Place) -> String {
        let at = if why.at.0.is_some() { &why.at } else { or };
        format!("{}cannot check {}", self.place(at), why.what)
    }

    /// `path:line:column: `, when the place is known.
    fn place(&self, at: &Place) -> String {
        let Some(span) = at.0 else {
            return String::new();
        };
        let source = self.sources.get(span.file);
        let (line, column) = source.line_col(span.start);
        format!("{}:{}:{}: ", source.path, line + 1, column + 1)
    }
}
