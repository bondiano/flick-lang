//! `flick spec`: what the specs of the project say of its machines. The code
//! is read as `flick inspect --emit machine` reads it, and nothing is built.

mod evidence;
mod trace;

use std::process::ExitCode;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::{Compilation, Descriptions, FoundMachine, FoundSpec, TargetOverride};
use flick_core::source::SourceMap;
use flick_explore::{
    Explored, Finding, How, Occurrence, Property, Rule, Run, Search, Shown, Spec, Verdict, Wait,
    run, search, spec as read,
};
use flick_spec::{Machine, Place, Reader, Unsupported, declared};

use super::inspect::compile_on;
use crate::args::{GlobalArguments, Required, SpecCommand};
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
        SpecCommand::Check(options) | SpecCommand::Test(options) => &options.names[..],
        SpecCommand::Verify(options) => &options.specs.names,
        SpecCommand::Trace(_) | SpecCommand::Replay { .. } => &[],
    };
    let report = Report::new(&compilation, &sources, names);
    if let Some(unknown) = report.unknown(names) {
        return Err(Outcome {
            diagnostics: vec![Diagnostic::new(codes::P018, Severity::Error, unknown)],
            sources,
        });
    }
    let of_file = match command {
        SpecCommand::Trace(options) => Some(report.trace(&options.file, options.json)),
        SpecCommand::Replay { file } => Some(evidence::read(file).map(|file| report.replay(&file))),
        _ => None,
    };
    let good = match command {
        SpecCommand::Trace(_) | SpecCommand::Replay { .. } => match of_file.transpose() {
            Ok(good) => good.unwrap_or(false),
            Err(why) => {
                return Err(Outcome {
                    diagnostics: vec![Diagnostic::new(codes::P018, Severity::Error, why)],
                    sources,
                });
            }
        },
        SpecCommand::Verify(options) if options.json => report.record(options.require),
        _ if report.specs.is_empty() => {
            println!("no specs: no module has a `spec` block");
            true
        }
        SpecCommand::Check(_) => report.check(),
        SpecCommand::Test(_) => report.test(),
        SpecCommand::Verify(options) => report.verify(options.require),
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

fn title(spec: &FoundSpec) -> String {
    format!("{} in {}", named(&spec.value.name), spec.value.module)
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
    ) -> Result<(&FoundMachine, &Machine, Spec), Unsupported> {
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
        let machine = open(found)?;
        if let Some(system) = &spec.system
            && !system.uses.contains(&found.value.code)
        {
            let [name, of] = [&system.value.name, &found.value.module];
            return Err(refused(format!(
                "the machine of {of} in `{name}`, which never calls it"
            )));
        }
        let spec = read(reader, &spec.value.code, &spec.value.name)?;
        Ok((found, machine, spec))
    }

    /// Whether every rule of the machines can be checked.
    fn check(&self) -> bool {
        let mut reader = self.code.reader();
        let mut good = true;
        for spec in &self.specs {
            println!("{}", title(spec));
            let unsupported = match self.read(&mut reader, spec) {
                Ok((_, machine, spec)) => {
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
            println!("{}", title(spec));
            let (_, machine, spec) = match self.read(&mut reader, spec) {
                Ok(read) => read,
                Err(why) => {
                    println!("  {}", self.say(&why, &Place::default()));
                    failed += 1;
                    continue;
                }
            };
            for scenario in &spec.scenarios {
                let ran = run(Explored::of(machine, &spec), &mut reader, scenario);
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
        steps(&ran.occurrences);
    }

    /// Whether every property of the specs passes as `required` asks.
    fn verify(&self, required: Required) -> bool {
        let mut reader = self.code.reader();
        let [mut passed, mut failed] = [0, 0];
        for spec in &self.specs {
            println!("{}", title(spec));
            let (_, machine, spec) = match self.read(&mut reader, spec) {
                Ok(read) => read,
                Err(why) => {
                    println!("  {}", self.say(&why, &Place::default()));
                    failed += 1;
                    continue;
                }
            };
            if spec.properties.is_empty() {
                println!("  no `invariant` or `temporal` to check");
                continue;
            }
            let found = search(Explored::of(machine, &spec), &mut reader, &spec);
            for (property, finding) in spec.properties.iter().zip(&found.findings) {
                self.finding(property, finding);
                *(if meets(required, finding) {
                    &mut passed
                } else {
                    &mut failed
                }) += 1;
            }
            extent(&found);
        }
        println!("\n{passed} passed, {failed} failed");
        failed == 0
    }

    fn finding(&self, property: &Property, finding: &Finding) {
        let (word, why) = match finding {
            Finding::VerifiedFinite => ("verified", None),
            Finding::CheckedWithinBounds => ("bounded", None),
            Finding::Inconclusive(why) => ("unknown", Some(why.clone())),
            Finding::Unsupported(why) => ("unknown", Some(self.say(why, &property.at))),
            Finding::Error(why) => ("error", Some(why.clone())),
            Finding::Vacuous => {
                let why = "no state that was reached is one that it starts in";
                ("vacuous", Some(why.to_owned()))
            }
            Finding::Waits(_) => {
                let what = "a run never comes there";
                ("FAIL", Some(format!("{}{what}", self.place(&property.at))))
            }
            Finding::Counterexample(way) => {
                let place = self.place(&property.at);
                let last = way.last().map_or_else(
                    || "in the first state".into(),
                    |last| format!("in `{}`", Shown(&last.after)),
                );
                let what = match property.rule {
                    Rule::GoesOn => "no action leads on",
                    _ => "does not hold",
                };
                ("FAIL", Some(format!("{place}{what} {last}")))
            }
        };
        println!("  {word:<8}  {}", property.name);
        if let Some(why) = why {
            println!("        {why}");
        }
        match finding {
            Finding::Counterexample(way) => steps(way),
            Finding::Waits(wait) => {
                steps(&wait.way);
                goes_on(wait);
            }
            _ => {}
        }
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

fn count(n: usize, what: &str) -> String {
    match n {
        1 => format!("1 {what}"),
        n => format!("{n} {what}s"),
    }
}

/// The rules of a machine, when this project may read them.
fn open(found: &FoundMachine) -> Result<&Machine, Unsupported> {
    let machine = found.machine.as_ref().map_err(Clone::clone)?;
    match &found.value.package {
        Some(package) if !machine.publish => Err(Unsupported {
            what: format!(
                "a machine whose rules `{package}` keeps to itself: its block does not say `publish model`"
            ),
            at: Place::default(),
        }),
        _ => Ok(machine),
    }
}

/// Whether a finding is what `--require` asks for.
const fn meets(required: Required, finding: &Finding) -> bool {
    match required {
        Required::Bounded => finding.is_good(),
        Required::Finite => finding.is_complete(),
    }
}

fn steps(way: &[Occurrence]) {
    for (i, step) in way.iter().enumerate() {
        println!("        {}. {step}", i + 1);
    }
}

/// What a run does for ever, and why it puts off nothing that is fair.
fn goes_on(wait: &Wait) {
    let last = wait.way.len();
    match wait.again + 1 {
        n if n > last => println!("        and nothing more happens"),
        n if n == last => println!("        and {n} again and again"),
        n => println!("        and {n} to {last} again and again"),
    }
    for fair in &wait.fair {
        let action = &fair.action;
        match fair.how {
            How::Taken(step) => println!("        `{action}` is step {step}"),
            How::NotAfter(0) => println!("        `{action}` cannot happen at the start"),
            How::NotAfter(step) => println!("        `{action}` cannot happen after {step}"),
            How::Never => println!("        `{action}` cannot happen in any of these states"),
        }
    }
}

/// How far a search went, and what it did not try.
fn extent(found: &Search) {
    println!(
        "  {} states, {} steps, the furthest state {} from the start",
        found.reached.states.len(),
        found.reached.steps.len(),
        found.reached.depth
    );
    for given in found.given.iter().filter(|given| !given.complete) {
        let values: Vec<_> = given.values.iter().map(ToString::to_string).collect();
        println!("  `{}` was only {}", given.field, values.join(", "));
    }
}
