//! `flick spec`: what the specs of the project say of its machines. The code
//! is read as `flick inspect --emit machine` reads it, and nothing is built.

mod evidence;
mod policy;
mod trace;

use std::process::ExitCode;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::IrType;
use flick_core::project::{Compilation, Descriptions, FoundMachine, FoundSpec, TargetOverride};
use flick_core::source::SourceMap;
use flick_explore::{
    Evidence, Explored, Fair, Fault, Finding, How, Inner, Occurrence, Property, Rule, Run, Search,
    Shown, Spec, Stop, Verdict, Wait, run, search, spec as read,
};
use flick_spec::{Channel, Machine, Place, Reader, Unsupported, declared, same_model};

use self::policy::Policy;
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
    let good = match command {
        SpecCommand::Check(_) | SpecCommand::Test(_) if report.specs.is_empty() => Ok(no_specs()),
        SpecCommand::Check(_) => Ok(report.check()),
        SpecCommand::Test(_) => Ok(report.test()),
        SpecCommand::Verify(options) => Policy::read(&options.needs).map(|policy| {
            if options.json {
                report.record(policy)
            } else {
                report.verify(policy)
            }
        }),
        SpecCommand::Trace(options) => report.trace(&options.file, options.json),
        SpecCommand::Replay { file, needs } => {
            Policy::read(needs).and_then(|policy| Ok(report.replay(&evidence::read(file)?, policy)))
        }
    };
    let good = match good {
        Ok(good) => good,
        Err(why) => {
            return Err(Outcome {
                diagnostics: vec![Diagnostic::new(codes::P018, Severity::Error, why)],
                sources,
            });
        }
    };
    Ok(ExitCode::from(u8::from(!good)))
}

fn no_specs() -> bool {
    println!("no specs: no module has a `spec` block");
    true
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

/// The module and the name of a spec.
fn whole(spec: &FoundSpec) -> [&str; 2] {
    [&spec.value.module, named(&spec.value.name)]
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
        let known = read(reader, machine, &spec.value.code, &spec.value.name)?;
        match &spec.system {
            Some(system) if !system.uses.contains(&found.value.code) => {
                let [name, of] = [&system.value.name, &found.value.module];
                return Err(refused(format!(
                    "the machine of {of} in `{name}`, which never calls it"
                )));
            }
            // its digest would be of nothing
            None if known.system.is_some() => {
                return Err(refused(
                    "a system that is no value of a module with the type `System`: give it a name and a signature".into(),
                ));
            }
            Some(_) => {}
            None => self
                .of_block(reader, spec, found, machine)
                .map_err(refused)?,
        }
        Ok((found, machine, known))
    }

    /// The rules of a block say nothing of a machine that shows or does
    /// something else, or takes other completions.
    fn of_block(
        &self,
        reader: &mut Reader<'_>,
        spec: &FoundSpec,
        found: &FoundMachine,
        machine: &Machine,
    ) -> Result<(), String> {
        let [own, of_block] = [&spec.value, &found.value].map(|v| (&*v.code, &*v.name));
        if !same_model(reader, own, of_block) {
            return Err(format!(
                "a machine made from the `machine` block of `{}`: only the one that the block gives has rules to read",
                found.value.module
            ));
        }
        let types = declared(reader, own.0, own.1);
        match types.as_ref().and_then(|(types, _)| types.get(3)) {
            Some(of) if matches!(**of, IrType::Named { .. }) && *of != machine.completion => {
                Err(format!(
                    "completions of the type `{of}`: those of the machine have the type `{}`",
                    machine.completion
                ))
            }
            _ => Ok(()),
        }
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
        let whole = [("initial", &machine.initial), ("observe", &machine.observe)];
        let mut lines: Vec<_> = (whole.iter())
            .filter_map(|(part, term)| Some((part, term.unknown()?)))
            .map(|(part, why)| format!("{}, in `{part}`", self.say(why, &Place::default())))
            .collect();
        for rule in machine.written() {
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

    /// Whether every property of the specs has the evidence that `policy`
    /// asks for.
    fn verify(&self, mut policy: Policy) -> bool {
        if self.specs.is_empty() {
            no_specs();
        }
        let mut reader = self.code.reader();
        let [mut passed, mut failed] = [0, 0];
        for of in &self.specs {
            println!("{}", title(of));
            let (_, machine, spec) = match self.read(&mut reader, of) {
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
            let model = Explored::of(machine, &spec);
            let found = search(model, &mut reader, &spec);
            for (i, (property, finding)) in spec.properties.iter().zip(&found.findings).enumerate()
            {
                self.finding(property, finding);
                let evidence = Evidence::new(model, &mut reader, &spec, &found, i);
                let lacks = policy.lacks(whole(of), &property.name, &evidence);
                match &lacks {
                    None => passed += 1,
                    Some(_) => failed += 1,
                }
                if let Some(why) = lacks.filter(|_| finding.is_good()) {
                    println!("        {why}");
                }
            }
            extent(&found, &spec);
        }
        let unchecked = policy.unchecked(self.specs.iter().map(whole));
        for name in &unchecked {
            println!("missing   {name}");
        }
        failed += unchecked.len();
        if !self.specs.is_empty() || failed > 0 {
            println!("\n{passed} passed, {failed} failed");
        }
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
            Finding::Unsettled(found) => {
                let place = self.place(&property.at);
                let (input, before) = (&found.input, Shown(&found.shown));
                let why = match &found.fault {
                    Fault::Cycle { .. } => "runs the same rules for ever".to_owned(),
                    Fault::QueueFull { queue } => {
                        format!("leaves more internal events waiting than `queue = {queue}`")
                    }
                    Fault::StepsExceeded { microsteps } => {
                        format!("runs more rules than `microsteps = {microsteps}`")
                    }
                    Fault::EventRefused { event, reason } => {
                        format!(
                            "comes to the internal event `{event}`, which is refused: `{reason}`"
                        )
                    }
                };
                (
                    "FAIL",
                    Some(format!("{place}`{input}` in `{before}` {why}")),
                )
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
            Finding::Unsettled(found) => {
                steps(&found.way);
                println!("        then `{}`:", found.input);
                rules(&found.inside);
                if let Fault::Cycle { again } = found.fault {
                    again_and_again(again, found.inside.len());
                }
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

fn steps(way: &[Occurrence]) {
    for (i, step) in way.iter().enumerate() {
        println!("        {}. {step}", i + 1);
        rules(&step.inside);
    }
}

/// The rules that ran for one input, where there are several.
fn rules(inside: &[Inner]) {
    for rule in inside {
        println!("             {rule}");
    }
}

fn again_and_again(from: usize, last: usize) {
    if from == last {
        println!("        and {last} again and again");
    } else {
        println!("        and {from} to {last} again and again");
    }
}

/// What a run does for ever, and why it puts off nothing that is fair.
fn goes_on(wait: &Wait) {
    let last = wait.way.len();
    match wait.again + 1 {
        n if n > last => println!("        and nothing more happens"),
        n => again_and_again(n, last),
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

/// How far a search went, what it did not try and what it takes as given.
fn extent(found: &Search, spec: &Spec) {
    println!(
        "  {} states, {} steps, the furthest state {} from the start",
        found.reached.states.len(),
        found.reached.steps.len(),
        found.reached.depth
    );
    if found.stop == Stop::Depth {
        println!("  the search ended there, at `max_depth`");
    }
    for given in found.given.iter().filter(|given| !given.complete) {
        if given.values.is_empty() {
            println!("  `{}` had no value", given.field);
            continue;
        }
        let values: Vec<_> = given.values.iter().map(ToString::to_string).collect();
        println!("  `{}` was only {}", given.field, values.join(", "));
    }
    let mut inputs = found.reached.inputs.iter();
    if spec.system.is_some() {
        println!("  assumed: nothing happens but the actions of the system");
    } else if inputs.any(|(channel, _)| *channel == Channel::Completion) {
        println!("  assumed: any outcome of any command may come in any state");
    }
    if !spec.fairness.is_empty() {
        let fair = spec.fairness.iter().map(fairness).collect::<Vec<_>>();
        println!("  assumed: {}", fair.join(", "));
    }
}

fn fairness(fair: &Fair) -> String {
    let how = if fair.strong { "strong" } else { "weak" };
    format!("`fairness {how} {}`", fair.name)
}
