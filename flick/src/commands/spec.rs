//! `flick spec`: what the specs of the project say of its machines. The code
//! is read as `flick inspect --emit machine` reads it, and nothing is built.

mod evidence;
mod export;
mod policy;
mod tlc;
mod trace;

use std::process::ExitCode;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::{
    Compilation, Descriptions, FoundMachine, FoundSpec, KnownSpec, TargetOverride,
};
use flick_core::source::SourceMap;
use flick_explore::{
    Evidence, Explored, Fair, Fault, Finding, How, Inner, Occurrence, Property, Rule, Run, Search,
    Shown, Spec, Stop, Unread, Verdict, Wait, run, search,
};
use flick_spec::{Channel, Machine, Place, Reader, Unsupported};

use self::policy::Policy;
use self::tlc::Tlc;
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
        SpecCommand::Export(options) => &options.specs.names,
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
        SpecCommand::Check(_) | SpecCommand::Test(_) | SpecCommand::Export(_)
            if report.specs.is_empty() =>
        {
            Ok(no_specs())
        }
        SpecCommand::Check(_) => Ok(report.check()),
        SpecCommand::Test(_) => Ok(report.test()),
        SpecCommand::Verify(options) => Policy::read(&options.needs).and_then(|policy| {
            let tlc = Tlc::new(&options.checker)?;
            if let Some(out) = tlc.as_ref().and_then(|tlc| tlc.out.as_deref()) {
                evidence::place(out)?;
                report.ready(out)?;
            }
            Ok(if options.json {
                report.record(policy, tlc.as_ref())
            } else {
                report.verify(policy, tlc.as_ref())
            })
        }),
        SpecCommand::Export(options) => report.export(&options.out, options.symbolic),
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

/// The module and the name of a spec.
fn whole(spec: &FoundSpec) -> [&str; 2] {
    [&spec.value.module, spec.value.named()]
}

fn title(spec: &FoundSpec) -> String {
    format!("{} in {}", spec.value.named(), spec.value.module)
}

impl<'a> Report<'a> {
    fn new(compilation: &'a Compilation, sources: &'a SourceMap, names: &[String]) -> Self {
        let code = Descriptions::new(&compilation.modules);
        let mut specs = code.specs();
        // the specs of a package are its own to check
        specs.retain(|spec| spec.value.package.is_none());
        let all = (specs.iter()).map(|spec| spec.value.named().to_owned());
        let all = all.collect();
        specs
            .retain(|spec| names.is_empty() || names.iter().any(|name| name == spec.value.named()));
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

    fn read<'r>(
        &'r self,
        reader: &mut Reader<'_>,
        spec: &'r FoundSpec,
    ) -> Result<KnownSpec<'r>, Unsupported> {
        KnownSpec::new(&self.machines, reader, spec)
    }

    /// Whether every rule of the machines can be checked.
    fn check(&self) -> bool {
        let mut reader = self.code.reader();
        let mut good = true;
        for spec in &self.specs {
            println!("{}", title(spec));
            let unsupported = match self.read(&mut reader, spec) {
                Ok(KnownSpec { machine, spec, .. }) => {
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
            let KnownSpec { machine, spec, .. } = match self.read(&mut reader, spec) {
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
    fn verify(&self, mut policy: Policy, tlc: Option<&Tlc>) -> bool {
        if self.specs.is_empty() {
            no_specs();
        }
        let mut reader = self.code.reader();
        let [mut passed, mut failed] = [0, 0];
        let (mut records, mut unread) = (Vec::new(), Vec::new());
        let without = |of: &FoundSpec, why: String| {
            println!("  {why}");
            Unread {
                module: of.value.module.clone(),
                spec: of.value.named().to_owned(),
                why,
            }
        };
        for of in &self.specs {
            println!("{}", title(of));
            let known = match self.read(&mut reader, of) {
                Ok(read) => read,
                Err(why) => {
                    unread.push(without(of, self.say(&why, &Place::default())));
                    continue;
                }
            };
            let spec = &known.spec;
            if spec.properties.is_empty() {
                println!("  no `invariant` or `temporal` to check");
                continue;
            }
            let model = Explored::of(known.machine, spec);
            let found = match self.found(tlc, &known, &mut reader) {
                Ok(found) => found,
                Err(why) => {
                    unread.push(without(of, why));
                    continue;
                }
            };
            for (i, (property, finding)) in spec.properties.iter().zip(&found.findings).enumerate()
            {
                let evidence = Evidence::new(model, &mut reader, spec, &found, i);
                self.finding(property, finding, &evidence);
                let lacks = policy.lacks(whole(of), &property.name, &evidence);
                match &lacks {
                    None => passed += 1,
                    Some(_) => failed += 1,
                }
                if let Some(why) = lacks.filter(|_| finding.is_good()) {
                    println!("        {why}");
                }
                records.push(self.recorded(&known, property, evidence, &mut reader));
            }
            extent(&found, spec);
        }
        failed += unread.len();
        let unchecked = policy.unchecked(self.specs.iter().map(whole));
        for name in &unchecked {
            println!("missing   {name}");
        }
        failed += unchecked.len();
        if !self.specs.is_empty() || failed > 0 {
            println!("\n{passed} passed, {failed} failed");
        }
        let text = evidence::text(records, unread, tlc.map(Tlc::checker));
        match evidence::keep(tlc, &text) {
            Ok(Some(path)) if failed > 0 => println!(
                "{}: `Flick: Open Result in Statechart` in VS Code leads through it",
                path.display()
            ),
            Ok(_) => {}
            Err(why) => {
                println!("{why}");
                return false;
            }
        }
        failed == 0
    }

    /// What a search finds of the spec, or what TLC does.
    fn found(
        &self,
        tlc: Option<&Tlc>,
        known: &KnownSpec<'_>,
        reader: &mut Reader<'_>,
    ) -> Result<Search, String> {
        match tlc {
            Some(tlc) => self.asked(tlc, known, reader),
            None => Ok(search(
                Explored::of(known.machine, &known.spec),
                reader,
                &known.spec,
            )),
        }
    }

    fn finding(&self, property: &Property, finding: &Finding, evidence: &Evidence) {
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
                let last = match (way.last(), evidence) {
                    (Some(last), _) => format!("in `{}`", Shown(&last.after)),
                    (
                        None,
                        Evidence::Counterexample {
                            start: Some(start), ..
                        },
                    ) => {
                        format!("in the first state `{}`", Shown(&start.shown))
                    }
                    (None, _) => "in the first state".into(),
                };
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
