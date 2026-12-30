//! `flick spec trace`: a recorded run against the machine it names.

use std::fs;
use std::path::Path;

use flick_core::project::FoundMachine;
use flick_explore::trace::{Checked, Seen, Trace, Verdict, check};
use flick_explore::{Claim, Evidence, Record, digest};
use flick_spec::{Machine, Place};

use super::evidence::{print, subject};
use super::{Report, count, open, steps};

/// A file, checked against the machine that the project has now.
struct Read<'a> {
    trace: Trace,
    digest: String,
    found: &'a FoundMachine,
    machine: &'a Machine,
}

impl Read<'_> {
    /// Whether the program was written against this machine.
    fn is_current(&self) -> bool {
        self.found.digest.as_ref() == Some(&self.trace.start.machine.digest)
    }

    /// The record of the run, or why the file is not of one.
    fn record(&self, name: &str, checked: &Checked) -> Result<Record, String> {
        if let Verdict::Broken { line, why } = &checked.verdict {
            return Err(format!("`{name}` is of no run: line {line}: {why}"));
        }
        let evidence = checked.evidence(self.machine, &self.trace.start.adapter);
        Ok(self.of(name, evidence.ok_or("no evidence")?))
    }

    fn of(&self, name: &str, evidence: Evidence) -> Record {
        let value = &self.found.value;
        let machine = subject(&value.module, &value.name, self.found.digest.as_ref());
        Record {
            claim: Claim::of_trace(machine, name, self.digest.clone()),
            evidence,
            at: None,
        }
    }
}

impl Report<'_> {
    fn open_trace(&self, name: &str) -> Result<Read<'_>, String> {
        let text = fs::read_to_string(Path::new(name))
            .map_err(|e| format!("cannot read `{name}`: {e}"))?;
        let trace = Trace::read(&text).map_err(|why| format!("cannot check `{name}`: {why}"))?;
        let module = &trace.start.machine.name;
        let found = (self.machines.iter())
            .find(|found| found.value.module == *module)
            .ok_or_else(|| format!("`{name}` is of a machine in {module}, which has none"))?;
        let machine = open(found).map_err(|why| self.say(&why, &Place::default()))?;
        Ok(Read {
            digest: digest(&text),
            trace,
            found,
            machine,
        })
    }

    /// Whether the machine decides all of the recorded run as the program did.
    pub fn trace(&self, file: &Path, json: bool) -> Result<bool, String> {
        let name = file.display().to_string();
        let read = self.open_trace(&name)?;
        let start = &read.trace.start;
        if !read.is_current() {
            let why = "the machine is not the one that the program was written against";
            if json {
                let evidence = Evidence::Inconclusive { why: why.into() };
                print(vec![read.of(&name, evidence)], Vec::new());
            } else {
                println!("stale     {name}\n        {why}");
            }
            return Ok(false);
        }
        let checked = check(read.machine, &read.trace);
        let record = read.record(&name, &checked)?;
        let good = checked.verdict == Verdict::Conforms;
        if json {
            print(vec![record], Vec::new());
            return Ok(good);
        }
        println!(
            "{} as {} {} recorded it",
            start.machine.name, start.adapter.name, start.adapter.version
        );
        match &checked.verdict {
            Verdict::Conforms => println!("  conforms  {name}"),
            Verdict::Incomplete { line, why } => {
                println!("  partial   {name}\n        line {line}: {why}");
            }
            Verdict::Differs(it) => {
                println!("  FAIL      {name}");
                println!("        line {}, turn {}: {}", it.line, it.turn, it.what);
                let rules = read.machine.rules.iter();
                let mut rules = rules.map(|rule| (format!("{}+{}", rule.phase, rule.input), rule));
                let decided = rules.find(|(id, _)| Some(id) == it.transition.as_ref());
                if let Some((id, rule)) = decided {
                    let at = rule.cases.first().map(|case| self.place(&case.at));
                    println!("        rule:     {}{id}", at.unwrap_or_default());
                }
                println!("        recorded: {}", it.recorded);
                println!("        machine:  {}", it.expected);
                steps(&checked.occurrences);
            }
            Verdict::Broken { .. } => {}
        }
        seen(&checked.seen);
        Ok(good)
    }

    /// Checks the run of a record again. An error says what is not as it was.
    pub fn trace_again(&self, record: &Record) -> Result<(), String> {
        let name = &record.claim.property.name;
        let read = self.open_trace(name)?;
        if !read.is_current() {
            return Err("the machine is not the one that was checked".into());
        }
        let now = read.record(name, &check(read.machine, &read.trace))?;
        // a run is of a machine and of no spec, whatever its record says
        let (of, own) = (&record.claim.property, &now.claim.property);
        if (&of.module, &of.spec) != (&own.module, &own.spec) {
            return Err(format!("the run is of `{}` in {}", own.spec, own.module));
        }
        match record.claim.changed(&now.claim) {
            Some("the property") => Err("the file is not the one that was checked".into()),
            Some(what) => Err(format!("{what} is not the one that was checked")),
            None if now.evidence == record.evidence => Ok(()),
            None => Err("the same check finds something else".into()),
        }
    }
}

/// What the file tells of the run, and what it does not.
fn seen(seen: &Seen) {
    println!(
        "  {}, {} rejected; {}, {} sent; {} late",
        count(seen.turns, "turn"),
        seen.rejected,
        count(seen.commands, "command"),
        seen.sent,
        seen.late
    );
    if !seen.open.is_empty() {
        println!("  no recorded outcome settles {}", seen.open.join(", "));
    }
    if seen.redacted > 0 {
        println!("  {} left out", count(seen.redacted, "value"));
    }
}
