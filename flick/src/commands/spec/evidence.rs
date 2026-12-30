//! What `flick spec verify` found, as a file, and whether it is still so.

use std::fs;
use std::path::Path;

use flick_core::project::{FoundSpec, Marked};
use flick_explore::{
    At, Claim, Evidence, Explored, Form, Property, Record, Report as File, Search, Spec, Subject,
    Tool, Unread, search,
};
use flick_spec::{Machine, Place, Reader};

use super::policy::Policy;
use super::{Report, named, whole};

/// Reads a file. An error says why there is nothing in it to replay.
pub fn read(file: &Path) -> Result<File, String> {
    let shown = file.display();
    let text = fs::read_to_string(file).map_err(|e| format!("cannot read `{shown}`: {e}"))?;
    File::read(&text).map_err(|why| format!("cannot replay `{shown}`: {why}"))
}

/// Prints a file of these records.
pub fn print(records: Vec<Record>, unread: Vec<Unread>) {
    let tool = Tool {
        name: "flick".into(),
        version: env!("CARGO_PKG_VERSION").into(),
    };
    let file = File {
        unread,
        ..File::new(tool, records)
    };
    println!("{}", serde_json::to_string_pretty(&file).expect("JSON"));
}

/// The spec of a claim as the project has it now, with what a search finds.
struct Known<'a> {
    machine: &'a Machine,
    machines: (Subject, Option<Subject>),
    of: Subject,
    spec: Spec,
    found: Option<Search>,
}

pub fn subject(module: &str, name: &str, digest: Option<&String>) -> Subject {
    Subject {
        module: module.to_owned(),
        name: named(name).to_owned(),
        digest: digest.cloned(),
    }
}

impl Report<'_> {
    fn known(&self, reader: &mut Reader<'_>, spec: &FoundSpec) -> Result<Known<'_>, String> {
        let read = self.read(reader, spec);
        let (found, machine, read) = read.map_err(|why| self.say(&why, &Place::default()))?;
        let of = |value: &Marked, digest| subject(&value.module, &value.name, digest);
        let system = spec.system.as_ref();
        Ok(Known {
            machine,
            machines: (
                of(&found.value, found.digest.as_ref()),
                system.map(|system| of(&system.value, system.digest.as_ref())),
            ),
            of: of(&spec.value, spec.digest.as_ref()),
            spec: read,
            found: None,
        })
    }

    /// Prints a record of each property. Whether all of them are what `policy`
    /// asks for.
    pub fn record(&self, mut policy: Policy) -> bool {
        let mut reader = self.code.reader();
        let mut records = Vec::new();
        let mut unread = Vec::new();
        let mut good = true;
        for spec in &self.specs {
            let known = match self.known(&mut reader, spec) {
                Ok(known) => known,
                Err(why) => {
                    let spec_name = named(&spec.value.name).to_owned();
                    eprintln!("{spec_name}: {why}");
                    unread.push(Unread {
                        module: spec.value.module.clone(),
                        spec: spec_name,
                        why,
                    });
                    good = false;
                    continue;
                }
            };
            let model = Explored::of(known.machine, &known.spec);
            let found = search(model, &mut reader, &known.spec);
            for (i, property) in known.spec.properties.iter().enumerate() {
                let evidence = Evidence::new(model, &mut reader, &known.spec, &found, i);
                if let Some(why) = policy.lacks(whole(spec), &property.name, &evidence) {
                    eprintln!("{}: {}: {why}", known.of.name, property.name);
                    good = false;
                }
                records.push(Record {
                    claim: known.claim(property, &mut reader),
                    evidence,
                    at: self.at(&property.at),
                });
            }
        }
        print(records, unread);
        let unchecked = policy.unchecked(self.specs.iter().map(whole));
        for name in &unchecked {
            eprintln!("{name}: not checked");
        }
        good && unchecked.is_empty()
    }

    fn at(&self, place: &Place) -> Option<At> {
        let span = place.0?;
        let source = self.sources.get(span.file);
        let (line, column) = source.line_col(span.start);
        Some(At {
            file: source.path.clone(),
            line: line + 1,
            column: column + 1,
        })
    }

    /// Whether each record of `file` is about the machine and the property
    /// that the project has now, the same check gives the same evidence, and
    /// that is what `policy` asks for.
    pub fn replay(&self, file: &File, mut policy: Policy) -> bool {
        let mut reader = self.code.reader();
        let known = self.specs.iter().map(|spec| self.known(&mut reader, spec));
        let mut known: Vec<Result<Known<'_>, String>> = known.collect();
        let [mut same, mut other, mut lacking] = [0, 0, 0];
        for record in &file.records {
            let claim = &record.claim.property;
            let of = (self.specs.iter())
                .position(|s| s.value.module == claim.module && named(&s.value.name) == claim.spec);
            let answer = match of.map(|i| &mut known[i]) {
                _ if claim.form == Form::RecordedRun => self.trace_again(record),
                None => Err(format!("no spec `{}` in {}", claim.spec, claim.module)),
                Some(Err(why)) => Err(why.clone()),
                Some(Ok(now)) => now.replay(record, &mut reader),
            };
            let lacks = policy.lacks([&claim.module, &claim.spec], &claim.name, &record.evidence);
            let (word, why) = match answer {
                Ok(()) => {
                    same += 1;
                    lacking += usize::from(lacks.is_some());
                    ("same", lacks)
                }
                Err(why) => {
                    other += 1;
                    ("FAIL", Some(why))
                }
            };
            println!("{word}  {}: {}", claim.spec, claim.name);
            if let Some(why) = why {
                println!("      {why}");
            }
        }
        for Unread { module, spec, why } in &file.unread {
            other += 1;
            println!("FAIL  {spec} in {module}\n      nothing was checked: {why}");
        }
        let unchecked = policy.unchecked(self.specs.iter().map(whole));
        for name in &unchecked {
            println!("none  {name}");
        }
        lacking += unchecked.len();
        print!("\n{same} the same, {other} not");
        match lacking {
            0 => println!(),
            n => println!("; {n} not enough to pass"),
        }
        other == 0 && lacking == 0 && same > 0
    }
}

impl Known<'_> {
    fn claim(&self, property: &Property, reader: &mut Reader<'_>) -> Claim {
        let of = (&self.of, &self.spec);
        Claim::new(self.machines.clone(), of, property, reader)
    }

    /// Checks one record again. An error says what is not as it was.
    fn replay(&mut self, record: &Record, reader: &mut Reader<'_>) -> Result<(), String> {
        let name = &record.claim.property.name;
        let i = (self.spec.properties.iter())
            .position(|property| {
                property.name == *name && property.rule.form() == record.claim.property.form
            })
            .ok_or_else(|| "the spec has no such condition".to_owned())?;
        let property = &self.spec.properties[i];
        if let Some(what) = record.claim.changed(&self.claim(property, reader)) {
            return Err(format!("{what} is not the one that was checked"));
        }
        let spec = &self.spec;
        let model = Explored::of(self.machine, spec);
        if let Some(leads) = record.evidence.replays(model, reader, spec, property) {
            let why = "its steps do not lead to where the condition does not hold";
            return if leads { Ok(()) } else { Err(why.into()) };
        }
        let found = (self.found).get_or_insert_with(|| search(model, reader, spec));
        if Evidence::new(model, reader, spec, found, i) == record.evidence {
            Ok(())
        } else {
            Err("the same search finds something else".into())
        }
    }
}
