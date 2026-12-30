//! What `flick spec verify` found, as a file, and whether it is still so.

use std::fs;
use std::path::Path;

use flick_core::project::FoundSpec;
use flick_explore::{
    At, Claim, Evidence, Form, Property, Record, Report as File, Search, Spec, Subject, Tool,
    Unread, search,
};
use flick_spec::{Machine, Place, Reader};

use super::{Report, meets, named};
use crate::args::Required;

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
    of: [Subject; 2],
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
        let of = [
            subject(
                &found.value.module,
                &found.value.name,
                found.digest.as_ref(),
            ),
            subject(&spec.value.module, &spec.value.name, spec.digest.as_ref()),
        ];
        Ok(Known {
            machine,
            of,
            spec: read,
            found: None,
        })
    }

    /// Prints a record of each property. Whether all of them are what
    /// `required` asks for.
    pub fn record(&self, required: Required) -> bool {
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
            let found = search(known.machine, &mut reader, &known.spec);
            good &= found
                .findings
                .iter()
                .all(|finding| meets(required, finding));
            for (i, property) in known.spec.properties.iter().enumerate() {
                records.push(Record {
                    claim: known.claim(property, &mut reader),
                    evidence: Evidence::new(known.machine, &known.spec, &found, i),
                    at: self.at(&property.at),
                });
            }
        }
        print(records, unread);
        good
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
    /// that the project has now, and the same check gives the same evidence.
    pub fn replay(&self, file: &File) -> bool {
        let mut reader = self.code.reader();
        let known = self.specs.iter().map(|spec| self.known(&mut reader, spec));
        let mut known: Vec<Result<Known<'_>, String>> = known.collect();
        let [mut same, mut other] = [0, 0];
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
            match answer {
                Ok(()) => same += 1,
                Err(_) => other += 1,
            }
            let word = if answer.is_ok() { "same" } else { "FAIL" };
            println!("{word}  {}: {}", claim.spec, claim.name);
            if let Err(why) = answer {
                println!("      {why}");
            }
        }
        for Unread { module, spec, why } in &file.unread {
            other += 1;
            println!("FAIL  {spec} in {module}\n      nothing was checked: {why}");
        }
        println!("\n{same} the same, {other} not");
        other == 0 && same > 0
    }
}

impl Known<'_> {
    fn claim(&self, property: &Property, reader: &mut Reader<'_>) -> Claim {
        let [machine, spec] = &self.of;
        Claim::new(machine.clone(), spec, property, reader)
    }

    /// Checks one record again. An error says what is not as it was.
    fn replay(&mut self, record: &Record, reader: &mut Reader<'_>) -> Result<(), String> {
        let name = &record.claim.property.name;
        let i = (self.spec.properties.iter())
            .position(|property| property.name == *name)
            .ok_or_else(|| "the spec has no such invariant".to_owned())?;
        let property = &self.spec.properties[i];
        if let Some(what) = record.claim.changed(&self.claim(property, reader)) {
            return Err(format!("{what} is not the one that was checked"));
        }
        if let Some(leads) = record.evidence.replays(self.machine, reader, property) {
            let why = "its steps do not lead to where the invariant does not hold";
            return if leads { Ok(()) } else { Err(why.into()) };
        }
        let spec = &self.spec;
        let found = (self.found).get_or_insert_with(|| search(self.machine, reader, spec));
        if Evidence::new(self.machine, spec, found, i) == record.evidence {
            Ok(())
        } else {
            Err("the same search finds something else".into())
        }
    }
}
