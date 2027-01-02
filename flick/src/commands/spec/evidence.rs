//! What `flick spec verify` found, as a file, and whether it is still so.

use std::fs;
use std::path::{Path, PathBuf};

use flick_core::project::{Again, FoundSpec, KnownSpec};
use flick_explore::{
    At, Checker, Evidence, Explored, Form, Property, Record, Report as File, Search, Theorem, Tool,
    Unread, search,
};
use flick_spec::{Place, Reader};

use super::export::failed;
use super::policy::Policy;
use super::tlc::Tlc;
use super::{By, Report, whole};

/// Reads a file. An error says why there is nothing in it to replay.
pub fn read(file: &Path) -> Result<File, String> {
    let shown = file.display();
    let text = fs::read_to_string(file).map_err(|e| format!("cannot read `{shown}`: {e}"))?;
    File::read(&text).map_err(|why| format!("cannot replay `{shown}`: {why}"))
}

/// The text of a file of these records.
pub fn text(records: Vec<Record>, unread: Vec<Unread>, checker: Option<Checker>) -> String {
    let tool = Tool {
        name: "flick".into(),
        version: env!("CARGO_PKG_VERSION").into(),
    };
    let file = File {
        unread,
        checker,
        ..File::new(tool, records)
    };
    serde_json::to_string_pretty(&file).expect("JSON")
}

/// Prints a file of these records.
pub fn print(records: Vec<Record>, unread: Vec<Unread>, checker: Option<Checker>) {
    println!("{}", text(records, unread, checker));
}

/// Writes the text of the records to where the user keeps the files of TLC.
pub fn keep(tlc: Option<&Tlc>, text: &str) -> Result<Option<PathBuf>, String> {
    let Some(out) = tlc.and_then(|tlc| tlc.out.as_deref()) else {
        return Ok(None);
    };
    let path = place(out)?;
    fs::write(&path, format!("{text}\n")).map_err(|why| failed(&path, &why))?;
    Ok(Some(path))
}

/// The file for the records. An error is that somebody else has one there.
pub fn place(out: &Path) -> Result<PathBuf, String> {
    let path = out.join("evidence.json");
    if path.exists() && read(&path).is_err() {
        return Err(format!(
            "{} is not of `flick spec`, and this would write over it",
            path.display()
        ));
    }
    Ok(path)
}

/// A spec as the project has it now, with what a search finds.
struct Known<'a> {
    spec: KnownSpec<'a>,
    found: Option<Search>,
    proof: Option<Search>,
}

impl Report<'_> {
    fn known<'r>(
        &'r self,
        reader: &mut Reader<'_>,
        spec: &'r FoundSpec,
    ) -> Result<Known<'r>, String> {
        let read = self.read(reader, spec);
        let spec = read.map_err(|why| self.say(&why, &Place::default()))?;
        Ok(Known {
            spec,
            found: None,
            proof: None,
        })
    }

    /// Prints a record of each property. Whether all of them are what `policy`
    /// asks for.
    pub fn record(&self, mut policy: Policy, by: &By) -> bool {
        let tlc = by.tlc();
        let mut reader = self.code.reader();
        let mut records = Vec::new();
        let mut unread = Vec::new();
        let mut good = true;
        for spec in &self.specs {
            let known = (self.known(&mut reader, spec)).and_then(|known| {
                let found = self.found(by, &known.spec, &mut reader)?;
                Ok((known.spec, found))
            });
            let (known, found) = match known {
                Ok(known) => known,
                Err(why) => {
                    let spec_name = spec.value.named().to_owned();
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
            for (i, property) in known.spec.properties.iter().enumerate() {
                let evidence = Evidence::new(model, &mut reader, &known.spec, &found, i);
                if let Some(why) = policy.lacks(whole(spec), &property.name, &evidence) {
                    eprintln!("{}: {}: {why}", spec.value.named(), property.name);
                    good = false;
                }
                records.push(self.recorded(&known, property, evidence, &mut reader));
            }
        }
        let text = text(records, unread, tlc.map(Tlc::checker));
        println!("{text}");
        if let Err(why) = keep(tlc, &text) {
            eprintln!("{why}");
            good = false;
        }
        let unchecked = policy.unchecked(self.specs.iter().map(whole));
        for name in &unchecked {
            eprintln!("{name}: not checked");
        }
        good && unchecked.is_empty()
    }

    pub fn recorded(
        &self,
        known: &KnownSpec<'_>,
        property: &Property,
        evidence: Evidence,
        reader: &mut Reader<'_>,
    ) -> Record {
        Record {
            claim: known.claim(property, reader),
            evidence,
            at: self.at(&property.at),
        }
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
                .position(|s| s.value.module == claim.module && s.value.named() == claim.spec);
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
        for Theorem {
            name,
            prover,
            replay,
            ..
        } in &file.theorems
        {
            lacking += 1;
            println!("none  {name}\n      {prover} checks it, and Flick does not. Run:");
            for command in replay {
                println!("        {command}");
            }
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
    /// Checks one record again. An error says what is not as it was.
    fn replay(&mut self, record: &Record, reader: &mut Reader<'_>) -> Result<(), String> {
        let known = &self.spec;
        let again = known.again(record, reader).map_err(|why| why.to_string())?;
        let Again::Search(property) = again else {
            return Ok(());
        };
        let model = Explored::of(known.machine, &known.spec);
        let proof = matches!(
            record.evidence,
            Evidence::Inductive { .. } | Evidence::Unproved { .. }
        );
        if !proof {
            let found = (self.found).get_or_insert_with(|| search(model, reader, &known.spec));
            if Evidence::new(model, reader, &known.spec, found, property) == record.evidence {
                return Ok(());
            }
        }
        // the search beside a proof tries more inputs
        let found = self.proof.get_or_insert_with(|| known.proof(reader));
        if Evidence::new(model, reader, &known.spec, found, property) == record.evidence {
            Ok(())
        } else {
            Err("the same check finds something else".into())
        }
    }
}
