//! `flick spec export`: each spec as a module of TLA+ in files of its own.

use std::collections::BTreeSet;
use std::path::Path;
use std::{fs, io};

use flick_core::project::{FoundSpec, SystemDescription};
use flick_explore::tla::{Exported, module_name};
use flick_spec::Place;
use serde::Serialize;

use super::{Report, extent, title};

const KINDS: [&str; 4] = ["tla", "cfg", "map.json", "system.json"];

/// Writes the module, its configuration, the map and the description.
pub fn write(out: &Path, system: &SystemDescription, exported: &Exported) -> Result<(), String> {
    fn json(value: &impl Serialize) -> String {
        serde_json::to_string_pretty(value).expect("a value has JSON") + "\n"
    }
    let [map, system] = [json(&exported.map), json(system)];
    let texts = [&exported.module, &exported.config, &map, &system];
    for (kind, text) in KINDS.iter().zip(texts) {
        let path = out.join(format!("{}.{kind}", exported.map.module));
        fs::write(&path, text).map_err(|why| failed(&path, &why))?;
    }
    Ok(())
}

/// Removes the files of an earlier run for the spec with this module, so that
/// nobody checks one that is no more. A module without a map is of the user.
fn clear(out: &Path, module: &str) -> Result<(), String> {
    let path = |kind: &str| out.join(format!("{module}.{kind}"));
    if !path("map.json").exists() {
        return match KINDS.map(path).into_iter().find(|path| path.exists()) {
            Some(path) => Err(format!(
                "{} is not of an export, and this would write over it",
                path.display()
            )),
            None => Ok(()),
        };
    }
    let asked = format!("{module}.Asked_");
    let ours = |name: &str| {
        let kind = name
            .strip_prefix(module)
            .and_then(|rest| rest.strip_prefix('.'));
        name.starts_with(&asked) || kind.is_some_and(|kind| KINDS.contains(&kind))
    };
    for entry in fs::read_dir(out).map_err(|why| failed(out, &why))? {
        let entry = entry.map_err(|why| failed(out, &why))?;
        if entry.file_name().to_str().is_some_and(ours) {
            fs::remove_file(entry.path()).map_err(|why| failed(&entry.path(), &why))?;
        }
    }
    Ok(())
}

pub fn failed(path: &Path, why: &io::Error) -> String {
    format!("{}: {why}", path.display())
}

impl Report<'_> {
    /// Makes `out` ready for the files of the specs.
    pub fn ready(&self, out: &Path) -> Result<(), String> {
        let mut seen = BTreeSet::new();
        let file = |spec: &&FoundSpec| module_name(spec.value.named()).to_lowercase();
        if let Some(twice) = (self.specs.iter()).find(|spec| !seen.insert(file(spec))) {
            return Err(format!(
                "two specs have the file `{}.tla`: name one of them in the command",
                module_name(twice.value.named())
            ));
        }
        fs::create_dir_all(out).map_err(|why| failed(out, &why))?;
        (self.specs.iter()).try_for_each(|spec| clear(out, &module_name(spec.value.named())))
    }

    /// Writes the files into `out`, with the rules in place of the states when
    /// the module is a `symbolic` one. Whether every spec has its module; an
    /// error is of the files.
    pub fn export(&self, out: &Path, symbolic: bool) -> Result<bool, String> {
        self.ready(out)?;
        let mut reader = self.code.reader();
        let mut good = true;
        for of in &self.specs {
            println!("{}", title(of));
            let exported = self.read(&mut reader, of).and_then(|known| {
                let (system, exported, found) = if symbolic {
                    let (system, exported) = known.exported_rules(&mut reader, self.sources)?;
                    (system, exported, None)
                } else {
                    let (system, exported, found) = known.exported(&mut reader, self.sources)?;
                    (system, exported, Some(found))
                };
                Ok((known.spec, system, exported, found))
            });
            let (spec, system, exported, found) = match exported {
                Ok(exported) => exported,
                Err(why) => {
                    println!("  no module: {}", self.say(&why, &Place::default()));
                    good = false;
                    continue;
                }
            };
            let map = &exported.map;
            write(out, &system, &exported)?;
            println!("  {}", out.join(format!("{}.tla", map.module)).display());
            if let Some(found) = found {
                extent(&found, &spec);
            }
            for input in &map.untried {
                println!("  `{input}` was never given");
            }
            for left in &map.left {
                println!("  `{}` is not in it: {}", left.property, left.why);
            }
            for stops in &map.stops {
                let of = match stops.input {
                    Some(n) => format!("`{}`", map.inputs[n - 1].1),
                    None => "what a state shows".to_owned(),
                };
                println!("  TLC may end at {of}: {}", stops.whys.join(", "));
            }
        }
        Ok(good)
    }
}
