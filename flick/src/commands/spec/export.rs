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

/// Removes the files of an earlier export, so that nobody checks a spec that
/// is no more.
fn remove(out: &Path, module: &str) -> Result<(), String> {
    let path = |kind: &str| out.join(format!("{module}.{kind}"));
    if path("map.json").exists() {
        for path in KINDS.map(path) {
            match fs::remove_file(&path) {
                Err(why) if why.kind() != io::ErrorKind::NotFound => {
                    return Err(failed(&path, &why));
                }
                _ => {}
            }
        }
    }
    Ok(())
}

pub fn failed(path: &Path, why: &io::Error) -> String {
    format!("{}: {why}", path.display())
}

impl Report<'_> {
    /// Writes the files into `out`. Whether every spec has its module; an error
    /// is of the files.
    pub fn export(&self, out: &Path) -> Result<bool, String> {
        let mut seen = BTreeSet::new();
        let file = |spec: &&FoundSpec| module_name(spec.value.named()).to_lowercase();
        if let Some(twice) = (self.specs.iter()).find(|spec| !seen.insert(file(spec))) {
            return Err(format!(
                "two specs have the file `{}.tla`: name one of them in the command",
                module_name(twice.value.named())
            ));
        }
        fs::create_dir_all(out).map_err(|why| failed(out, &why))?;
        let mut reader = self.code.reader();
        let mut good = true;
        for of in &self.specs {
            println!("{}", title(of));
            let exported = self.read(&mut reader, of).and_then(|known| {
                let (system, exported) = known.exported(&mut reader, self.sources)?;
                Ok((known.spec, system, exported))
            });
            let (spec, system, exported) = match exported {
                Ok(exported) => exported,
                Err(why) => {
                    println!("  no module: {}", self.say(&why, &Place::default()));
                    remove(out, &module_name(of.value.named()))?;
                    good = false;
                    continue;
                }
            };
            let map = &exported.map;
            write(out, &system, &exported)?;
            println!("  {}", out.join(format!("{}.tla", map.module)).display());
            extent(&exported.found, &spec);
            for input in &map.untried {
                println!("  `{input}` was never given");
            }
            for left in &map.left {
                println!("  `{}` is not in it: {}", left.property, left.why);
            }
        }
        Ok(good)
    }
}
