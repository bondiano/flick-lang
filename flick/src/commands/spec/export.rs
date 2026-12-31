//! `flick spec export`: each spec as a module of TLA+ in files of its own.

use std::collections::BTreeSet;
use std::path::Path;
use std::{fs, io};

use flick_core::project::SystemDescription;
use flick_explore::tla::Exported;
use flick_spec::Place;
use serde::Serialize;

use super::{Report, title};

/// Writes the module, its configuration, the map and the description.
pub fn write(out: &Path, system: &SystemDescription, exported: &Exported) -> Result<(), String> {
    fn json(value: &impl Serialize) -> String {
        serde_json::to_string_pretty(value).expect("a value has JSON") + "\n"
    }
    for (kind, text) in [
        ("tla", &exported.module),
        ("cfg", &exported.config),
        ("map.json", &json(&exported.map)),
        ("system.json", &json(system)),
    ] {
        let path = out.join(format!("{}.{kind}", exported.map.module));
        fs::write(&path, text).map_err(|why| failed(&path, &why))?;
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
        if let Some(twice) = (self.specs.iter()).find(|spec| !seen.insert(spec.value.named())) {
            return Err(format!(
                "two specs are named `{}`, and a file has room for one: name the other in the command",
                twice.value.named()
            ));
        }
        fs::create_dir_all(out).map_err(|why| failed(out, &why))?;
        let mut reader = self.code.reader();
        let mut good = true;
        for of in &self.specs {
            println!("{}", title(of));
            let exported = self
                .read(&mut reader, of)
                .map_err(|why| self.say(&why, &Place::default()))
                .and_then(|known| {
                    let exported = known.exported(&mut reader, self.sources);
                    exported.map_err(|why| format!("no module of TLA+ has a word for {why}"))
                });
            let (system, exported) = match exported {
                Ok(exported) => exported,
                Err(why) => {
                    println!("  {why}");
                    good = false;
                    continue;
                }
            };
            let map = &exported.map;
            write(out, &system, &exported)?;
            println!(
                "  {}, {}: {}",
                super::count(map.states, "state"),
                super::count(map.steps, "step"),
                out.join(format!("{}.tla", map.module)).display()
            );
            for left in &map.left {
                println!("  `{}` is not in it: {}", left.property, left.why);
            }
        }
        Ok(good)
    }
}
