//! `flick spec export`: each spec as a module of TLA+ in files of its own.

use std::cell::OnceCell;
use std::collections::BTreeSet;
use std::path::Path;
use std::{fs, io};

use flick_core::project::{FoundSpec, SystemDescription};
use flick_explore::tla::{Exported, FORMAT, Map, VERSION, module_name};
use flick_spec::Place;
use serde::Serialize;

use super::extent::extent;
use super::{Report, title};
use crate::artifact::Artifact;
use crate::publish::commit_if;

const KINDS: [&str; 4] = ["tla", "cfg", "map.json", "system.json"];

/// What a run of TLC leaves for one condition.
const ASKED: [&str; 3] = ["cfg", "log", "trace.json"];

/// The module, its configuration, the map and the description.
pub fn files(system: &SystemDescription, exported: &Exported) -> [Artifact; 4] {
    fn json(value: &impl Serialize) -> String {
        serde_json::to_string_pretty(value).expect("a value has JSON") + "\n"
    }
    let (module, config) = (exported.module.clone(), exported.config.clone());
    let texts = [module, config, json(&exported.map), json(system)];
    let mut kinds = KINDS.iter();
    texts.map(|text| {
        let kind = kinds.next().expect("a kind for each text");
        Artifact::source(format!("{}.{kind}", exported.map.module), text)
    })
}

/// Whether this is the name of a file that an export or a run of TLC writes
/// for the module.
fn is_of(module: &str, name: &str) -> bool {
    let kind = name
        .strip_prefix(module)
        .and_then(|rest| rest.strip_prefix('.'));
    kind.is_some_and(|kind| {
        let asked = (kind.strip_prefix("Asked_")).and_then(|rest| rest.split_once('.'));
        KINDS.contains(&kind)
            || asked.is_some_and(|(n, kind)| n.parse::<usize>().is_ok() && ASKED.contains(&kind))
    })
}

/// The names of the files that an earlier run wrote for the spec with this
/// module. Without its map they are of the user.
fn earlier(out: &Path, module: &str) -> Result<BTreeSet<String>, String> {
    let mut found = BTreeSet::new();
    for entry in fs::read_dir(out).map_err(|why| failed(out, &why))? {
        let name = entry.map_err(|why| failed(out, &why))?.file_name();
        found.extend(name.into_string().ok().filter(|name| is_of(module, name)));
    }
    let map = out.join(format!("{module}.map.json"));
    let map = match fs::read(&map) {
        Err(why) if why.kind() != io::ErrorKind::NotFound => return Err(failed(&map, &why)),
        read => read.unwrap_or_default(),
    };
    let ours = serde_json::from_slice::<Map>(&map)
        .is_ok_and(|map| (&*map.format, map.version, &*map.module) == (FORMAT, VERSION, module));
    match found.first() {
        Some(name) if !ours => Err(format!(
            "{} is not of an export, and this would write over it",
            out.join(name).display()
        )),
        _ => Ok(found),
    }
}

/// Puts the files of a module in the place of those of an earlier run, so that
/// nobody checks one that is no more. Another `flick` does it before or after.
pub fn publish(out: &Path, module: &str, files: &[Artifact]) -> Result<(), String> {
    // another run is between two of its files only while it has the lock
    let look = || {
        let old = OnceCell::new();
        let now = || {
            old.get_or_init(|| earlier(out, module));
            Ok(())
        };
        commit_if(out, &[], &[], None, &now).map_err(|why| failed(out, &why))?;
        old.into_inner().expect("a commit without files asks")
    };
    loop {
        let old = look()?;
        let is_new = |name: &&String| files.iter().any(|file| file.path == **name);
        let removes: Vec<String> = old.iter().filter(|name| !is_new(name)).cloned().collect();
        // the first look under the lock, before anything is written
        let same = OnceCell::new();
        let as_before = || {
            let same = same.get_or_init(|| earlier(out, module).is_ok_and(|now| now == old));
            (same.then_some(())).ok_or_else(|| io::Error::other("its files have changed"))
        };
        let done = commit_if(out, files, &removes, None, &as_before);
        if same.get() != Some(&false) {
            return done.map_err(|why| failed(out, &why));
        }
    }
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
        for spec in &self.specs {
            publish(out, &module_name(spec.value.named()), &[])?;
        }
        Ok(())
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
                Ok((known.machine, known.spec, system, exported, found))
            });
            let (machine, spec, system, exported, found) = match exported {
                Ok(exported) => exported,
                Err(why) => {
                    println!("  no module: {}", self.say(&why, &Place::default()));
                    good = false;
                    continue;
                }
            };
            let map = &exported.map;
            publish(out, &map.module, &files(&system, &exported))?;
            println!("  {}", out.join(format!("{}.tla", map.module)).display());
            if let Some(found) = found {
                extent(&found, machine, &spec);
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

#[cfg(test)]
mod tests {
    use std::{env, process, thread};

    use super::*;

    /// A run that breaks a condition leaves one file more than a run that does
    /// not. Whoever comes last, nothing of the other one stays.
    #[test]
    fn two_runs_at_once_leave_the_files_of_one() {
        let out = env::temp_dir().join(format!("flick-two-exports-{}", process::id()));
        let map = Map {
            format: FORMAT.to_owned(),
            version: VERSION,
            system: String::new(),
            spec: String::new(),
            module: "M".to_owned(),
            text: String::new(),
            config: String::new(),
            table: None,
            max_depth: None,
            variables: Vec::new(),
            sampled: Vec::new(),
            untried: Vec::new(),
            inputs: Vec::new(),
            actions: Vec::new(),
            properties: Vec::new(),
            left: Vec::new(),
            stops: Vec::new(),
        };
        let map = serde_json::to_string(&map).expect("a map has JSON");
        let file = |kind: &str, text: &str| Artifact::source(format!("M.{kind}"), text.to_owned());
        let good = [file("tla", "good"), file("map.json", &map)];
        let bad = [
            file("tla", "bad"),
            file("map.json", &map),
            file("Asked_1.trace.json", "{}"),
        ];
        for _ in 0..100 {
            fs::create_dir_all(&out).expect("dir");
            thread::scope(|all| {
                let bad = all.spawn(|| publish(&out, "M", &bad));
                publish(&out, "M", &good).expect("the files");
                bad.join().expect("no panic").expect("the files");
            });
            let is_bad = fs::read(out.join("M.tla")).expect("a module") == b"bad";
            assert_eq!(out.join("M.Asked_1.trace.json").exists(), is_bad);
            fs::remove_dir_all(&out).expect("remove");
        }
    }
}
