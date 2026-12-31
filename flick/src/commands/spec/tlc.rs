//! `flick spec verify --backend tlc`: TLC answers whether the conditions hold.
//! It gets the module that `flick spec export` writes and nothing of the
//! project. A run that it finds is made again by the decisions of the machine
//! before anybody sees it.

use std::cell::OnceCell;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};
use std::{env, process, thread};

use flick_core::project::KnownSpec;
use flick_explore::tla::{Exported, Exposed, Witness};
use flick_explore::{Checker, Explored, Finding, Search};
use flick_spec::{Place, Reader};
use sha2::{Digest, Sha256};

use super::Report;
use super::export::{failed, write};
use crate::args::{Backend, CheckerArguments};

/// One worker takes the shortest way, and the same one each time.
const OPTIONS: [&str; 3] = ["-workers", "1", "-noGenerateSpecTE"];

pub struct Tlc {
    java: PathBuf,
    jar: PathBuf,
    digest: String,
    runtime: String,
    /// As TLC says it when it runs.
    version: OnceCell<String>,
    limit: Duration,
    dir: Dir,
}

/// Where the files are.
struct Dir {
    path: PathBuf,
    keep: bool,
}

impl Drop for Dir {
    fn drop(&mut self) {
        if !self.keep {
            let _ = fs::remove_dir_all(&self.path);
        }
    }
}

/// What TLC says of one condition.
enum Answer {
    Holds,
    /// The run that it wrote.
    Broken(String),
    /// Why there is no answer.
    Stopped(String),
    Failed(String),
}

impl Tlc {
    /// The checker that the user asked for, none for Flick itself. An error
    /// says what is missing.
    pub fn new(options: &CheckerArguments) -> Result<Option<Tlc>, String> {
        if options.backend == Backend::Flick {
            return Ok(None);
        }
        let jar = (options.tlc.clone()).or_else(|| env::var_os("FLICK_TLC").map(PathBuf::from));
        let jar = jar.ok_or(
            "no TLC to run: name the `tla2tools.jar` of its release 1.8.0 with `--tlc <file>` or in `FLICK_TLC`",
        )?;
        let bytes = fs::read(&jar).map_err(|why| failed(&jar, &why))?;
        let jar = fs::canonicalize(&jar).map_err(|why| failed(&jar, &why))?;
        let java = env::var_os("JAVA_HOME")
            .map_or_else(|| "java".into(), |home| Path::new(&home).join("bin/java"));
        let said = Command::new(&java).arg("-version").output();
        let said = said.map_err(|why| format!("TLC needs Java: {}", failed(&java, &why)))?;
        let runtime = String::from_utf8_lossy(&said.stderr);
        let own = || env::temp_dir().join(format!("flick-tlc-{}", process::id()));
        let dir = Dir {
            path: options.out.clone().unwrap_or_else(own),
            keep: options.out.is_some(),
        };
        fs::create_dir_all(&dir.path).map_err(|why| failed(&dir.path, &why))?;
        Ok(Some(Tlc {
            java,
            jar,
            digest: format!("{:x}", Sha256::digest(bytes)),
            runtime: runtime.lines().next().unwrap_or_default().to_owned(),
            version: OnceCell::new(),
            limit: Duration::from_secs(options.timeout),
            dir,
        }))
    }

    pub fn checker(&self) -> Checker {
        Checker {
            name: "TLC".into(),
            version: self.version.get().cloned().unwrap_or_default(),
            digest: self.digest.clone(),
            runtime: self.runtime.clone(),
            options: OPTIONS.map(str::to_owned).into(),
        }
    }

    /// Asks for one property of the module, in files of its own.
    fn ask(&self, exported: &Exported, property: &Exposed) -> Result<Answer, String> {
        let module = &exported.map.module;
        let name = |kind: &str| format!("{module}.{}.{kind}", property.name);
        let path = |kind: &str| self.dir.path.join(name(kind));
        let (config, trace, log) = (path("cfg"), path("trace.json"), path("log"));
        fs::write(&config, exported.alone(property)).map_err(|why| failed(&config, &why))?;
        // one of a run before this one would be taken for an answer
        if let Err(why) = fs::remove_file(&trace)
            && trace.exists()
        {
            return Err(failed(&trace, &why));
        }
        let said = File::create(&log).map_err(|why| failed(&log, &why))?;
        let errors = said.try_clone().map_err(|why| failed(&log, &why))?;
        let mut child = Command::new(&self.java)
            .arg("-XX:+UseParallelGC")
            .arg("-cp")
            .arg(&self.jar)
            .arg("tlc2.TLC")
            .args(OPTIONS)
            .args(["-metadir", &name("states"), "-dumpTrace", "json"])
            .args([&name("trace.json"), "-config", &name("cfg"), module])
            .current_dir(&self.dir.path)
            .stdin(Stdio::null())
            .stdout(said)
            .stderr(errors)
            .spawn()
            .map_err(|why| failed(&self.java, &why))?;
        let start = Instant::now();
        let status = loop {
            match child.try_wait().map_err(|why| failed(&self.java, &why))? {
                Some(status) => break Some(status),
                None if start.elapsed() > self.limit => {
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                None => thread::sleep(Duration::from_millis(20)),
            }
        };
        let _ = fs::remove_dir_all(path("states"));
        let said = fs::read(&log).map_err(|why| failed(&log, &why))?;
        let said = String::from_utf8_lossy(&said);
        if let Some(version) = said
            .lines()
            .find_map(|line| line.strip_prefix("TLC2 Version "))
        {
            self.version.get_or_init(|| version.to_owned());
        }
        let Some(status) = status else {
            let limit = self.limit.as_secs();
            return Ok(Answer::Stopped(format!("TLC did not end in {limit} s")));
        };
        Ok(match status.code() {
            Some(0) if said.contains("Model checking completed. No error has been found.") => {
                Answer::Holds
            }
            Some(12 | 13) => match fs::read_to_string(&trace) {
                Ok(run) => Answer::Broken(run),
                Err(why) => Answer::Failed(failed(&trace, &why)),
            },
            _ => {
                let error = said.lines().find(|line| line.starts_with("Error: "));
                Answer::Failed(
                    error
                        .unwrap_or("it said nothing of the condition")
                        .to_owned(),
                )
            }
        })
    }
}

impl Report<'_> {
    /// What TLC finds of the spec, on the states that Flick found.
    pub fn asked(
        &self,
        tlc: &Tlc,
        known: &KnownSpec<'_>,
        reader: &mut Reader<'_>,
    ) -> Result<Search, String> {
        let exported = known.exported(reader, self.sources);
        let (system, exported) = exported.map_err(|why| {
            let why = self.say(&why, &Place::default());
            format!("TLC cannot be asked: {why}")
        })?;
        write(&tlc.dir.path, &system, &exported)?;
        let (map, spec) = (&exported.map, &known.spec);
        let model = Explored::of(known.machine, spec);
        let mut findings = Vec::new();
        for ((i, property), own) in
            (spec.properties.iter().enumerate()).zip(&exported.found.findings)
        {
            let name = format!("Asked_{}", i + 1);
            let Some(exposed) = map.properties.iter().find(|one| one.name == name) else {
                let left = map.left.iter().find(|left| left.property == property.name);
                let why = left.map_or("no reason", |left| &left.why);
                findings.push(match own {
                    // what Flick says of the condition itself
                    Finding::Vacuous | Finding::Error(_) | Finding::Unsupported(_) => own.clone(),
                    _ => Finding::Inconclusive(format!("TLC was not asked: {why}")),
                });
                continue;
            };
            findings.push(match tlc.ask(&exported, exposed)? {
                Answer::Holds => match own {
                    Finding::Counterexample(_) | Finding::Waits(_) | Finding::Unsettled(_) => {
                        let why = "TLC finds that it holds, and Flick finds a run that breaks it";
                        Finding::Error(why.into())
                    }
                    own => own.clone(),
                },
                Answer::Broken(run) => Witness::read(&run, map)
                    .and_then(|run| run.finding(model, reader, spec, property, map))
                    .unwrap_or_else(|why| {
                        Finding::Error(format!("the machine does not make the run of TLC: {why}"))
                    }),
                Answer::Stopped(why) => Finding::Inconclusive(why),
                Answer::Failed(why) => Finding::Error(format!("TLC: {why}")),
            });
        }
        Ok(Search {
            findings,
            ..exported.found
        })
    }
}
