//! `flick spec verify --backend tlc`: TLC answers whether the conditions hold.
//! It gets the module that `flick spec export` writes and nothing of the
//! project. A run that it finds is made again by the decisions of the machine
//! before anybody sees it.

use std::cell::OnceCell;
use std::fs::{self, DirBuilder, File};
use std::io::ErrorKind;
use std::path::{self, Path, PathBuf};
use std::process::{self, Child, Command, Stdio};
use std::sync::atomic::Ordering;
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};
use std::{env, thread};

use flick_backend::ArtifactKind;
use flick_core::project::KnownSpec;
use flick_explore::tla::{Exported, Exposed, Witness};
use flick_explore::{Checker, Explored, Finding, Rule, Search};
use flick_spec::{Place, Reader};
use sha2::{Digest, Sha256};

use super::Report;
use super::export::{failed, files, publish};
use crate::args::{Backend, CheckerArguments};
use crate::artifact::Artifact;
use crate::child;

/// One worker takes the shortest way. With the same hash function it finds the
/// same run each time.
const OPTIONS: [&str; 5] = ["-workers", "1", "-fp", "0", "-noGenerateSpecTE"];

/// What Java gets. TLC writes a run by a call for each of its states.
const JAVA: [&str; 2] = ["-XX:+UseParallelGC", "-Xss64m"];

/// The largest log or run of TLC that is read.
const LARGEST: u64 = 64 << 20;

pub struct Tlc {
    java: PathBuf,
    jar: PathBuf,
    digest: String,
    runtime: String,
    /// As TLC says it when it runs.
    version: OnceCell<String>,
    limit: Duration,
    /// Nobody else writes here: a file of another run would be an answer about
    /// another module.
    dir: PathBuf,
    /// Where the user wants the files.
    pub out: Option<PathBuf>,
    running: Arc<Mutex<Option<Child>>>,
}

impl Drop for Tlc {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

/// A new directory that only this user reads.
fn private() -> Result<PathBuf, String> {
    let mut dir = DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        dir.mode(0o700);
    }
    let mut n = 0;
    loop {
        let path = env::temp_dir().join(format!("flick-tlc-{}-{n}", process::id()));
        match dir.create(&path) {
            Ok(()) => return Ok(path),
            Err(why) if why.kind() == ErrorKind::AlreadyExists && n < 1000 => n += 1,
            Err(why) => return Err(failed(&path, &why)),
        }
    }
}

/// Ends the process and those that it started, as a script around Java does.
fn stop(child: &mut Child) {
    #[cfg(unix)]
    {
        use rustix::process::{Pid, Signal, kill_process_group};
        let _ = kill_process_group(Pid::from_child(child), Signal::KILL);
    }
    let _ = child.kill();
    let _ = child.wait();
}

/// On a signal `flick` ends with what it started and wrote, also in a search
/// between two runs of TLC.
fn end_on_signals(running: Arc<Mutex<Option<Child>>>, dir: PathBuf) {
    let signals = child::signals();
    thread::spawn(move || {
        let signal = loop {
            match signals.load(Ordering::Relaxed) {
                0 => thread::sleep(Duration::from_millis(20)),
                signal => break signal,
            }
        };
        // held to the end, so that no other run starts
        let mut running = running.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(child) = running.as_mut() {
            stop(child);
        }
        let _ = fs::remove_dir_all(dir);
        process::exit(i32::try_from(128 + signal).unwrap_or(1));
    });
}

/// The text of a file of TLC, unless it is too large.
fn text(path: &Path) -> Result<String, String> {
    let size = fs::metadata(path).map_err(|why| failed(path, &why))?.len();
    if size > LARGEST {
        return Err(format!("{} has more than {LARGEST} bytes", path.display()));
    }
    let bytes = fs::read(path).map_err(|why| failed(path, &why))?;
    Ok(String::from_utf8_lossy(&bytes).into_owned())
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
            return if options.tlc.is_some() || options.out.is_some() || options.timeout.is_some() {
                Err("`--tlc`, `--timeout` and `--out` are for `--backend tlc`".into())
            } else {
                Ok(None)
            };
        }
        let jar = (options.tlc.clone()).or_else(|| env::var_os("FLICK_TLC").map(PathBuf::from));
        let jar = jar.ok_or(
            "no TLC to run: name the `tla2tools.jar` of its release 1.8.0 with `--tlc <file>` or in `FLICK_TLC`",
        )?;
        let bytes = fs::read(&jar).map_err(|why| failed(&jar, &why))?;
        // TLC runs in another directory
        let absolute = |path: &Path| path::absolute(path).map_err(|why| failed(path, &why));
        let jar = absolute(&jar)?;
        let java = match env::var_os("JAVA_HOME").filter(|home| !home.is_empty()) {
            Some(home) => absolute(&Path::new(&home).join("bin/java"))?,
            None => "java".into(),
        };
        let dir = private()?;
        let running = Arc::default();
        end_on_signals(Arc::clone(&running), dir.clone());
        let mut tlc = Tlc {
            java,
            jar,
            digest: format!("{:x}", Sha256::digest(bytes)),
            runtime: String::new(),
            version: OnceCell::new(),
            limit: Duration::from_secs(options.timeout.unwrap_or(300)),
            dir,
            out: options.out.clone(),
            running,
        };
        let runtime = tlc.version_of_java();
        tlc.runtime = runtime.map_err(|why| format!("TLC needs Java: {why}"))?;
        Ok(Some(tlc))
    }

    fn version_of_java(&self) -> Result<String, String> {
        let log = self.dir.join("java.log");
        let mut command = Command::new(&self.java);
        command.arg("-version");
        let ended = self.run(command, &log)?;
        let said = text(&log)?;
        // Java says first which options it takes from the environment
        let version = said.lines().find(|line| line.contains(" version \""));
        version.filter(|_| ended == Some(0)).map_or_else(
            || Err(format!("{} does not say its version", self.java.display())),
            |version| Ok(version.to_owned()),
        )
    }

    pub fn checker(&self) -> Checker {
        Checker {
            name: "TLC".into(),
            version: self.version.get().cloned().unwrap_or_default(),
            digest: self.digest.clone(),
            runtime: self.runtime.clone(),
            options: JAVA
                .iter()
                .chain(&OPTIONS)
                .map(ToString::to_string)
                .collect(),
        }
    }

    /// Runs a command of Java. None when the time is over.
    fn run(&self, mut command: Command, log: &Path) -> Result<Option<i32>, String> {
        let said = File::create(log).map_err(|why| failed(log, &why))?;
        let errors = said.try_clone().map_err(|why| failed(log, &why))?;
        command.stdin(Stdio::null()).stdout(said).stderr(errors);
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            command.process_group(0);
        }
        let running = || self.running.lock().unwrap_or_else(PoisonError::into_inner);
        {
            let mut running = running();
            let child = command.spawn();
            *running = Some(child.map_err(|why| failed(&self.java, &why))?);
        }
        let start = Instant::now();
        loop {
            let mut running = running();
            let child = running.as_mut().expect("the child started above");
            let ended = child.try_wait().map_err(|why| failed(&self.java, &why))?;
            let full = fs::metadata(log).is_ok_and(|log| log.len() > LARGEST);
            if ended.is_some() || full || start.elapsed() > self.limit {
                // also what a script around Java left behind
                stop(child);
                *running = None;
                return Ok(ended.map(|status| status.code().unwrap_or(-1)));
            }
            drop(running);
            thread::sleep(Duration::from_millis(20));
        }
    }

    /// Asks for one property of the module in `dir`, in files of its own.
    fn ask(&self, dir: &Path, exported: &Exported, property: &Exposed) -> Result<Answer, String> {
        let module = &exported.map.module;
        let name = |kind: &str| format!("{module}.{}.{kind}", property.name);
        let path = |kind: &str| dir.join(name(kind));
        let (config, log) = (path("cfg"), path("log"));
        fs::write(&config, exported.alone(property)).map_err(|why| failed(&config, &why))?;
        let arguments = [
            "-metadir",
            &name("states"),
            "-dumpTrace",
            "json",
            &name("trace.json"),
            "-config",
            &name("cfg"),
            module,
        ];
        let mut command = Command::new(&self.java);
        command.args(JAVA).arg("-cp").arg(&self.jar);
        command.arg("tlc2.TLC").args(OPTIONS).args(arguments);
        command.current_dir(dir);
        let status = self.run(command, &log)?;
        let _ = fs::remove_dir_all(path("states"));
        let said = match text(&log) {
            Ok(said) => said,
            Err(why) => return Ok(Answer::Failed(why)),
        };
        let mut lines = said.lines();
        let version = lines.find_map(|line| line.strip_prefix("TLC2 Version "));
        if let Some(version) = version {
            self.version.get_or_init(|| version.to_owned());
        }
        Ok(match status {
            Some(0 | 12 | 13) if version.is_none() => {
                Answer::Failed("it did not say its version".into())
            }
            None => {
                let limit = self.limit.as_secs();
                Answer::Stopped(format!("TLC did not end in {limit} s"))
            }
            Some(0) if said.contains("Model checking completed. No error has been found.") => {
                Answer::Holds
            }
            Some(12 | 13) => text(&path("trace.json")).map_or_else(Answer::Failed, Answer::Broken),
            Some(_) => {
                let error = said.lines().find(|line| line.starts_with("Error: "));
                Answer::Failed(
                    error
                        .unwrap_or("it said nothing of the condition")
                        .to_owned(),
                )
            }
        })
    }

    /// Publishes the files of a spec where the user wants them.
    fn keep(&self, dir: &Path, module: &str) -> Result<(), String> {
        let Some(out) = &self.out else { return Ok(()) };
        let mut files = Vec::new();
        for entry in fs::read_dir(dir).map_err(|why| failed(dir, &why))? {
            let path = entry.map_err(|why| failed(dir, &why))?.path();
            // as large as this it was not read either
            if fs::metadata(&path).is_ok_and(|file| file.len() > LARGEST) {
                continue;
            }
            let name = path.file_name().and_then(|name| name.to_str());
            let contents = fs::read(&path).map_err(|why| failed(&path, &why))?;
            files.push(Artifact {
                path: name.expect("a name that flick gave").to_owned(),
                contents,
                kind: ArtifactKind::Source,
            });
        }
        publish(out, module, &files)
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
        let (system, exported, found) = exported.map_err(|why| {
            let why = self.say(&why, &Place::default());
            format!("TLC cannot be asked: {why}")
        })?;
        let dir = tlc.dir.join(&exported.map.module);
        fs::create_dir(&dir).map_err(|why| failed(&dir, &why))?;
        for file in files(&system, &exported) {
            let path = dir.join(&file.path);
            fs::write(&path, &file.contents).map_err(|why| failed(&path, &why))?;
        }
        let (map, spec) = (&exported.map, &known.spec);
        let model = Explored::of(known.machine, spec);
        let mut findings = Vec::new();
        for ((i, property), own) in (spec.properties.iter().enumerate()).zip(&found.findings) {
            let name = format!("Asked_{}", i + 1);
            let Some(exposed) = map.properties.iter().find(|one| one.name == name) else {
                let left = map.left.iter().find(|left| left.property == property.name);
                let why = left.map_or("no reason", |left| &left.why);
                findings.push(match own {
                    // Flick adds this one for the rules inside a step, and the
                    // module has the steps only
                    own if matches!(property.rule, Rule::Settles) => own.clone(),
                    // what Flick says of the condition itself
                    Finding::Vacuous | Finding::Error(_) | Finding::Unsupported(_) => own.clone(),
                    _ => Finding::Inconclusive(format!("TLC was not asked: {why}")),
                });
                continue;
            };
            findings.push(match tlc.ask(&dir, &exported, exposed)? {
                Answer::Holds => match own {
                    Finding::Counterexample(_) | Finding::Waits(_) | Finding::Unsettled(_) => {
                        let why = "TLC finds that it holds, and Flick finds a run that breaks it";
                        Finding::Error(why.into())
                    }
                    own => own.clone(),
                },
                Answer::Broken(run) => Witness::read(&run, map)
                    .and_then(|run| {
                        run.finding(
                            model,
                            reader,
                            spec,
                            property,
                            (&exported, Some(&found.reached)),
                        )
                    })
                    .unwrap_or_else(|why| {
                        Finding::Error(format!("the machine does not make the run of TLC: {why}"))
                    }),
                Answer::Stopped(why) => Finding::Inconclusive(why),
                Answer::Failed(why) => Finding::Error(format!("TLC: {why}")),
            });
        }
        tlc.keep(&dir, &map.module)?;
        fs::remove_dir_all(&dir).map_err(|why| failed(&dir, &why))?;
        Ok(Search { findings, ..found })
    }
}
