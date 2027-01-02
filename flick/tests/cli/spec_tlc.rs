//! `flick spec verify --backend tlc`: what Flick makes of the answers of TLC.
//! The tests that need the real one are ignored and run every night; the others
//! run a script in the place of Java.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::{Command, Output, Stdio};
use std::time::Duration;
use std::{env, fs, thread};

use flick_explore::Report;
use serde_json::Value;

use super::spec_policy::{described, spec};
use crate::common::{example, write_script};

/// Puts a script in the place of Java, and a file in that of TLC.
fn java(dir: &Path, answers: &str) {
    let bin = dir.join("java/bin");
    fs::create_dir_all(&bin).expect("dir");
    fs::create_dir_all(dir.join("temp")).expect("dir");
    let version = "[ \"$1\" = -version ] && { echo 'Picked up JAVA_TOOL_OPTIONS: secret' >&2; echo 'openjdk version \"0\"' >&2; exit; }";
    let script = format!("#!/bin/sh\n{version}\necho 'TLC2 Version 9 (rev: 1)'\n{answers}\n");
    write_script(&bin.join("java"), &script);
    fs::write(dir.join("tla2tools.jar"), "not a jar").expect("write");
}

/// Verifies `name` with what [`java`] put there.
fn ask(dir: &Path, name: &str, more: &[&str]) -> Output {
    asking(dir, name).args(more).output().expect("flick runs")
}

fn asking(dir: &Path, name: &str) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_flick"));
    command.args(["spec", "verify", name, "--backend", "tlc"]);
    command.current_dir(dir);
    command.env("JAVA_HOME", dir.join("java"));
    command.env("FLICK_TLC", dir.join("tla2tools.jar"));
    command.env("TMPDIR", dir.join("temp"));
    command
}

fn said(out: &Output) -> String {
    let texts = [&out.stdout, &out.stderr].map(|text| String::from_utf8_lossy(text));
    texts.concat()
}

const HOLDS: &str = "echo 'Model checking completed. No error has been found.'";

#[test]
fn without_tlc_or_java_nothing_is_checked() {
    let dir = example("verified-upload", "examples/no-tlc");
    let run = |vars: &[(&str, &str)], part: &str| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_flick"));
        command.args(["spec", "verify", "--backend", "tlc"]);
        command.env_remove("FLICK_TLC").envs(vars.iter().copied());
        let out = command.current_dir(&dir).output().expect("flick runs");
        assert_eq!(out.status.code(), Some(2));
        let said = said(&out);
        assert!(said.contains(part) && !said.contains("verified"), "{said}");
    };
    run(&[], "no TLC to run: name the `tla2tools.jar`");
    run(&[("FLICK_TLC", "none.jar")], "none.jar");
    let java = [("FLICK_TLC", "flick.toml"), ("JAVA_HOME", "nowhere")];
    run(&java, "nowhere/bin/java");
    // Flick itself needs neither
    spec(&dir, &["verify", "UploadSafety"], 0);
}

/// A Java that says nothing ends like a TLC that does.
#[test]
fn a_java_that_hangs_does_not_hold_the_command() {
    let dir = example("verified-upload", "examples/verified-upload-slow-java");
    java(&dir, HOLDS);
    write_script(&dir.join("java/bin/java"), "#!/bin/sh\nexec sleep 60\n");
    let out = ask(&dir, "UploadSafety", &["--timeout", "1"]);
    assert_eq!(out.status.code(), Some(2));
    let said = said(&out);
    assert!(said.contains("does not say its version"), "{said}");
}

#[test]
fn an_answer_that_cannot_be_trusted_does_not_pass() {
    let dir = example("verified-upload", "examples/verified-upload-odd-tlc");
    let trace = |i: usize| format!("FaultyClient.Asked_{i}.trace.json");
    let cut = format!("echo '{{\"counterexample\":' > {}", trace(2));
    // what is said of `one outstanding commit` and of `no deadlock`
    for ([first, second], whys) in [
        (
            [HOLDS, "true"],
            [
                "TLC finds that it holds, and Flick finds a run that breaks it",
                "TLC: it said nothing of the condition",
            ],
        ),
        // the run of another time is no answer
        (
            ["exit 12", &format!("{cut}; exit 12")],
            [
                &*trace(1),
                "the machine does not make the run of TLC: no JSON",
            ],
        ),
        (
            [
                "echo 'Error: unrecognized option'; exit 1",
                &format!("{cut}; exec sleep 60"),
            ],
            ["TLC: Error: unrecognized option", "TLC did not end in 1 s"],
        ),
    ] {
        let answers = format!("case \"$*\" in\n*Asked_1*) {first};;\n*) {second};;\nesac");
        java(&dir, &answers);
        if dir.join("out/FaultyClient.map.json").exists() {
            fs::write(dir.join("out").join(trace(1)), "{}").expect("write");
        }
        let out = ask(&dir, "FaultyClient", &["--out", "out", "--timeout", "1"]);
        assert_eq!(out.status.code(), Some(1), "{answers}");
        let said = said(&out);
        assert!(said.contains("0 passed, 2 failed"), "{answers}: {said}");
        for why in whys {
            assert!(said.contains(why), "{answers}: {said}");
        }
        assert!(
            said.contains("evidence.json: `Flick: Open Result"),
            "{said}"
        );
    }

    java(&dir, HOLDS);
    let script = dir.join("java/bin/java");
    let silent = fs::read_to_string(&script).expect("read");
    write_script(&script, &silent.replace("TLC2 Version", "Something"));
    let said = said(&ask(&dir, "UploadSafety", &[]));
    assert!(said.contains("TLC: it did not say its version"), "{said}");
}

/// Nobody waits until it fills the disk, and nobody reads it.
#[test]
fn a_log_without_an_end_is_stopped() {
    let dir = example("verified-upload", "examples/verified-upload-loud-tlc");
    java(&dir, "while :; do head -c 9000000 /dev/zero; done");
    let out = ask(&dir, "UploadSafety", &["--out", "out", "--timeout", "600"]);
    let said = said(&out);
    assert!(said.contains(".log has more than 67108864 bytes"), "{said}");
    let file = |name: &str| dir.join(format!("out/UploadSafety.{name}"));
    assert!(file("tla").exists() && !file("Asked_1.log").exists());
}

/// Files that Flick did not write stay, and nobody runs what is no more.
#[test]
fn the_directory_of_the_user_keeps_their_files() {
    let dir = example("verified-upload", "examples/verified-upload-kept-tlc");
    java(&dir, HOLDS);
    let out = dir.join("out");
    let file = |name: &str| out.join(format!("UploadSafety.{name}"));
    fs::create_dir_all(&out).expect("dir");
    fs::write(file("tla"), "mine").expect("write");
    let refused = ask(&dir, "UploadSafety", &["--out", "out"]);
    assert_eq!(refused.status.code(), Some(2));
    assert!(said(&refused).contains("UploadSafety.tla is not of an export"));
    let [_, why] = spec(&dir, &["export", "UploadSafety", "--out", "out"], 2);
    assert!(why.contains("is not of an export"), "{why}");
    // a map has to be one
    fs::write(file("map.json"), "{}").expect("write");
    spec(&dir, &["export", "UploadSafety", "--out", "out"], 2);
    assert_eq!(fs::read(file("tla")).expect("read"), b"mine");

    fs::remove_dir_all(&out).expect("remove");
    fs::create_dir_all(&out).expect("dir");
    fs::write(file("Asked_1.log"), "mine").expect("write");
    let refused = ask(&dir, "UploadSafety", &["--out", "out"]);
    assert!(said(&refused).contains("UploadSafety.Asked_1.log is not of an export"));
    fs::remove_file(file("Asked_1.log")).expect("remove");
    assert!(
        ask(&dir, "UploadSafety", &["--out", "out"])
            .status
            .success()
    );
    assert!(file("tla").exists() && file("Asked_1.log").exists());
    fs::write(file("Asked_99.log"), HOLDS).expect("write");
    for name in ["notes", "Asked_why.log", "Asked_1.txt"] {
        fs::write(file(name), "mine").expect("write");
    }
    spec(&dir, &["export", "UploadSafety", "--out", "out"], 0);
    assert!(file("tla").exists() && file("notes").exists());
    assert!(file("Asked_why.log").exists() && file("Asked_1.txt").exists());
    assert!(!file("Asked_1.log").exists() && !file("Asked_99.log").exists());

    let evidence = out.join("evidence.json");
    fs::write(&evidence, "{}").expect("write");
    let refused = ask(&dir, "UploadSafety", &["--out", "out"]);
    assert_eq!(refused.status.code(), Some(2));
    assert!(said(&refused).contains("evidence.json is not of `flick spec`"));
    assert_eq!(fs::read(&evidence).expect("read"), b"{}");

    let [_, why] = spec(&dir, &["verify", "--out", "out"], 2);
    assert!(why.contains("are for `--backend tlc`"), "{why}");
}

#[cfg(unix)]
fn kill(arguments: &[&str]) -> bool {
    let mut kill = Command::new("kill");
    let status = kill.args(arguments).stderr(Stdio::null()).status();
    status.expect("kill runs").success()
}

/// Waits until the process ended whose number the file has.
#[cfg(unix)]
fn assert_gone(pid: &Path) {
    let sleeper = fs::read_to_string(pid).expect("read");
    let gone = (0..500).any(|_| {
        thread::sleep(Duration::from_millis(10));
        !kill(&["-0", sleeper.trim()])
    });
    assert!(gone, "what the script started still runs");
}

/// A script around Java may leave a process behind when it ends by itself.
#[cfg(unix)]
#[test]
fn nothing_of_a_run_stays_after_it() {
    let dir = example("verified-upload", "examples/verified-upload-left-tlc");
    java(&dir, &format!("sleep 300 & echo $! > ../../pid\n{HOLDS}"));
    assert!(ask(&dir, "UploadSafety", &[]).status.success());
    assert_gone(&dir.join("temp/pid"));
}

/// A signal ends TLC too, and the files of the run go with it.
#[cfg(unix)]
#[test]
fn a_signal_ends_the_run_of_tlc() {
    let dir = example("verified-upload", "examples/verified-upload-signal-tlc");
    java(
        &dir,
        "sleep 300 & echo $! > ../../pid.new; mv ../../pid.new ../../pid; wait",
    );
    let mut command = asking(&dir, "UploadSafety");
    let mut flick = command
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .expect("flick runs");
    let pid = dir.join("temp/pid");
    while !pid.exists() {
        assert!(flick.try_wait().expect("a child").is_none(), "it ended");
        thread::sleep(Duration::from_millis(10));
    }
    assert!(kill(&["-s", "TERM", &flick.id().to_string()]));
    assert_eq!(flick.wait().expect("it ends").code(), Some(128 + 15));
    assert_gone(&pid);
    fs::remove_file(&pid).expect("remove");
    let temp = fs::read_dir(dir.join("temp")).expect("read dir");
    assert_eq!(temp.count(), 0, "nothing is left");
}

/// What TLC says that holds is what Flick finds; the file tells who was asked.
#[test]
fn evidence_names_the_checker_that_was_asked() {
    let dir = example("verified-upload", "examples/verified-upload-two-tlc");
    java(&dir, HOLDS);
    let one = || ask(&dir, "UploadSafety", &["--json"]);
    let [first, second] = thread::scope(|scope| {
        [scope.spawn(one), scope.spawn(one)].map(|run| run.join().expect("a run"))
    });
    assert!(first.status.success(), "{}", said(&first));
    assert_eq!(first.stdout, second.stdout);
    let temp = fs::read_dir(dir.join("temp")).expect("read dir");
    assert_eq!(temp.count(), 0, "nothing is left");

    let text = String::from_utf8(first.stdout).expect("UTF-8");
    described(&text);
    let mut asked = Report::read(&text).expect("a file");
    let checker = asked.checker.take().expect("a checker");
    assert_eq!(
        (&*checker.name, &*checker.version, &*checker.runtime),
        ("TLC", "9 (rev: 1)", "openjdk version \"0\"")
    );
    assert!(checker.options.iter().any(|one| one == "-Xss64m"));
    let [own, _] = spec(&dir, &["verify", "UploadSafety", "--json"], 0);
    assert_eq!(asked, Report::read(&own).expect("a file"));

    // the files of TLC have it beside them, whatever is printed
    for more in [&["--out", "out"][..], &["--out", "out", "--json"]] {
        assert!(ask(&dir, "UploadSafety", more).status.success());
        let kept = fs::read_to_string(dir.join("out/evidence.json")).expect("read");
        assert_eq!(kept, text);
    }
}

/// The real TLC, which `FLICK_TLC` has to name.
#[test]
#[ignore = "needs Java and TLC"]
fn tlc_answers_as_flick_does() {
    let dir = example("verified-upload", "examples/verified-upload-tlc");
    // an answer is always written, and nobody has to bring it
    let rules = dir.join("src/Shop/Rules.fl");
    let text = fs::read_to_string(&rules).expect("read");
    let silent = &text[text.find("spec SilentStore").expect("a spec")..];
    let silent = &silent[..silent.find("\n}\n").expect("its end") + 3];
    let starved = silent
        .replace("SilentStore", "StarvedClient")
        .replace("weak Deliver", "weak Create");
    let text = text.replacen("exposing (", "exposing (StarvedClient, ", 1) + "\n" + &starved;
    fs::write(&rules, text).expect("write");

    let kinds = |text: &str| -> Vec<Value> {
        let file: Value = serde_json::from_str(text).expect("JSON");
        let records = file["records"].as_array().expect("records").iter();
        let kind = |of: &Value| {
            let property = &of["claim"]["property"];
            [
                &property["spec"],
                &property["name"],
                &of["evidence"]["kind"],
            ]
            .map(Value::clone)
        };
        records.map(|record| kind(record).into()).collect()
    };
    let [own, _] = spec(&dir, &["verify", "--json"], 1);
    let [asked, _] = spec(&dir, &["verify", "--json", "--backend", "tlc"], 1);
    described(&asked);
    assert_eq!(kinds(&own), kinds(&asked));
    for (name, kind) in [
        ("FaultyClient", "counterexample"),
        ("SilentStore", "lasso"),
        ("StarvedClient", "lasso"),
    ] {
        let found = kinds(&asked);
        assert!(
            found.iter().any(|one| one[0] == name && one[2] == kind),
            "{found:?}"
        );
    }
    fs::write(dir.join("found.json"), &asked).expect("write");
    let [again, _] = spec(&dir, &["replay", "found.json"], 1);
    assert!(again.contains("9 the same, 0 not; 3 not enough"), "{again}");
}

/// How often there is each step: from which state, by which action, to which
/// state.
type Graph = BTreeMap<[String; 3], usize>;

/// The graph that TLC makes of a module, with `state` for the text of each
/// state.
fn graph(dir: &Path, module: &str, state: fn(&str) -> String) -> Graph {
    let java = env::var("JAVA_HOME").map_or_else(|_| "java".into(), |home| home + "/bin/java");
    let jar = env::var("FLICK_TLC").expect("`FLICK_TLC` names the jar");
    let out = Command::new(java)
        .args([
            "-cp", &jar, "tlc2.TLC", "-workers", "1", "-metadir", "states",
        ])
        .args(["-dump", "dot,actionlabels", "graph.dot", module])
        .current_dir(dir)
        .output()
        .expect("Java runs");
    assert!(dir.join("graph.dot").exists(), "{}", said(&out));
    let text = fs::read_to_string(dir.join("graph.dot")).expect("read");
    let text = text.replace("\\\"", "'").replace("\\n", " ");
    let label = |line: &str| {
        Some(
            line.split("[label=\"")
                .nth(1)?
                .split('"')
                .next()?
                .to_owned(),
        )
    };
    let (mut states, mut steps) = (BTreeMap::new(), Vec::new());
    for line in text.lines() {
        let (Some(id), Some(label)) = (line.split(' ').next(), label(line)) else {
            continue;
        };
        if let Some((from, to)) = line.split_once(" -> ") {
            let to = to.split(' ').next().expect("a state");
            let action = label.trim_start_matches("Do_").split('(').next();
            steps.push((from, action.expect("a name").to_owned(), to));
        } else {
            states.insert(id, state(&label));
        }
    }
    // a state that TLC has once for each way into it goes on the same way
    let mut one = BTreeMap::new();
    for (id, state) in &states {
        one.entry(state).or_insert(*id);
    }
    steps.retain(|(from, ..)| one[&states[from]] == *from);
    let mut graph = Graph::new();
    for (from, action, to) in steps {
        let step = [states[from].clone(), action, states[to].clone()];
        *graph.entry(step).or_default() += 1;
    }
    graph
}

/// The word that follows `key`.
fn after<'t>(text: &'t str, key: &str) -> &'t str {
    let rest = text
        .split_once(key)
        .unwrap_or_else(|| panic!("{key} in {text}"))
        .1;
    rest.split(|c: char| !c.is_alphanumeric())
        .next()
        .expect("a word")
}

fn by_hand(state: &str) -> String {
    let pending = state.split_once("pending = {").expect("a set").1;
    let pending = pending.split('}').next().expect("a set").replace(", ", " ");
    let parts = ["phase = '", "issued = ", "duplicate = ", "ready = "];
    format!(
        "{} [{pending}]",
        parts.map(|key| after(state, key)).join(" ")
    )
}

fn exported(state: &str) -> String {
    let state = state.split("shown = ").next().expect("the state");
    let pending = ["first", "second", "third"].into_iter().zip(1..);
    let pending = pending.filter(|(name, _)| after(state, &format!("{name} |-> ")) == "TRUE");
    let pending: Vec<_> = pending.map(|(_, attempt)| attempt.to_string()).collect();
    let parts = ["Make', <<'", "issued |-> ", "repeated |-> ", "answer |-> "];
    format!(
        "{} [{}]",
        parts.map(|key| after(state, key)).join(" "),
        pending.join(" ")
    )
}

/// Somebody who does not know how Flick makes a module wrote the same client.
#[test]
#[ignore = "needs Java and TLC"]
fn tlc_makes_the_graph_of_a_module_written_by_hand() {
    let dir = example("verified-upload", "examples/verified-upload-graph");
    let out = dir.join("out");
    let specs = ["UploadSafety", "FaultyClient"];
    for (into, more) in [("out", &[][..]), ("rules", &["--symbolic"])] {
        let export = [&["export", "--out", into], &specs[..], more].concat();
        spec(&dir, &export, 0);
    }
    fs::write(out.join("Upload.tla"), include_str!("spec_tlc/Upload.tla")).expect("write");
    let plain = "CHECK_DEADLOCK FALSE\n";
    for (name, correlates, count) in [(specs[0], "TRUE", 26), (specs[1], "FALSE", 22)] {
        let config = format!("SPECIFICATION Base\nCONSTANT Correlate = {correlates}\n{plain}");
        fs::write(out.join("Upload.cfg"), config).expect("write");
        let own = graph(&out, "Upload", by_hand);
        assert_eq!(own.values().sum::<usize>(), count);
        for dir in [&out, &dir.join("rules")] {
            let config = "SPECIFICATION Spec\n".to_owned() + plain;
            fs::write(dir.join(format!("{name}.cfg")), config).expect("write");
            assert_eq!(graph(dir, name, exported), own);
        }

        // a step to another state does not stay unseen
        let file = out.join(format!("{name}.tla"));
        let text = fs::read_to_string(&file).expect("read");
        assert_eq!(text.matches("<<<<1, 2, ").count(), 1);
        fs::write(&file, text.replace("<<<<1, 2, ", "<<<<1, 3, ")).expect("write");
        assert_ne!(graph(&out, name, exported), own);
    }
}
