//! What TLC makes of the rules of a program, against what it makes of the states
//! and steps that Flick found and of a module that somebody wrote by hand.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::{env, fs, thread};

use flick_explore::tla::{Exported, Map, Witness, export, export_rules};
use flick_explore::{Explored, Finding, search_whole};
use flick_spec::Term;

use super::{Case, channel, client, made};
use crate::exported::{BELL, RULES};
use crate::specs::{read_with, upload};

/// A new directory for the files of one module.
pub fn place(name: &str) -> PathBuf {
    let name = name.replace(|c: char| !c.is_alphanumeric(), "-");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("ruled")
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("dir");
    dir
}

/// Runs TLC on `module` in `dir`: its exit code and what it says.
pub fn tlc(dir: &Path, arguments: &[&str]) -> (Option<i32>, String) {
    let java = env::var("JAVA_HOME").map_or_else(|_| "java".into(), |home| home + "/bin/java");
    let jar = env::var("FLICK_TLC").expect("`FLICK_TLC` names the jar");
    let out = Command::new(java)
        .args(["-Xss64m", "-cp", &jar, "tlc2.TLC", "-workers", "1"])
        .args(["-fp", "0", "-noGenerateSpecTE", "-metadir", "states"])
        .args(arguments)
        .current_dir(dir)
        .stdin(Stdio::null())
        .output()
        .expect("Java runs");
    let said = [&out.stdout, &out.stderr].map(|text| String::from_utf8_lossy(text));
    (out.status.code(), said.concat())
}

/// How often there is each step: from which state, by which action, to which
/// state.
pub type Graph = BTreeMap<[String; 3], usize>;

/// The graph that TLC makes of a module, with `state` for the text of each
/// state.
pub fn graph(dir: &Path, name: &str, text: &str, spec: &str, state: fn(&str) -> String) -> Graph {
    fs::write(dir.join(format!("{name}.tla")), text).expect("write");
    let config = format!("{spec}CHECK_DEADLOCK FALSE\n");
    fs::write(dir.join(format!("{name}.cfg")), config).expect("write");
    let (code, said) = tlc(dir, &["-dump", "dot,actionlabels", "graph.dot", name]);
    assert_eq!(code, Some(0), "{name} in {}: {said}", dir.display());
    let text = fs::read_to_string(dir.join("graph.dot")).expect("read");
    let text = text.replace("\\\"", "'").replace("\\n", " ");
    let label = |line: &str| {
        let label = line.split("[label=\"").nth(1)?.split('"').next()?;
        Some(label.to_owned())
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

/// The state of the program and what it shows, out of a state of a module.
fn whole(state: &str) -> String {
    let value = |name| {
        let mut variables = state.split("/\\\\ ");
        let found = variables.find_map(|one| one.trim().strip_prefix(name));
        ordered(&mut found.unwrap_or_else(|| panic!("{name}in {state}")))
    };
    format!("{} shows {}", value("state = "), value("shown = "))
}

/// A value of TLC up to the end of its list or record, with the fields of each
/// record by name: TLC has them in the order in which a module first says them.
fn ordered(rest: &mut &str) -> String {
    let mut parts = vec![String::new()];
    while let Some(c) = rest.chars().next() {
        *rest = &rest[c.len_utf8()..];
        let part = parts.last_mut().expect("a part");
        match c {
            '[' => *part += &["[", &ordered(rest), "]"].concat(),
            '<' => {
                *rest = rest.strip_prefix('<').expect("a list");
                *part += &["<<", &ordered(rest), ">>"].concat();
            }
            '>' if rest.starts_with('>') => {
                *rest = &rest[1..];
                break;
            }
            ']' => break,
            ',' => parts.push(String::new()),
            c if c.is_whitespace() => {}
            c => part.push(c),
        }
    }
    if parts.iter().all(|part| part.contains("|->")) {
        parts.sort();
    }
    parts.join(", ")
}

pub const ALL: &str = "SPECIFICATION Spec\n";

fn graph_of(dir: &Path, of: &Exported) -> Graph {
    graph(dir, &of.map.module, &of.module, ALL, whole)
}

fn called(input: &Term) -> String {
    match input {
        Term::Con(con, _) => con.name.to_string(),
        other => other.to_string(),
    }
}

/// The module with the states and steps, and that with the rules.
pub fn both(case: &Case) -> [Exported; 2] {
    read_with(&case.modules(), &case.rules, |machine, reader, spec, _| {
        let model = Explored::of(machine, spec);
        let named = ("Rules", spec);
        let table = export(model, reader, named, "", &called);
        let rules = export_rules(model, reader, named, "", &called);
        [table.map(|(table, _)| table), rules]
            .map(|one| one.unwrap_or_else(|why| panic!("{}: {}", case.name, why.what)))
    })
}

/// What is found of a condition, without the way to it: it may be another one.
fn kind(finding: &Finding) -> &'static str {
    match finding {
        Finding::VerifiedFinite | Finding::CheckedWithinBounds => "it holds",
        Finding::Counterexample(_) => "a counterexample",
        Finding::Waits(_) => "it may wait for ever",
        other => panic!("{other:?}"),
    }
}

/// What Flick itself finds of each condition that says something.
pub fn found(case: &Case) -> BTreeMap<String, &'static str> {
    read_with(&case.modules(), &case.rules, |machine, reader, spec, _| {
        let found = search_whole(Explored::of(machine, spec), reader, spec);
        let names = spec.properties.iter().map(|one| one.name.clone());
        let findings = names.zip(&found.findings);
        let said = findings.filter(|(_, finding)| **finding != Finding::Vacuous);
        said.map(|(name, finding)| (name, kind(finding))).collect()
    })
}

/// What TLC answers to each condition of a module, or why the machine does not
/// make the run that it found.
pub type Answers = BTreeMap<String, Result<&'static str, String>>;

pub fn answers(dir: &Path, case: &Case, of: &Exported) -> Answers {
    let Map { module, .. } = &of.map;
    fs::write(dir.join(format!("{module}.tla")), &of.module).expect("write");
    let mut runs = Vec::new();
    for property in &of.map.properties {
        fs::write(dir.join("one.cfg"), of.alone(property)).expect("write");
        let run = ["-dumpTrace", "json", "run.json", "-config", "one.cfg"];
        let (code, said) = tlc(dir, &[&run[..], &[module]].concat());
        let run = match code {
            Some(0) => None,
            Some(12 | 13) => Some(fs::read_to_string(dir.join("run.json")).expect("read")),
            _ => panic!("{}: {}: {said}", case.name, property.property),
        };
        runs.push((&property.property, run));
    }
    read_with(&case.modules(), &case.rules, |machine, reader, spec, _| {
        let model = Explored::of(machine, spec);
        let answer = |(name, run): (&String, Option<String>)| {
            let asked = spec.properties.iter().find(|one| one.name == *name);
            let asked = asked.expect("a property of the spec");
            let found = run.map_or(Ok("it holds"), |run| {
                let run = Witness::read(&run, &of.map)?;
                let found = run.finding(model, reader, spec, asked, &of.map)?;
                Ok(kind(&found))
            });
            (name.clone(), found)
        };
        runs.into_iter().map(answer).collect()
    })
}

/// A client whose answers wait in a queue for two.
fn wire() -> Case {
    let rules = "import App.Wire as Wire

spec Rules for Upload {
  adapter Wire.wire
  invariant \"stored once\" on state = state.stored <= 1
  invariant \"one at most\" on state = state.waiting <= 1
}
";
    let of = include_str!("../systems/Wire.fl").to_owned();
    Case::new(
        "wire",
        &[("Upload", upload()), ("Wire", of)],
        rules.to_owned(),
    )
}

/// What is asked of the client of the example.
fn asked(fair: &[&str]) -> String {
    let fair = fair
        .iter()
        .map(|action| format!("  fairness weak {action}\n"));
    let fair: String = fair.collect();
    format!(
        "  invariant \"one outstanding commit\" on state = state.recipient.pending_count <= 1
  temporal \"resolution\" =
    phase Uncertain leads_to (phase Sealed or phase Published)
{fair}"
    )
}

/// The bell with the rules of the test of the other module.
fn bell() -> Case {
    let rules = RULES.split_once("(plugin spec)\n").expect("its head").1;
    let rules = rules.replace("\n  explore bounded { max_depth 9 }\n", "");
    Case::new("bell", &[("Upload", BELL.to_owned())], rules)
}

/// Both modules have the same graph and the same answers, and one of the
/// conditions of all of them is broken in each way.
#[test]
#[ignore = "needs Java and TLC"]
fn tlc_finds_in_the_rules_what_it_finds_in_the_states() {
    let fair = ["Create", "Deliver"];
    let clients = [
        client("volatile", &asked(&fair)),
        client("volatile", &asked(&fair[..1])),
        client("faulty", &asked(&fair)),
    ];
    let cases: Vec<Case> = (clients.into_iter())
        .chain([bell(), wire()])
        .chain([0, 7, 13].map(channel))
        .chain((0..12).map(made::machine))
        .collect();
    let compared = |(i, case): (usize, &Case)| {
        let [table, rules] = both(case);
        let named = |of: &str| place(&format!("{i} {} {of}", case.name));
        let [states, rules_dir] = [named("table"), named("rules")];
        assert_eq!(table.map.actions, rules.map.actions, "{}", case.name);
        let (own, found) = (graph_of(&states, &table), graph_of(&rules_dir, &rules));
        assert_eq!(own, found, "{}", case.name);
        assert!(!own.is_empty(), "{}: nothing to compare", case.name);
        let (own, mut found) = (
            answers(&states, case, &table),
            answers(&rules_dir, case, &rules),
        );
        // the table knows that a condition says nothing of these states
        let asks = |name: &str| !table.map.left.iter().any(|left| left.property == name);
        found.retain(|name, _| asks(name));
        assert_eq!(own, found, "{}", case.name);
        let answer = |(name, answer): (_, Result<_, String>)| (name, answer.expect(&case.name));
        let own: BTreeMap<String, _> = own.into_iter().map(answer).collect();
        let mut found = self::found(case);
        found.retain(|name, _| asks(name));
        assert_eq!(own, found, "{}", case.name);
        own.into_values().collect::<Vec<_>>()
    };
    let found: Vec<_> = thread::scope(|scope| {
        let cases: Vec<_> = cases.iter().enumerate().collect();
        let threads = cases.chunks(5).map(|some| {
            let some = some.to_vec();
            scope.spawn(move || some.into_iter().map(compared).collect::<Vec<_>>())
        });
        let threads: Vec<_> = threads.collect();
        let found = threads
            .into_iter()
            .flat_map(|one| one.join().expect("the same"));
        found.flatten().collect()
    });
    for kind in ["it holds", "a counterexample", "it may wait for ever"] {
        let count = found.iter().filter(|one| **one == kind).count();
        assert!(count > 1, "{kind}: {found:?}");
    }
}

/// A module whose rules are not those of the program has another graph or
/// gives another answer.
#[test]
#[ignore = "needs Java and TLC"]
fn a_wrong_rule_does_not_stay_unseen() {
    let other = |case: &Case, wrong: &Case| {
        let dir = place(&wrong.name);
        let [table, _] = both(case);
        let [_, rules] = both(wrong);
        assert_ne!(
            graph_of(&dir, &table),
            graph_of(&dir, &rules),
            "{}",
            wrong.name
        );
    };
    let volatile = client("volatile", &asked(&["Deliver"]));
    let limit = "if issued > 3 then";
    other(&volatile, &volatile.changed(1, limit, "if issued > 4 then"));
    let wire = wire();
    for (right, wrong) in [
        ("client _ when attempt == world.issued ->", "client _ ->"),
        ("world.stored + 1", "world.stored + 2"),
        ("wire = [one, packet]", "wire = [packet, one]"),
    ] {
        other(&wire, &wire.changed(1, right, wrong));
    }

    // a step that leaves the state as it is does not show in the states
    let [table, mut rules] = both(&bell());
    let report = "Do_Report(i) == TRUE";
    assert_eq!(rules.module.matches(report).count(), 1);
    rules.module = rules.module.replace(report, "Do_Report(i) == FALSE");
    let dir = place("bell without its report");
    assert_ne!(graph_of(&dir, &table), graph_of(&dir, &rules));

    // `fairness` of another action
    let fair = client("volatile", &asked(&["Create", "Deliver"]));
    let [_, mut rules] = both(&fair);
    let promise = |name: &str| {
        let mut actions = rules.map.actions.iter();
        let of = actions.find(|one| one.id == name).expect("an action");
        format!("WF_changes(Take({{{}}}))", of.inputs[0])
    };
    let [create, cancel] = ["Create", "Cancel"].map(promise);
    let dir = place("another fairness");
    let answer = |of: &Exported| answers(&dir, &fair, of).remove("resolution");
    assert_eq!(answer(&rules), Some(Ok("it holds")));
    assert_eq!(rules.module.matches(&create).count(), 1);
    rules.module = rules.module.replace(&create, &cancel);
    let why = answer(&rules).expect("an answer").expect_err("a wrong run");
    assert_eq!(why, "it puts off `Create` for ever");
}
