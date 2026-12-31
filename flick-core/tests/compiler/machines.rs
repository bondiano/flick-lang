//! What the compiler reads of a `machine` block: its rules, its digest and
//! what the interface of the module tells of both.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::{fs, io};

use flick_core::build::published_interfaces;
use flick_core::diagnostics::Severity;
use flick_core::iface::{Interface, fingerprint, read as parse, write};
use flick_core::plugin::{Expander, Native};
use flick_core::project::{self, Compilation, FoundMachine, Host, Project, machines};
use flick_core::source::SourceMap;
use flick_plugin_machine::MachinePlugin;
use flick_spec::Outcome;

mod hard;

/// The files of a project in memory, over the packages on disk.
pub struct Files(pub BTreeMap<PathBuf, String>);

impl Host for Files {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        match self.0.get(path) {
            Some(text) => Ok(text.clone().into_bytes()),
            None => fs::read(path),
        }
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }

    fn plugin(&self, _: &str, _: Option<&Path>) -> Result<Arc<dyn Expander>, String> {
        Ok(Arc::new(Native::new("machine", MachinePlugin)))
    }

    fn std_override(&self) -> Option<PathBuf> {
        Some(Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std"))
    }
}

const MANIFEST: &str = concat!(
    "schema-version = 1\n[project]\nkind = \"lib\"\n[dependencies]\nstd = \"",
    env!("CARGO_PKG_VERSION"),
    "\"\nmachine = \"",
    env!("CARGO_PKG_VERSION"),
    "\"\n"
);

/// The project of `App` modules, its files and the paths of the modules.
pub fn project_of(
    files_of: &[(&str, &str)],
    sources: &mut SourceMap,
) -> (Files, Project, Vec<PathBuf>) {
    let root = Path::new("/project");
    let modules = (files_of.iter()).map(|(module, text)| {
        (
            root.join(format!("src/App/{module}.fl")),
            (*text).to_owned(),
        )
    });
    let mut host = Files(modules.collect());
    let roots: Vec<PathBuf> = host.0.keys().cloned().collect();
    host.0.insert(root.join("flick.toml"), MANIFEST.to_owned());
    let project = project::discover(&host, sources, root, None)
        .expect("a valid manifest")
        .expect("a project");
    (host, project, roots)
}

/// A project of `App` modules without an error.
pub fn compiled(files_of: &[(&str, &str)], sources: &mut SourceMap) -> Compilation {
    let (host, project, roots) = project_of(files_of, sources);
    let (diagnostics, compilation) = project::compile(&host, sources, Some(&project), &roots);
    let errors = diagnostics.iter().filter(|d| d.severity == Severity::Error);
    assert_eq!(errors.map(|d| &*d.message).collect::<Vec<_>>(), [""; 0]);
    compilation
}

/// The machines of a project with the interfaces a build writes.
fn compile(
    files_of: &[(&str, &str)],
) -> (Vec<FoundMachine>, BTreeMap<String, Interface>, SourceMap) {
    let mut sources = SourceMap::default();
    let compilation = compiled(files_of, &mut sources);
    let published = published_interfaces(&compilation, None, None, None).expect("interfaces");
    let published = (published.into_iter()).map(|(name, face)| (name.to_owned(), face));
    (machines(&compilation.modules), published.collect(), sources)
}

/// The only machine of a project.
pub fn only(files_of: &[(&str, &str)], sources: &mut SourceMap) -> FoundMachine {
    let mut found = machines(&compiled(files_of, sources).modules);
    assert_eq!(found.len(), 1);
    found.remove(0)
}

/// The interface of a module as a build writes it.
pub fn interface(files_of: &[(&str, &str)], module: &str) -> Interface {
    let (_, mut published, _) = compile(files_of);
    published.remove(module).expect("the module")
}

/// The machine of `App.Door` with its interface, and the place of the first
/// code no term says as `line:column`.
fn read(files_of: &[(&str, &str)]) -> (FoundMachine, Interface, Option<String>) {
    let (mut found, mut published, sources) = compile(files_of);
    let found = found.pop().expect("a machine");
    let place = (found.machine.as_ref().ok())
        .and_then(|machine| machine.unsupported())
        .and_then(|why| why.at.0)
        .map(|span| {
            let (line, column) = sources.get(span.file).line_col(span.start);
            format!("{}:{}", line + 1, column + 1)
        });
    let interface = published
        .remove("App.Door")
        .expect("the module of the machine");
    (found, interface, place)
}

/// The rules that accept something or have a condition, one case a line.
fn rules(found: &FoundMachine) -> String {
    let machine = found.machine.as_ref().expect("a description");
    let mut out = format!("initial {}\nobserve {}\n", machine.initial, machine.observe);
    for rule in &machine.rules {
        for case in &rule.cases {
            let when: Vec<String> = case.when.iter().map(ToString::to_string).collect();
            let when = when.join(", ");
            let outcome = match &case.outcome {
                Outcome::Accepted {
                    phase,
                    state,
                    commands,
                } => {
                    format!("{phase}: {state} {commands}")
                }
                Outcome::Rejected(reason) => format!("reject {reason}"),
                Outcome::Unsupported(why) => format!("<{}>", why.what),
            };
            writeln!(out, "{} + {} [{when}] -> {outcome}", rule.phase, rule.input).expect("text");
        }
    }
    out
}

const LIMITS: &str = "module App.Limits exposing (limit, room)

limit : Int
let limit = 3

/// How many more a door lets in.
room : Int -> Int
let room inside = if inside >= limit then 0 else limit - inside
";

const DOOR: &str = "module App.Door exposing (Event(..), Phase(..), State, model)

import App.Limits exposing (room)
import Machine exposing (plugin machine)

let some_guests count =
  let left = room count
  left > 0

machine Door {
  data { inside : Int; last : Option String }
  initial Closed { inside = 0; last = None }
  state Closed | Open Int
  terminal Gone
  event Unlock Int | Enter { names : (String, String) } | Lock | Leave
  command Greet String | Bell
  completion Greet = Heard | Missed String
  reason Full Int | Wrong

  on Closed + Unlock 7 -> Open (data.inside + 1)
  on Open left + Enter { names = (first, second) } when some_guests data.inside
    -> stay { inside = data.inside + 1; last = Some first } emit Greet second emit Bell
  on Open left + Lock -> Closed { last = if left > 1 then data.last else None }
  on Open _ + Missed name -> reject Full (match data.last with | Some n when n == name -> 1 | _ -> 0)
  on Closed + Leave -> Gone
  otherwise reject
}
";

const RULES: &str = "\
initial State$Make Closed { inside = 0; last = None }
observe { inside = state.inside; last = state.last; phase = state.phase }
Closed + Unlock [input == 7] -> Open: State$Make (Open (state.inside + 1)) state []
Closed + Unlock [not (input == 7)] -> reject Unhandled
Closed + Leave [] -> Gone: State$Make Gone state []
Open + Enter [(if state.inside >= 3 then 0 else 3 - state.inside) > 0] -> Open: State$Make (Open state.phase.Open) { inside = state.inside + 1; last = Some input.names.0 } [Greet input.names.1, Bell]
Open + Enter [not ((if state.inside >= 3 then 0 else 3 - state.inside) > 0)] -> reject GuardFailed
Open + Lock [] -> Closed: State$Make Closed { inside = state.inside; last = if state.phase.Open > 1 then state.last else None } []
Open + Missed [] -> reject Denied (Full (if (state.last is Some) && (state.last.Some === input) then 1 else 0))
";

#[test]
fn a_description_has_the_rules_of_the_block() {
    let (found, _, place) = read(&[("Limits", LIMITS), ("Door", DOOR)]);
    assert_eq!(place, None);
    let all = rules(&found);
    let (rest, decided): (Vec<&str>, Vec<&str>) =
        (all.lines()).partition(|line| line.contains(" [] -> reject ") && !line.contains("Denied"));
    assert_eq!(decided, RULES.lines().collect::<Vec<_>>());
    // a rule for each pair, also where nothing is accepted
    let refused = [
        (
            "Closed",
            "Unhandled",
            &["Enter", "Lock", "Heard", "Missed"][..],
        ),
        ("Open", "Unhandled", &["Unlock", "Leave", "Heard"]),
        (
            "Gone",
            "Terminal",
            &["Unlock", "Enter", "Lock", "Leave", "Heard", "Missed"],
        ),
    ];
    let refused = refused.iter().flat_map(|(phase, why, inputs)| {
        (inputs.iter()).map(move |input| format!("{phase} + {input} [] -> reject {why}"))
    });
    assert_eq!(rest, refused.collect::<Vec<_>>());
}

#[test]
fn a_digest_names_the_behavior() {
    let digest = |limits: &str, door: &str| {
        let (found, interface, _) = read(&[("Limits", limits), ("Door", door)]);
        let digest = found.digest.expect("a digest");
        assert_eq!(interface.machines[0].digest.as_ref(), Some(&digest));
        (digest, fingerprint(&interface).expect("a fingerprint"))
    };
    let (known, face) = digest(LIMITS, DOOR);

    // layout, comments and the names of locals
    let laid_out = DOOR
        .replace(
            "  let left = room count\n  left > 0",
            "  // spare\n\n  let free = room count\n  free > 0",
        )
        .replace(
            "Open left + Lock -> Closed { last = if left > 1",
            "Open n + Lock\n    -> Closed { last = if n > 1",
        );
    assert_ne!(laid_out, DOOR);
    assert_eq!(digest(LIMITS, &laid_out).0, known);

    // a private function, its module's constant and a rule: nothing that an
    // importer compiles against
    for (limits, door) in [
        (LIMITS.to_owned(), DOOR.replace("left > 0", "left > 1")),
        (LIMITS.replace("limit = 3", "limit = 4"), DOOR.to_owned()),
        (
            LIMITS.to_owned(),
            DOOR.replace("data.inside + 1; last", "data.inside + 2; last"),
        ),
    ] {
        let (changed, same) = digest(&limits, &door);
        assert_ne!(changed, known);
        assert_eq!(same, face);
    }
}

#[test]
fn an_interface_keeps_what_the_module_does_not_export() {
    let (found, closed, _) = read(&[("Limits", LIMITS), ("Door", DOOR)]);
    let open = DOOR.replace("  otherwise reject", "  otherwise reject\n  publish model");
    let (opened, public, _) = read(&[("Limits", LIMITS), ("Door", &open)]);
    assert_eq!(rules(&found), rules(&opened));

    let [machine] = &closed.machines[..] else {
        panic!("one machine: {:?}", closed.machines);
    };
    assert_eq!(machine.model, None);
    let graph = serde_json::to_string(&machine.graph).expect("JSON");
    // the module exports `Phase(..)` and `Event(..)` alone
    for name in ["Greet", "Bell", "Heard", "Missed", "Full", "room", "Limits"] {
        assert!(!graph.contains(name), "`{name}` in {graph}");
    }
    assert!(
        graph.contains(
            r#"{"id":"Open+Enter","from":"Open","channel":"event","input":"Enter","accepted":[{"to":"Open","commands":["_1","_2"]}],"rejected":["GuardFailed"]}"#
        ),
        "{graph}"
    );

    // the file alone gives a reader all that the source would
    let file = write(&public).expect("a file");
    let read = parse(file.as_bytes(), "App.Door").expect("an interface");
    assert_eq!(read, public);
    let model = read.machines[0].model.as_deref().expect("the rules");
    let machine = opened.machine.expect("a description");
    assert_eq!(model.rules.len(), machine.rules.len());
    assert_eq!(model.graph(&|_| true), machine.graph(&|_| true));
}

#[test]
fn code_no_term_says_has_its_place() {
    let guard = "when some_guests data.inside";
    for (instead, what, at) in [
        ("when Int.bit_and data.inside 1 == 1", "Int.", "when"),
        (
            "when show data.inside == \"1\"",
            "a function of a class",
            "when",
        ),
        (
            "when count_down data.inside == 0",
            "`App.Door.count_down`, a function that calls itself",
            "else count_down",
        ),
    ] {
        let recursive =
            "let rec count_down n = if n <= 0 then 0 else count_down (n - 1)\n\nmachine Door {";
        let door = DOOR
            .replace(guard, instead)
            .replace("machine Door {", recursive);
        let (found, interface, place) = read(&[("Limits", LIMITS), ("Door", &door)]);
        let machine = found.machine.expect("a description");
        let why = machine.unsupported().expect("unsupported code");
        assert!(why.what.contains(what), "{}", why.what);
        let line = door
            .lines()
            .position(|line| line.contains(at))
            .expect("the code")
            + 1;
        assert!(
            place
                .as_deref()
                .is_some_and(|at| at.starts_with(&format!("{line}:"))),
            "{place:?}, expected line {line}"
        );
        // the graph still has both ways, and the interface no private name
        let graph = &interface.machines[0].graph;
        let enter = graph.transitions.iter().find(|t| t.id == "Open+Enter");
        assert!(
            enter.is_some_and(|t| t.accepted.len() == 1 && t.rejected.len() == 1),
            "{enter:?}"
        );
    }
}

/// A `match` with many arms is a chain of conditions, and a local that is
/// read twice stands twice in a term.
#[test]
fn large_code_is_read_or_refused_soon() {
    let read_with = |function: &str| {
        let door = DOOR
            .replace("when some_guests data.inside", "when toll data.inside == 7")
            .replace("  otherwise reject", "  otherwise reject\n  publish model")
            .replace("machine Door {", &format!("{function}\nmachine Door {{"));
        let (found, public, _) = read(&[("Limits", LIMITS), ("Door", &door)]);
        let file = write(&public).expect("a file");
        assert_eq!(parse(file.as_bytes(), "App.Door"), Ok(public));
        let machine = found.machine.expect("a description");
        machine.unsupported().map(|why| why.what.clone())
    };
    let arms = |count: usize| {
        let mut text = "let toll n =\n  match n with\n".to_owned();
        for n in 0..count {
            writeln!(text, "  | {n} -> {}", n + 5).expect("text");
        }
        text + "  | _ -> 0\n"
    };
    assert_eq!(read_with(&arms(40)), None);
    for count in [120, 3000] {
        let why = read_with(&arms(count)).expect("too deep a condition");
        let limits = ["too many nested steps", "more code than one reading takes"];
        assert!(limits.iter().any(|limit| why.contains(limit)), "{why}");
    }

    let mut twice = "let toll n0 =\n".to_owned();
    for n in 0..60 {
        writeln!(twice, "  let n{} = n{n} + n{n}", n + 1).expect("text");
    }
    let why = read_with(&(twice + "  n60\n")).expect("too large a term");
    assert!(why.contains("more code than"), "{why}");
}
