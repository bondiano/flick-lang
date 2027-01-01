//! What a saved graph tells of the dependencies of a module.

use std::fmt::Write;

use super::*;
use crate::project::{Asked, Dependencies, dependencies, graphs_of};

const BASE: &str = "module A.Base exposing (x)\nx : Float\nlet x = 1\n";
const SIDES: [(&str, &str); 2] = [("Left", "l"), ("Right", "r")];
const TOP: &str = "module A.Use exposing (y)\nimport A.Left exposing (l)\nimport A.Right exposing (r)\ny : Float\nlet y = l + r\n";
const OTHER: &str = "module A.Other exposing (o)\no : Float\nlet o = 2\n";

/// `A.Use` on `A.Left` and `A.Right`, both on `A.Base`, and `A.Other` alone.
fn diamond() -> Memory {
    let side = |(module, value): (&str, &str)| {
        let text = format!(
            "module A.{module} exposing ({value})\nimport A.Base exposing (x)\n{value} : Float\nlet {value} = x\n"
        );
        (module.to_owned(), text)
    };
    let own = [("Base", BASE), ("Use", TOP), ("Other", OTHER)];
    let own = own.map(|(module, text)| (module.to_owned(), text.to_owned()));
    let files = own.into_iter().chain(SIDES.map(side));
    Memory(
        files
            .map(|(module, text)| (PathBuf::from(format!("/p/src/A/{module}.fl")), text))
            .collect(),
    )
}

/// The graph that a check of `host` leaves.
fn checked(host: &Memory, saved: &Saved) -> Vec<u8> {
    let roots = ["/p/src/A/Use.fl", "/p/src/A/Other.fl"].map(PathBuf::from);
    let mut cache = ModuleCache::of_process("one", saved);
    said_for(host, &roots, Mode::Check, Some(&mut cache), 0, |_| {});
    let start = graphs_of(Path::new("/p"));
    let saved = saved.lock().expect("the store");
    let mut graphs = saved.iter().filter(|(name, _)| name.starts_with(&start));
    let (_, graph) = graphs.next().expect("the graph of the project");
    assert!(graphs.next().is_none(), "one for one kind of check");
    graph.clone()
}

fn at<'a>(list: &'a [Asked], id: &str) -> &'a Asked {
    let found = list.iter().find(|asked| asked.id == id);
    found.unwrap_or_else(|| panic!("no `{id}` in {:?}", ids(list)))
}

fn ids(list: &[Asked]) -> Vec<&str> {
    list.iter().map(|asked| &*asked.id).collect()
}

#[test]
fn a_saved_graph_tells_what_a_module_reads_and_what_reads_it() {
    let graph = checked(&diamond(), &Saved::default());
    let of = |module: &str| dependencies(&graph, module).expect("a check of the module");
    let left = of("A.Left");
    assert_eq!(left.reads[0].id, "module A.Left");
    assert_eq!(
        left.reads[0].edges,
        [
            "source A.Left",
            "setting config",
            "setting mode",
            "setting plugin inputs",
            "world A.Left",
            "foreign ",
            "shape A.Left",
            "named A.Base by A.Left",
        ],
        "in the order of the reads"
    );
    assert_eq!(
        at(&left.reads, "named A.Base by A.Left").edges,
        ["words A.Left", "values A.Base"]
    );
    assert_eq!(at(&left.reads, "values A.Base").edges, ["exported A.Base"]);
    assert_eq!(
        at(&left.reads, "exported A.Base").edges,
        ["site A.Base", "module A.Base"]
    );
    assert!(!left.truncated);

    // both ways to `A.Base`, which is there once
    let top = of("A.Use");
    for (module, _) in SIDES {
        let read = at(&top.reads, &format!("module A.{module}"));
        let through = format!("named A.Base by A.{module}");
        assert!(read.edges.contains(&through), "{read:?}");
    }
    let base = |list: &[Asked]| list.iter().filter(|a| a.id == "module A.Base").count();
    assert_eq!(base(&top.reads), 1);
    assert_eq!(ids(&top.read_by)[..2], ["module A.Use", "said A.Use"]);

    // the other way every reader of the interface, and no one else
    let back = of("A.Base");
    let readers = &at(&back.read_by, "values A.Base").edges;
    assert_eq!(
        *readers,
        ["named A.Base by A.Left", "named A.Base by A.Right"]
    );
    at(&back.read_by, "module A.Use");
    for list in [&back.read_by, &back.reads, &top.reads, &top.read_by] {
        assert!(!ids(list).iter().any(|id| id.contains("A.Other")));
    }
    assert_eq!(
        of("A.Other").read_by.len(),
        2,
        "the module and what it says"
    );
    assert_eq!(dependencies(&graph, "A.Gone"), None);
    assert_eq!(dependencies(&graph[1..], "A.Use"), None, "no graph");
}

/// A name that no module has is a read too: a module that takes it is why
/// another is checked again.
#[test]
fn a_look_for_a_module_that_is_not_there_is_an_edge() {
    let host = diamond();
    let text = TOP.replace("\ny :", "\nimport A.Gone\ny :");
    let host = Memory(
        (host.0.into_iter())
            .map(|(path, old)| {
                let new = path.ends_with("Use.fl").then(|| text.clone());
                (path, new.unwrap_or(old))
            })
            .collect(),
    );
    let saved = Saved::default();
    let graph = checked(&host, &saved);
    let Dependencies { reads, .. } = dependencies(&graph, "A.Use").expect("a check");
    let absent: Vec<&str> = (reads.iter().filter(|asked| asked.absent))
        .map(|asked| &*asked.id)
        .collect();
    assert_eq!(absent, ["site A.Gone"]);
    assert_eq!(at(&reads, "exported A.Gone").edges[0], "site A.Gone");
    assert!(
        at(&reads, "module A.Use")
            .edges
            .contains(&"exported A.Gone".to_owned())
    );
}

/// More modules than a walk shows: it says so, and shows the nearest.
#[test]
fn a_walk_that_ends_early_says_so() {
    const READERS: usize = 700;
    let mut files = BTreeMap::from([(PathBuf::from("/p/src/A/Base.fl"), BASE.to_owned())]);
    let mut top = String::from("module A.Use exposing (y)\n");
    for i in 0..READERS {
        let text =
            format!("module A.R{i} exposing (r{i})\nimport A.Base exposing (x)\nlet r{i} = x\n");
        files.insert(PathBuf::from(format!("/p/src/A/R{i}.fl")), text);
        writeln!(top, "import A.R{i} exposing (r{i})").expect("a string");
    }
    top += "let y = r0\n";
    files.insert(PathBuf::from("/p/src/A/Use.fl"), top);
    files.insert(PathBuf::from("/p/src/A/Other.fl"), OTHER.to_owned());
    let graph = checked(&Memory(files), &Saved::default());
    let base = dependencies(&graph, "A.Base").expect("a check");
    assert!(base.truncated);
    assert_eq!(base.read_by.len(), 2000);
    assert_eq!(base.read_by[0].id, "module A.Base");
    let small = dependencies(&graph, "A.Other").expect("a check");
    assert!(!small.truncated);
}
