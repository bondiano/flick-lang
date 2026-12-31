//! A module depends on the values of others that its text names, and on none
//! it does not.

use std::fs;
use std::panic::catch_unwind;

use super::line_edits::{modules, other};
use super::*;
use crate::parallel::parallel;
use crate::project::config;
use crate::source::Span;

/// The module all others read `read` and `T` of.
fn base(exports: &str, rest: &str) -> String {
    format!(
        "module A.Base exposing (T(..), read{exports})\n\ntype T = T Int\n\nread : Int -> Int\nlet read n = n\n{rest}"
    )
}

/// Each way to read a value: by a name, another name, a path, an open import
/// and a module between.
const READERS: [(&str, &str); 7] = [
    (
        "Named",
        "import A.Base exposing (read)\n\nuse : Int\nlet use = read 1\n",
    ),
    (
        "Renamed",
        "import A.Base as B\n\nuse : Int\nlet use = B.read 1\n",
    ),
    (
        "Path",
        "import A.Base\n\nuse : Int\nlet use = A.Base.read 1\n",
    ),
    (
        "Open",
        "import A.Base exposing (..)\n\nuse : T\nlet use = T (read 1)\n",
    ),
    (
        "Match",
        "import A.Base exposing (T(..), read)\n\nuse : T -> String\nlet use t =\n  match t with\n  | T n -> \"n = \\{read n}\"\n",
    ),
    ("Mid", "import A.Base exposing (read)\n"),
    (
        "Far",
        "import A.Mid exposing (..)\n\nuse : Int\nlet use = read 1\n",
    ),
];

fn project(base: String) -> Memory {
    let modules = READERS.iter().map(|(name, text)| {
        let exports = if *name == "Mid" { "read" } else { "use" };
        (
            format!("/p/src/A/{name}.fl").into(),
            format!("module A.{name} exposing ({exports})\n\n{text}"),
        )
    });
    Memory(modules.chain([("/p/src/A/Base.fl".into(), base)]).collect())
}

/// The readers that a run did not take from an earlier one.
fn checked(cache: &ModuleCache) -> Vec<String> {
    let kept = ["reused", "taken from the store"];
    (cache.reasons().into_iter())
        .filter(|(module, reason)| module != "A.Base" && !kept.contains(&reason.as_str()))
        .map(|(module, _)| module)
        .collect()
}

#[test]
fn only_the_values_a_module_names_have_it_checked_again() {
    const SPARE: &str = "\nspare : Int\nlet spare = 1\n";
    let all = ["Far", "Match", "Mid", "Named", "Open", "Path", "Renamed"];
    let steps: [(&str, String, &[&str]); 8] = [
        ("all are new", base("", ""), &all),
        ("a new value", base(", spare", SPARE), &[]),
        (
            "another type of it",
            base(", spare", &SPARE.replace("Int", "Float")),
            &[],
        ),
        (
            "a value before those read",
            base(", a", "\na : T -> T\nlet a t = t\n"),
            &[],
        ),
        (
            "a value some have a name of",
            base(", n", "\nn : Int\nlet n = 1\n"),
            &["Match"],
        ),
        (
            "another type of it",
            base(", n", "\nn : String\nlet n = \"\"\n"),
            &["Match"],
        ),
        (
            "another type of what is read",
            base("", "").replace("read : Int -> Int", "read : forall a. a -> a"),
            &all,
        ),
        (
            "a new type",
            base(", U", "\ntype U = Int\n").replace("read : Int -> Int", "read : forall a. a -> a"),
            // what a module between passes on is as it was
            &["Match", "Mid", "Named", "Open", "Path", "Renamed"],
        ),
    ];
    let mut memory = ModuleCache::default();
    memory.explain(true);
    let saved = Saved::default();
    for (what, base, expected) in steps {
        let host = project(base);
        let roots: Vec<PathBuf> = host.0.keys().cloned().collect();
        let found = |cache: Option<&mut ModuleCache>| {
            said_for(&host, &roots, Mode::Compile, cache, 0, |_| {})
        };
        let clean = found(None);
        assert!(clean.0.is_empty(), "{what}: {:?}", clean.0);
        let mut process = ModuleCache::of_process("one", &saved);
        process.explain(true);
        let expected: Vec<String> = expected.iter().map(|name| format!("A.{name}")).collect();
        for cache in [&mut memory, &mut process] {
            assert_eq!(found(Some(&mut *cache)), clean, "{what}");
            let mut checked = checked(cache);
            checked.sort();
            assert_eq!(checked, expected, "{what}: {:?}", cache.reasons());
        }
    }
}

/// A name that is wrong is told with those that are near it, which may be
/// any others.
#[test]
fn an_unknown_name_is_told_with_the_values_that_came() {
    let reader =
        "module A.Use exposing (use)\n\nimport A.Base\n\nuse : Int\nlet use = A.Base.raed 1\n";
    let mut cache = ModuleCache::default();
    for exports in ["", ", raeds", ""] {
        let more = if exports.is_empty() {
            ""
        } else {
            "\nraeds : Int\nlet raeds = 1\n"
        };
        let host = with_use(&base(exports, more), reader);
        let kept = said(&host, Mode::Analyze, Some(&mut cache));
        assert_eq!(kept, said(&host, Mode::Analyze, None), "{exports}");
        assert_eq!(kept.0.len(), 1, "{:?}", kept.0);
    }
}

/// A project of modules in memory, and the packages of the repository under
/// `/repository` as they are on disk.
struct Checkout(Memory);

/// Each after those it needs, which are then found without a lock.
const PACKAGES: [&str; 8] = [
    "std",
    "stream",
    "http",
    "js",
    "process",
    "rpc",
    "observability",
    "vm-host",
];

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

impl Host for Checkout {
    fn packages(&self) -> Option<&'static [&'static str]> {
        None
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        match path.strip_prefix("/repository") {
            Ok(path) => fs::read(repository().join(path)),
            Err(_) => self.0.read(path),
        }
    }

    fn display(&self, path: &Path) -> String {
        self.0.display(path)
    }

    fn std_override(&self) -> Option<PathBuf> {
        None
    }
}

/// Checks the project in `dir` once as it is and once with each module shown
/// only what it depends on, both with all packages from source. Returns the
/// diagnostics of its clean check.
fn needs_no_other(dir: &str, mode: Mode) -> Vec<String> {
    let files = modules(&format!("{dir}/src"), "/p/src");
    let roots: Vec<PathBuf> = files.keys().cloned().collect();
    let host = Checkout(Memory(files));
    let manifest = fs::read_to_string(repository().join(dir).join("flick.toml"));
    let found = |cache| {
        said_for(&host, &roots, mode, cache, 0, |project| {
            let manifest = manifest.as_ref().expect("a manifest");
            project.config = config::parse(manifest, project.config_file).expect("a project");
            let own = dir.strip_prefix("packages/");
            let others = (PACKAGES.iter()).filter(|name| own != Some(**name) && own != Some("std"));
            project.config.dependencies = others
                .map(|name| Dependency {
                    name: (*name).into(),
                    source: Source::Path(format!("../repository/packages/{name}")),
                    span: Span::new(project.config_file, 0, 0),
                })
                .collect();
        })
    };
    let clean = found(None);
    let mut cache = ModuleCache::default();
    cache.prunes = true;
    let pruned = found(Some(&mut cache));
    assert_eq!(pruned.0, clean.0, "{dir}");
    assert_eq!(pruned.1.len(), clean.1.len(), "{dir}");
    for (module, clean) in &clean.1 {
        let pruned = pruned.1.get(module);
        assert!(
            pruned == Some(clean),
            "{module} of {dir}: {}",
            other(&pruned, &Some(clean))
        );
    }
    clean.0
}

#[test]
fn an_example_needs_no_value_it_does_not_name() {
    let said = needs_no_other("examples/hom-repository", Mode::Compile);
    assert!(
        said.is_empty(),
        "nothing is lowered after an error: {said:?}"
    );
}

#[test]
#[ignore = "takes minutes; run it after a change to what a check reads"]
fn no_project_needs_a_value_it_does_not_name() {
    let trees = ["examples", "packages"].into_iter().flat_map(|parent| {
        let all = fs::read_dir(repository().join(parent)).expect("projects");
        all.map(move |entry| {
            let name = entry.expect("a project").file_name();
            format!("{parent}/{}", name.to_string_lossy())
        })
    });
    let trees: Vec<String> = trees
        .filter(|tree| {
            let dir = repository().join(tree);
            dir.join("src").is_dir() && dir.join("flick.toml").is_file()
        })
        .collect();
    let all: Vec<usize> = (0..trees.len()).collect();
    let same = parallel(&all, |n| {
        let same = |mode| catch_unwind(|| needs_no_other(&trees[n], mode)).is_ok();
        same(Mode::Compile) && same(Mode::Analyze)
    });
    let other: Vec<&String> = (trees.iter().zip(same))
        .filter_map(|(tree, same)| (!same).then_some(tree))
        .collect();
    assert!(other.is_empty(), "{other:?} differ");
}
