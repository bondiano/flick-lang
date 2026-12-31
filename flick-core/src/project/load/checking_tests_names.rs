//! A module depends on the values of others that its text names, and on none
//! it does not.

use std::fs;
use std::panic::catch_unwind;
use std::sync::atomic::{AtomicBool, Ordering};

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

/// The compiler asks for some values by names that the text does not have.
#[test]
fn a_value_that_the_compiler_looks_for_has_a_module_checked_again() {
    const TYPE: &str = "import Codec\n\ntype alias UserName = { name : String }\n  deriving Schema\n";
    const EMPTY: &str = "spare : Int\nlet spare = 1\n";
    let cases = [
        (
            "import A.Base exposing (UserName)\nimport HttpApi.Derive\n\nuse : PureCodec Json UserName\nlet use = (HttpApi.Derive.wire_codec : PureCodec Json UserName)\n",
            TYPE,
            "user_name : PureCodec Json UserName\nlet user_name = Codec.json UserName.schema\n",
        ),
        (
            "import A.Base as Option\n\nuse : Option Int -> Int\nlet use o =\n  match o with\n  | Some x -> x\n  | None -> 0\n",
            EMPTY,
            "with_default : Int -> Option Int -> Int\nlet with_default d _ = d\n",
        ),
        (
            "import A.Base exposing (..)\n\nonce : (Int -> Int) -> Int\nlet once f = f spare\n\nuse : Int\nlet use = once (fun x -> x)\n",
            EMPTY,
            "identity : Int -> Int\nlet identity n = n + 1\n",
        ),
    ];
    let found = |host: &Checkout, cache: Option<&mut ModuleCache>| {
        let roots = ["Base", "Use"].map(|name| format!("/p/src/A/{name}.fl").into());
        let all = said_for(host, &roots, Mode::Compile, cache, 0, |project| {
            let at = Span::new(project.config_file, 0, 0);
            project.config.dependencies = (["std", "stream", "http"].into_iter())
                .map(|name| Dependency {
                    name: name.into(),
                    source: Source::Path(format!("../repository/packages/{name}")),
                    span: at,
                })
                .collect();
        });
        (all.0, all.1.get("A.Use").and_then(|(_, ir)| ir.clone()))
    };
    for (reader, base, value) in cases {
        let hosts = ["", value].map(|value| {
            Checkout(with_use(
                &format!("module A.Base exposing (..)\n\n{base}\n{value}"),
                &format!("module A.Use exposing (use)\n\n{reader}"),
            ))
        });
        let [without, with] = hosts.each_ref().map(|host| found(host, None));
        assert!(without != with, "{value} changes nothing: {:?}", with.0);
        let mut cache = ModuleCache::default();
        for (host, clean) in [(0, &without), (1, &with), (0, &without)] {
            let kept = found(&hosts[host], Some(&mut cache));
            assert!(kept == *clean, "{value}: {:?}, not {:?}", kept.0, clean.0);
        }
    }
}

/// The type of a value decides which modules a check knows, and those say how
/// a value they declare is called wherever it is passed on.
#[test]
fn the_modules_that_unnamed_values_mention_are_read() {
    const FAR: &str = "module A.Far exposing (T, make, twice)\n\ntype T = T Int\n\nmake : Int -> T\nlet make n = T n\n\ntwice : ~(Eff r e Int)^c ->{r; e} Int\nlet twice job = await job + await job\n";
    const USE: &str = "module A.Use exposing (use)\n\nimport A.Mid exposing (twice)\n\nask : Int ->{IO} Int\nlet ask n = n\n\nuse : Int ->{IO} Int\nlet use n = twice (ask n)\n";
    let hosts = ["Int\nlet spare = 1", "A.Far.T\nlet spare = A.Far.make 1"].map(|spare| {
        let mid = format!(
            "module A.Mid exposing (spare, twice)\n\nimport A.Far exposing (twice)\n\nspare : {spare}\n"
        );
        let files = [("Far", FAR), ("Mid", &mid), ("Use", USE)];
        let files = files.map(|(name, text)| (format!("/p/src/A/{name}.fl").into(), text.into()));
        Memory(BTreeMap::from(files))
    });
    let clean = hosts.each_ref().map(|host| said(host, Mode::Compile, None));
    let mut cache = ModuleCache::default();
    for n in [0, 1, 0, 1] {
        let kept = said(&hosts[n], Mode::Compile, Some(&mut cache));
        assert!(kept == clean[n], "{n}: {:?}, not {:?}", kept.0, clean[n].0);
    }
    assert!(clean[1].0.is_empty(), "{:?}", clean[1].0);
    assert!(clean[0].0.is_empty(), "{:?}", clean[0].0);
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

/// The files of a step under `/p/src/A`, what is wrong with it, and which
/// module the `read` that `A.Use` calls is of.
type Origin = (
    &'static [(&'static str, &'static str)],
    &'static [&'static str],
    Option<&'static str>,
);

/// What `read` of `A.Use` stands for may change without a change of `A.Use`.
#[test]
#[allow(clippy::too_many_lines)]
fn a_name_follows_what_it_stands_for() {
    const ONE: &str = "module A.One exposing (read)\n\nread : Int -> Int\nlet read n = n\n";
    const TWO: &str = "module A.Two exposing (read)\n\nread : Int -> Int\nlet read n = n\n";
    const NONE: &str = "module A.Two exposing (other)\n\nother : Int -> Int\nlet other n = n\n";
    const DOCS: &str =
        "module A.One exposing (read)\n\n/// As it is.\nread : Int -> Int\nlet read n = n\n";
    const EFFECT: &str = "module A.One exposing (read)\n\nread : Int ->{IO} Int\nlet read n = n\n";
    const HIDDEN: &str = "module A.One exposing (go)\n\ngo : Int -> Int\nlet go n = read n\n\nread : Int -> Int\nlet read n = n\n";
    const MID_ONE: &str = "module A.Mid exposing (read)\n\nimport A.One exposing (read)\n";
    const MID_TWO: &str = "module A.Mid exposing (read)\n\nimport A.Two exposing (read)\n";
    const USE: &str = "module A.Use exposing (use)\n\nimport A.One exposing (..)\nimport A.Two exposing (..)\n\nuse : Int -> Int\nlet use n = read n\n";
    const USE_MID: &str = "module A.Use exposing (use)\n\nimport A.Mid exposing (read)\n\nuse : Int -> Int\nlet use n = read n\n";
    let steps: [Origin; 12] = [
        (
            &[("One", ONE), ("Two", NONE), ("Use", USE)],
            &[],
            Some("A.One"),
        ),
        // a second one of the name, and none again
        (
            &[("One", ONE), ("Two", TWO), ("Use", USE)],
            &["FLICK-R010"],
            None,
        ),
        (
            &[("One", ONE), ("Two", NONE), ("Use", USE)],
            &[],
            Some("A.One"),
        ),
        // the other one alone
        (
            &[("One", HIDDEN), ("Two", TWO), ("Use", USE)],
            &[],
            Some("A.Two"),
        ),
        (
            &[("One", ONE), ("Two", NONE), ("Use", USE)],
            &[],
            Some("A.One"),
        ),
        (
            &[("One", DOCS), ("Two", NONE), ("Use", USE)],
            &[],
            Some("A.One"),
        ),
        (
            &[("One", EFFECT), ("Two", NONE), ("Use", USE)],
            &["FLICK-E001"],
            None,
        ),
        // the module is not there, and comes
        (&[("One", ONE), ("Use", USE)], &["FLICK-R003"], None),
        (
            &[("One", ONE), ("Two", NONE), ("Use", USE)],
            &[],
            Some("A.One"),
        ),
        // through a module between, whose interface looks the same
        (
            &[
                ("One", ONE),
                ("Two", TWO),
                ("Mid", MID_ONE),
                ("Use", USE_MID),
            ],
            &[],
            Some("A.One"),
        ),
        (
            &[
                ("One", ONE),
                ("Two", TWO),
                ("Mid", MID_TWO),
                ("Use", USE_MID),
            ],
            &[],
            Some("A.Two"),
        ),
        (
            &[
                ("One", ONE),
                ("Two", TWO),
                ("Mid", MID_ONE),
                ("Use", USE_MID),
            ],
            &[],
            Some("A.One"),
        ),
    ];
    let mut memory = ModuleCache::default();
    let saved = Saved::default();
    for (n, (files, wrong, owner)) in steps.into_iter().enumerate() {
        let files = files.iter();
        let host = Memory(
            files
                .map(|(name, text)| (format!("/p/src/A/{name}.fl").into(), (*text).to_owned()))
                .collect(),
        );
        let roots: Vec<PathBuf> = host.0.keys().cloned().collect();
        let mut process = ModuleCache::of_process("one", &saved);
        for cache in [None, Some(&mut memory), Some(&mut process)] {
            let found = said_for(&host, &roots, Mode::Compile, cache, 0, |_| {});
            let codes: Vec<&str> = (found.0.iter())
                .filter_map(|said| said.split(' ').next())
                .filter(|code| *code != "FLICK-R012")
                .collect();
            assert_eq!(codes, wrong, "step {n}: {:?}", found.0);
            let ir = found.1.get("A.Use").and_then(|(_, ir)| ir.as_ref());
            let calls = ir.filter(|_| wrong.is_empty()).and_then(|ir| {
                let ir = format!("{ir:?}");
                (["A.One", "A.Two"].into_iter())
                    .find(|owner| ir.contains(&format!("module: \"{owner}\", name: \"read\"")))
            });
            assert_eq!(calls, owner, "step {n}: {ir:?}");
            let clean = said_for(&host, &roots, Mode::Compile, None, 0, |_| {});
            assert_eq!(found, clean, "step {n}");
        }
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

/// A run nobody waits for ends at the next module, and the one after it
/// checks only what that one did not.
#[test]
fn a_run_that_stops_leaves_what_it_checked() {
    let host = project(base("", ""));
    let roots: Vec<PathBuf> = host.0.keys().cloned().collect();
    let found =
        |cache: Option<&mut ModuleCache>| said_for(&host, &roots, Mode::Analyze, cache, 0, |_| {});
    let clean = found(None);
    let mut cache = ModuleCache::default();
    cache.explain(true);
    let stop = Arc::new(AtomicBool::new(true));
    cache.stop_by(Some(Arc::clone(&stop)));
    assert!(
        found(Some(&mut cache)).1.is_empty(),
        "stopped before it began"
    );
    assert!(cache.cached_paths().0.is_empty());

    stop.store(false, Ordering::Relaxed);
    cache.stops_at = Some("/p/src/A/Far.fl".into());
    assert!(
        found(Some(&mut cache)).1.is_empty(),
        "stopped at the last one"
    );
    assert!(stop.load(Ordering::Relaxed));

    cache.stop_by(None);
    cache.stops_at = None;
    assert_eq!(found(Some(&mut cache)), clean);
    assert_eq!(checked(&cache), ["A.Far"], "{:?}", cache.reasons());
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
    cache.shown = Shown::Named;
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
