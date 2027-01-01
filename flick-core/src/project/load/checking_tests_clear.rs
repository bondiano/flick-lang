//! Checks for a selected target that ask of each module alone whether it
//! leads to something its environment lacks.

use super::*;
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::project::{CachedModule, Compilation, PackageCache, ResolvedEnvironment};
use crate::source::Span;

const PATHS: [&str; 3] = ["/p/src/A/Base.fl", "/p/src/A/Use.fl", "/p/src/A/Other.fl"];
const BASE: &str = "module A.Base exposing (x)\nx : Float\nlet x = 1\n";
const OTHER: &str = "module A.Other exposing (o)\no : Float\nlet o = 2\n";

/// A host whose backend also checks a program when `whole`, and says how
/// many modules it was given.
struct Selected {
    files: Memory,
    whole: bool,
}

impl Selected {
    fn of(texts: [&str; 3]) -> Self {
        let files = PATHS.iter().zip(texts);
        Self {
            files: Memory(
                (files.map(|(path, text)| (path.into(), text.to_owned())))
                    .collect::<BTreeMap<_, _>>(),
            ),
            whole: false,
        }
    }
}

impl Host for Selected {
    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.files.read(path)
    }

    fn display(&self, path: &Path) -> String {
        self.files.display(path)
    }

    fn check_target(
        &self,
        _: &Project,
        compilation: &Compilation,
        _: &mut SourceMap,
        _: &ResolvedEnvironment,
        _: bool,
    ) -> Vec<Diagnostic> {
        let given = compilation.modules.len();
        let said = Diagnostic::new(codes::P012, Severity::Error, format!("{given} modules"));
        (self.whole.then_some(said)).into_iter().collect()
    }

    fn checks_programs(&self, _: &str) -> bool {
        self.whole
    }
}

const LIB: [(&str, &str); 4] = [
    (
        "/lib/flick.toml",
        "schema-version = 1\n[project]\nkind = \"lib\"\n",
    ),
    (
        "/lib/src/Lib/Os.fl",
        "@when \"go\"\nmodule Lib.Os exposing (name)\nname : Int -> Int\nlet name n = n\n",
    ),
    (
        "/lib/src/Lib/Db.fl",
        "module Lib.Db exposing (run)\nimport Lib.Os\nrun : Int -> Int\nlet run n = Lib.Os.name n\n",
    ),
    (
        "/lib/src/Lib/Plain.fl",
        "module Lib.Plain exposing (run)\nrun : Int -> Int\nlet run n = n\n",
    ),
];

/// What a check for the target JS says, with the modules it compiled, and how
/// often it read the code of one from the store.
fn told(host: &Selected, saved: Option<&Saved>) -> (Said, u64) {
    let mut cache = saved.map(|saved| ModuleCache::of_process("one", saved));
    let roots = PATHS.map(PathBuf::from);
    let select = |project: &mut Project| project.config.build.target = Some("js".into());
    let said = said_for(host, &roots, Mode::Check, cache.as_mut(), 0, select);
    let report = cache.as_ref().and_then(ModuleCache::report);
    let read = (report.iter().flat_map(|report| &report.queries))
        .filter(|count| count.query == "lowered")
        .map(|count| count.loaded)
        .sum();
    (said, read)
}

#[test]
fn modules_that_lead_to_nothing_missing_are_checked_without_their_code() {
    let saved = Saved::default();
    let host = Selected::of([BASE, USE, OTHER]);
    let (clean, _) = told(&host, None);
    assert_eq!((&clean.0, clean.1.len()), (&Vec::new(), 3));
    assert_eq!(
        told(&host, Some(&saved)),
        ((Vec::new(), BTreeMap::new()), 0)
    );

    let edited = Selected::of([&BASE.replace("= 1", "= 3"), USE, OTHER]);
    assert_eq!(
        told(&edited, Some(&saved)),
        ((Vec::new(), BTreeMap::new()), 0)
    );
}

/// What a module may lead to through another one is found in that one, so a
/// single module that is not clear takes the walk over the program.
#[test]
fn an_edit_that_leads_to_what_is_missing_is_told_as_by_a_clean_run() {
    let saved = Saved::default();
    told(&Selected::of([BASE, USE, OTHER]), Some(&saved));
    let go = format!("@when \"go\"\n{BASE}");
    for texts in [[go.as_str(), USE, OTHER], [BASE, USE, OTHER]] {
        let host = Selected::of(texts);
        let clean = told(&host, None).0.0;
        assert_eq!(clean.is_empty(), texts[0] == BASE, "{clean:?}");
        for time in ["the first time", "again"] {
            assert_eq!(told(&host, Some(&saved)).0.0, clean, "{time}");
        }
    }
}

#[test]
fn names_for_the_host_are_compared_among_modules_that_stand() {
    let base = "module A.Base exposing (x, f)\nx : Float\nlet x = 1\n\n\
                @export \"same\"\nf : Int -> Int\nlet f n = n\n";
    let other = base.replace("A.Base", "A.Other");
    let saved = Saved::default();
    told(&Selected::of([base, USE, OTHER]), Some(&saved));
    let host = Selected::of([base, USE, &other]);
    let clean = told(&host, None).0.0;
    assert!(clean[0].starts_with("FLICK-P012"), "{clean:?}");
    for _ in 0..2 {
        assert_eq!(told(&host, Some(&saved)).0.0, clean);
    }
}

#[test]
fn a_backend_that_checks_programs_gets_all_modules() {
    let saved = Saved::default();
    let mut host = Selected::of([BASE, USE, OTHER]);
    told(&host, Some(&saved));
    host.whole = true;
    for _ in 0..2 {
        let ((said, _), _) = told(&host, Some(&saved));
        assert_eq!(said, ["FLICK-P012 3 modules None"]);
    }
}

/// The modules of a saved package are asked about too, each once for its
/// environment.
#[test]
fn a_saved_package_is_clear_where_all_it_uses_is_there() {
    let run_for = |target: &str,
                   module: &str,
                   saved: Option<&BTreeMap<String, Vec<CachedModule>>>| {
        let root = format!(
            "module App.Root exposing (two)\nimport {module}\ntwo : Int\nlet two = {module}.run 2\n"
        );
        let root = [("/p/src/App/Root.fl", root.as_str())];
        let files = (LIB.iter().chain(&root)).map(|(path, text)| (path.into(), (*text).to_owned()));
        let host = Selected {
            files: Memory(files.collect::<BTreeMap<_, _>>()),
            whole: false,
        };
        let mut sources = SourceMap::default();
        let mut project = library(&mut sources);
        project.config.build.target = Some(target.into());
        project.config.dependencies.push(Dependency {
            name: "lib".into(),
            source: Source::Path("../lib".into()),
            span: Span::new(project.config_file, 0, 0),
        });
        let packages = PackageCache {
            salt: "one",
            identity: &|_, _, _| Some("the library".to_owned()),
            saved: &|key| saved?.get(key).cloned(),
        };
        let mut cache = ModuleCache::default();
        let roots = [PathBuf::from("/p/src/App/Root.fl")];
        let output = run(
            &host,
            &mut sources,
            Some(&project),
            &roots,
            Mode::Check,
            saved.is_some().then_some(&mut cache),
            Some(&packages),
        );
        let fresh: BTreeMap<_, _> = (output.fresh.iter())
            .map(|fresh| (fresh.key.clone(), fresh.modules.clone()))
            .collect();
        (said_of(output, &sources, Mode::Check), fresh)
    };
    let (_, mut saved) = run_for("go", "Lib.Db", None);
    for (key, modules) in run_for("go", "Lib.Plain", None).1 {
        saved.entry(key).or_default().extend(modules);
    }
    assert_eq!(saved.values().flatten().count(), 3);

    for (target, module) in [("go", "Lib.Db"), ("js", "Lib.Plain")] {
        let (said, _) = run_for(target, module, Some(&saved));
        assert_eq!(said, (Vec::new(), BTreeMap::new()), "{target} {module}");
    }
    let clean = run_for("js", "Lib.Db", None).0.0;
    assert!(clean[0].starts_with("FLICK-P064"), "{clean:?}");
    assert_eq!(run_for("js", "Lib.Db", Some(&saved)).0.0, clean);
}
