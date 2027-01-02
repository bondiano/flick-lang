//! Edits after which a kept answer once stood although a run without a cache
//! gives another one.

use super::line_edits::modules;
use super::*;
use crate::project::TargetOverride;
use crate::source::Span;

/// The files of a project, by their paths under `/p/src`; one that starts
/// with `/` stands elsewhere.
type Files = &'static [(&'static str, &'static str)];

struct Step {
    mode: Mode,
    files: Files,
    /// Whether the project depends on `std`, and whether with its prelude.
    std: Option<bool>,
    /// The module whose private names each REPL module sees.
    focus: &'static [(&'static str, &'static str)],
}

const fn step(mode: Mode, files: Files) -> Step {
    Step {
        mode,
        files,
        std: None,
        focus: &[],
    }
}

/// Files whose `std` is the one among them, if the project depends on any.
struct Disk {
    files: Memory,
    std: bool,
}

impl Host for Disk {
    fn packages(&self) -> Option<&'static [&'static str]> {
        if self.std {
            None
        } else {
            Some(IMPLICIT_PACKAGES)
        }
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.files.read(path)
    }

    fn display(&self, path: &Path) -> String {
        self.files.display(path)
    }

    fn std_override(&self) -> Option<PathBuf> {
        if self.std {
            None
        } else {
            self.files.std_override()
        }
    }
}

fn found(step: &Step, cache: Option<&mut ModuleCache>, shift: usize) -> Said {
    let at = |path: &str| Path::new("/p/src").join(path);
    let files = step.files.iter();
    let files = Memory(
        files
            .map(|(path, text)| (at(path), (*text).to_owned()))
            .collect(),
    );
    let roots: Vec<PathBuf> = (files.0.keys())
        .filter(|path| path.starts_with("/p"))
        .cloned()
        .collect();
    let host = Disk {
        files,
        std: step.std.is_some(),
    };
    let mut sources = SourceMap::default();
    for n in 0..shift {
        sources.add(format!("/elsewhere/{n}.fl"), "");
    }
    let mut project = library(&mut sources);
    if let Some(prelude) = step.std {
        project.config.dependencies.push(Dependency {
            name: "std".into(),
            source: Source::Path("../std".into()),
            span: Span::new(project.config_file, 0, 0),
        });
        project.config.std_prelude = prelude;
    }
    let target = TargetOverride {
        repl_private_access: (step.focus.iter())
            .map(|(phrase, module)| ((*phrase).to_owned(), (*module).to_owned()))
            .collect(),
        ..Default::default()
    };
    let output = super::super::run_in(
        &host,
        &mut sources,
        Some(&project),
        &roots,
        step.mode,
        cache,
        None,
        Some(&target),
    );
    said_of(output, &sources, step.mode)
}

/// Runs `steps` over one cache in memory, and each as a process that takes
/// what those before it saved: both say what a clean run says. Returns the
/// diagnostics of the clean runs.
fn as_clean_runs(steps: &[Step]) -> Vec<Vec<String>> {
    let mut cache = ModuleCache::default();
    let saved = Saved::default();
    (steps.iter().enumerate())
        .map(|(n, step)| {
            let clean = found(step, None, 0);
            assert_eq!(
                found(step, Some(&mut cache), 0),
                clean,
                "step {n} in memory"
            );
            if step.mode != Mode::Analyze {
                let mut process = ModuleCache::of_process("one", &saved);
                let apart = found(step, Some(&mut process), n);
                assert_eq!(apart, found(step, None, n), "step {n} as a process");
            }
            clean.0
        })
        .collect()
}

#[test]
fn a_separate_source_below_a_shadowed_module_keeps_its_path() {
    const FILES: Files = &[
        (
            "Scope.fl",
            "module Scope exposing (x)\n\nx : Int\nlet x = 1\n",
        ),
        (
            "Scope/Child.fl",
            "module Scope.Child exposing (y)\n\ny : Int\nlet y = 2\n",
        ),
        (
            "Use.fl",
            "module Use exposing (z)\n\nimport Scope.Child as Child\n\nz : Int\nlet z = Child.y\n",
        ),
    ];
    for mode in [Mode::Analyze, Mode::Check, Mode::Compile] {
        let said = as_clean_runs(&[step(mode, FILES), step(mode, FILES)]);
        assert!(said.iter().all(Vec::is_empty), "{said:?}");
    }
}

#[test]
fn an_own_module_that_takes_an_official_path_reaches_its_importers() {
    const USE: &str =
        "module A.Use exposing (y)\n\nimport Extra\n\ny : Int\nlet y = Extra.twice 2\n";
    const STD: [(&str, &str); 3] = [
        (
            "/std/flick.toml",
            "schema-version = 1\n[package]\nname = \"std\"\nversion = \"0.3.0\"\n[project]\nkind = \"lib\"\n",
        ),
        (
            "/std/src/Std/Prelude.fl",
            "module Std.Prelude exposing (greeting)\n\ngreeting : String\nlet greeting = \"hi\"\n",
        ),
        (
            "/std/src/Extra.fl",
            "module Extra exposing (twice)\n\ntwice : Int -> Int\nlet twice n = n * 2\n",
        ),
    ];
    const BEFORE: Files = &[STD[0], STD[1], STD[2], ("A/Use.fl", USE)];
    const AFTER: Files = &[
        STD[0],
        STD[1],
        STD[2],
        ("A/Use.fl", USE),
        (
            "Extra.fl",
            "module Extra exposing (twice)\n\ntwice : String -> Int\nlet twice _ = 0\n",
        ),
    ];
    // a module built into the compiler, whose own namesake has another type
    const TIMES: &str = "module A.Use exposing (y)\n\nimport Duration\n\ny : Duration.Duration\nlet y = Duration.infinity\n";
    const BUILT_IN: Files = &[STD[0], STD[1], STD[2], ("A/Use.fl", TIMES)];
    const OWN: Files = &[
        STD[0],
        STD[1],
        STD[2],
        ("A/Use.fl", TIMES),
        (
            "Duration.fl",
            "module Duration exposing (infinity)\n\ninfinity : Int\nlet infinity = 0\n",
        ),
    ];
    for mode in [Mode::Analyze, Mode::Check, Mode::Compile] {
        for files in [[BEFORE, AFTER, BEFORE], [BUILT_IN, OWN, BUILT_IN]] {
            let steps = files.map(|files| Step {
                std: Some(false),
                ..step(mode, files)
            });
            let said = as_clean_runs(&steps);
            assert!(said[0].is_empty() && said[2].is_empty(), "{said:?}");
            assert!(!said[1].is_empty(), "the own module is not used");
        }
    }
}

#[test]
fn what_only_lowering_finds_is_said_by_every_build_and_no_check() {
    const KINDS: &str = "module A.Kinds exposing (G(..), y)\nimport A.Zero\ntype ElemOrSelf : Type -> Type\ntype let ElemOrSelf t =\n  match t with\n  | List a -> a\n  | other -> other\ntype G t =\n  | G (ElemOrSelf a) : G (List a)\ny : Int\nlet y = A.Zero.x\n";
    const ZERO: (&str, &str) = (
        "A/Zero.fl",
        "module A.Zero exposing (x)\nx : Int\nlet x = 1\n",
    );
    const BROKEN: Files = &[
        ZERO,
        ("A/Kinds.fl", KINDS),
        (
            "A/Other.fl",
            "module A.Other exposing (z)\nz : Int\nlet z = \"one\"\n",
        ),
    ];
    const FIXED: Files = &[
        ZERO,
        ("A/Kinds.fl", KINDS),
        (
            "A/Other.fl",
            "module A.Other exposing (z)\nz : Int\nlet z = 1\n",
        ),
    ];
    let steps = [
        step(Mode::Compile, BROKEN),
        step(Mode::Compile, FIXED),
        step(Mode::Check, FIXED),
        step(Mode::Compile, FIXED),
    ];
    let said = as_clean_runs(&steps);
    let refused = |said: &[String]| said.iter().any(|d| d.starts_with("FLICK-P012"));
    assert!(!said[0].is_empty(), "the other module has an error");
    assert!(refused(&said[1]) && refused(&said[3]), "{said:?}");
    assert!(said[2].is_empty(), "{said:?}");
}

#[test]
fn a_changed_prelude_reaches_every_module() {
    const FILES: Files = &[
        (
            "/std/flick.toml",
            "schema-version = 1\n[package]\nname = \"std\"\nversion = \"0.3.0\"\n[project]\nkind = \"lib\"\n",
        ),
        (
            "/std/src/Std/Prelude.fl",
            "module Std.Prelude exposing (greeting)\n\ngreeting : String\nlet greeting = \"hi\"\n",
        ),
        (
            "A/Use.fl",
            "module A.Use exposing (y)\n\ny : String\nlet y = greeting\n",
        ),
        (
            "A/Written.fl",
            "module A.Written exposing (z)\n\nimport Std.Prelude\n\nz : String\nlet z = Std.Prelude.greeting\n",
        ),
    ];
    for mode in [Mode::Analyze, Mode::Check, Mode::Compile] {
        let steps = [false, true, false, true].map(|prelude| Step {
            std: Some(prelude),
            ..step(mode, FILES)
        });
        let said = as_clean_runs(&steps);
        assert_eq!(
            clean(&said),
            [false, true, false, true],
            "only the prelude has the name: {said:?}"
        );
    }
}

#[test]
fn an_arrow_that_is_called_otherwise_is_another_interface() {
    const USE: (&str, &str) = (
        "A/Use.fl",
        "module A.Use exposing (y)\nimport A.Base\ny : Int -> Int\nlet y n = A.Base.inc n\n",
    );
    const PURE: Files = &[
        (
            "A/Base.fl",
            "module A.Base exposing (inc)\ntype alias Step r = Int ->{r} Int\ninc : Int -> Int\nlet inc n = n + 1\n",
        ),
        USE,
    ];
    const RUNTIME: Files = &[
        (
            "A/Base.fl",
            "module A.Base exposing (inc)\ntype alias Step r = Int ->{r} Int\ninc : Step {}\nlet inc n = n + 1\n",
        ),
        USE,
    ];
    let step = |files| step(Mode::Compile, files);
    let said = as_clean_runs(&[step(PURE), step(RUNTIME), step(PURE)]);
    assert!(said.iter().all(Vec::is_empty), "{said:?}");
}

#[test]
fn a_reader_of_some_names_leaves_the_docs_of_the_others_as_they_are_now() {
    const C: (&str, &str) = ("A/C.fl", "module A.C exposing (c)\nc : Int\nlet c = 1\n");
    const B: (&str, &str) = (
        "A/Use.fl",
        "module A.Use exposing (y)\nimport A.Base\nimport A.D\ny : Int\nlet y = A.Base.f 1 + A.D.d\n",
    );
    const OLD: (&str, &str) = (
        "A/Base.fl",
        "module A.Base exposing (f, c)\nimport A.C exposing (c)\n/// The old words, which are longer.\nf : Int -> Int\nlet f n = n\n",
    );
    const NEW: (&str, &str) = (
        "A/Base.fl",
        "module A.Base exposing (f, c)\nimport A.C exposing (c)\n/// The new words.\nf : Int -> Int\nlet f n = n\n",
    );
    const D: (&str, &str) = ("A/D.fl", "module A.D exposing (d)\nd : Int\nlet d = 1\n");
    const E: (&str, &str) = (
        "A/D.fl",
        "module A.D exposing (d, e)\nd : Int\nlet d = 1\ne : Int\nlet e = 1\n",
    );
    const STEPS: [Files; 3] = [&[C, B, OLD, D], &[C, B, NEW, D], &[C, B, NEW, E]];
    for mode in [Mode::Analyze, Mode::Compile] {
        let said = as_clean_runs(&STEPS.map(|files| step(mode, files)));
        assert!(said.iter().all(Vec::is_empty), "{said:?}");
    }
}

/// Docs and places a module re-exports are those of the module that declares
/// them, also after an edit that leaves all else of it.
#[test]
fn a_re_export_follows_the_docs_and_the_place_of_its_name() {
    const USE: (&str, &str) = (
        "A/Use.fl",
        "module A.Use exposing (f)\nimport A.Base exposing (f)\n",
    );
    const OLD: Files = &[
        (
            "A/Base.fl",
            "module A.Base exposing (f)\n/// One.\nf : Int -> Int\nlet f n = n\n",
        ),
        USE,
    ];
    const NEW: Files = &[
        (
            "A/Base.fl",
            "module A.Base exposing (f)\n/// Two.\nf : Int -> Int\nlet f n = n\n",
        ),
        USE,
    ];
    const LOWER: Files = &[
        (
            "A/Base.fl",
            "module A.Base exposing (f)\n// more\n/// Two.\nf : Int -> Int\nlet f n = n\n",
        ),
        USE,
    ];
    for mode in [Mode::Analyze, Mode::Check, Mode::Compile] {
        as_clean_runs(&[OLD, NEW, LOWER].map(|files| step(mode, files)));
    }
}

#[test]
fn the_error_of_an_application_moves_with_it() {
    macro_rules! files {
        ($above:literal) => {
            &[
                ("A/Contracts.fl", "module A.Contracts exposing (Source)\ntype module Source =\n  required : Int\n"),
                ("A/Argument.fl", "module A.Argument exposing (other)\nother : Int\nlet other = 41\n"),
                ("A/Make.fl", "module A.Make(K : A.Contracts.Source) : PublicResult exposing (answer)\nanswer : Int\nlet answer = 42\n\ntype module PublicResult =\n  answer : Int\n"),
                ("A/Use.fl", concat!("module A.Use exposing (Names)\n", $above, "module Names = A.Make(A.Argument)\n")),
            ]
        };
    }
    const HIGH: Files = files!("");
    const LOW: Files = files!("// a comment\n");
    for mode in [Mode::Analyze, Mode::Check] {
        let said = as_clean_runs(&[step(mode, HIGH), step(mode, LOW)]);
        assert!(!said[0].is_empty() && said[0] != said[1], "{said:?}");
    }
}

/// The part of a module above an application is checked under the module's own
/// name, and its readers must not get that part for all of the module.
#[test]
fn a_module_that_applies_modules_in_its_middle_is_seen_whole() {
    macro_rules! files {
        ($seed:literal) => {
            &[
                ("A/Contracts.fl", "module A.Contracts exposing (Input, Output)\ntype module Input =\n  seed : Int\ntype module Output =\n  answer : Int\n"),
                ("A/Argument.fl", concat!("module A.Argument exposing (seed)\nseed : Int\nlet seed = ", $seed, "\n")),
                ("A/Factory.fl", "module A.Factory exposing (Make, MakeMore, answer)\noffset : Int\nlet offset = 1\nmodule Make(K : A.Contracts.Input) : A.Contracts.Output =\n  answer : Int\n  let answer = offset + K.seed\nmodule Example = Make(A.Argument)\nincrement : Int\nlet increment = Example.answer - 40\nmodule MakeMore(K : A.Contracts.Input) : A.Contracts.Output =\n  answer : Int\n  let answer = offset + increment + K.seed\nanswer : Int\nlet answer = Example.answer\n"),
                ("A/Instances.fl", "module A.Instances exposing (Chosen, More)\nmodule Chosen = A.Factory.Make(A.Argument)\nmodule More = A.Factory.MakeMore(A.Argument)\n"),
                ("A/Use.fl", "module A.Use exposing (all)\nimport A.Factory as Factory\nimport A.Instances.Chosen as Chosen\nimport A.Instances.More as More\nall : Int\nlet all = Factory.answer + Chosen.answer + More.answer\n"),
            ]
        };
    }
    const FILES: Files = files!("41");
    const EDITED: Files = files!("42");
    for mode in [Mode::Analyze, Mode::Check, Mode::Compile] {
        let said = as_clean_runs(&[FILES, EDITED, FILES].map(|files| step(mode, files)));
        assert_eq!(clean(&said), [true; 3], "{said:?}");
    }
}

#[test]
fn programs_of_applied_modules_are_said_as_by_a_clean_run() {
    let files = modules("flick-model/tests/modules", "/p/src");
    let roots: Vec<PathBuf> = files.keys().cloned().collect();
    let host = Memory(files);
    let found = |cache| said_for(&host, &roots, Mode::Compile, cache, 0, |_| {});
    let clean = found(None);
    assert!(clean.0.is_empty(), "{:?}", clean.0);
    assert_eq!(found(Some(&mut ModuleCache::default())), clean);
}

#[test]
fn a_focus_of_the_repl_is_an_input_of_its_phrases() {
    const FILES: Files = &[
        (
            "A/Base.fl",
            "module A.Base exposing (x)\nx : Int\nlet x = secret\nsecret : Int\nlet secret = 1\n",
        ),
        (
            "A/Use.fl",
            "module A.Use exposing (y)\nimport A.Base\ny : Int\nlet y = A.Base.secret\n",
        ),
    ];
    let steps = [&[][..], &[("A.Use", "A.Base")], &[]].map(|focus| Step {
        focus,
        ..step(Mode::Analyze, FILES)
    });
    let said = as_clean_runs(&steps);
    assert_eq!(clean(&said), [false, true, false], "{said:?}");
}

fn clean(said: &[Vec<String>]) -> Vec<bool> {
    said.iter().map(Vec::is_empty).collect()
}
