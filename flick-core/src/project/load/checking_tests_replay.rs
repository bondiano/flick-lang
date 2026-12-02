/// What a run in `mode` says that a person reads, an importer is checked
/// against and a build emits: the diagnostics with their places, and each
/// module's interface with the IR a compilation lowered it to.
type Said = (Vec<String>, BTreeMap<String, (Interface, Option<Arc<ir::Module>>)>);

fn said(host: &Memory, mode: Mode, cache: Option<&mut ModuleCache>) -> Said {
    said_in(host, mode, cache, 0, |_| {})
}

/// [`said`] as a process of its own says it: its first `shift` files are
/// others, so each module has another file than in another process, and
/// `edit` changes the project.
fn said_in(
    host: &Memory,
    mode: Mode,
    cache: Option<&mut ModuleCache>,
    shift: usize,
    edit: impl Fn(&mut Project),
) -> Said {
    let roots = [PathBuf::from("/p/src/A/Use.fl")];
    said_for(host, &roots, mode, cache, shift, edit)
}

fn said_for(
    host: &Memory,
    roots: &[PathBuf],
    mode: Mode,
    cache: Option<&mut ModuleCache>,
    shift: usize,
    edit: impl Fn(&mut Project),
) -> Said {
    let mut sources = SourceMap::default();
    for n in 0..shift {
        sources.add(format!("/elsewhere/{n}.fl"), "");
    }
    let mut project = library(&mut sources);
    edit(&mut project);
    let output = run(host, &mut sources, Some(&project), roots, mode, cache, None);
    let mut diagnostics: Vec<String> = output
        .diagnostics
        .iter()
        .map(|d| {
            let at = d
                .span
                .map(|s| format!("{}:{}-{}", sources.get(s.file).path, s.start, s.end));
            format!("{} {} {at:?}", d.code, d.message)
        })
        .collect();
    diagnostics.sort();
    // an editor's run with a cache keeps no IR, by design: its modules are
    // the ones it analyzed
    let modules = if mode == Mode::Analyze {
        (output.analyzed.into_iter())
            .map(|m| (m.name, (m.interface, None)))
            .collect()
    } else {
        (output.compilation.modules.into_iter())
            .map(|m| (m.name, (m.interface, Some(m.ir))))
            .collect()
    };
    (diagnostics, modules)
}

/// A session of edits over three modules, each step one edit after the step
/// before it: with one cache kept through all of them, every step says what
/// a run without a cache says of the same texts, for an editor, for a check
/// and for a build. So does each step as a process of its own that takes
/// what the processes before it saved, with its modules in other files; a
/// build after the checks takes only modules saved with their IR.
#[test]
fn a_cache_kept_through_a_session_of_edits_changes_nothing_a_run_says() {
    const BASE: &str = "module A.Base exposing (x)\nx : Float\nlet x = 1\n";
    const MID: &str = "module A.Mid exposing (twice)\nimport A.Base exposing (x)\ntwice : Float\nlet twice = x + x\n";
    const USE: &str =
        "module A.Use exposing (y)\nimport A.Mid exposing (twice)\ny : Float\nlet y = twice + 1\n";
    let renamed = "module A.Base exposing (z)\nz : Float\nlet z = 1\n";
    // what changes, the three texts, and whether they check
    let steps: [(&str, [&str; 3], bool); 13] = [
        ("the start", [BASE, MID, USE], true),
        (
            "a body, with the interface as it was",
            ["module A.Base exposing (x)\nx : Float\nlet x = 1 + 2\n", MID, USE],
            true,
        ),
        (
            "a comment",
            ["module A.Base exposing (x)\n// one\nx : Float\nlet x = 1 + 2\n", MID, USE],
            true,
        ),
        (
            "another type of an export",
            ["module A.Base exposing (x)\nx : String\nlet x = \"one\"\n", MID, USE],
            false,
        ),
        ("the type back", [BASE, MID, USE], true),
        (
            "a syntax error",
            ["module A.Base exposing (x)\nx : Float\nlet x = (1\n", MID, USE],
            false,
        ),
        ("the error fixed", [BASE, MID, USE], true),
        (
            "one more export that nothing uses",
            ["module A.Base exposing (x, w)\nx : Float\nlet x = 1\nw : Float\nlet w = 2\n", MID, USE],
            true,
        ),
        ("a renamed export", [renamed, MID, USE], false),
        (
            "its importer follows",
            [
                renamed,
                "module A.Mid exposing (twice)\nimport A.Base exposing (z)\ntwice : Float\nlet twice = z + z\n",
                USE,
            ],
            true,
        ),
        (
            "the module between changes the type it exports",
            [
                renamed,
                "module A.Mid exposing (twice)\nimport A.Base exposing (z)\ntwice : String\nlet twice = show z\n",
                USE,
            ],
            false,
        ),
        (
            "the last module imports nothing",
            [renamed, MID, "module A.Use exposing (y)\ny : Float\nlet y = 1\n"],
            true,
        ),
        ("the start again", [BASE, MID, USE], true),
    ];
    #[cfg(feature = "native-project")]
    let (saved, taken): (Saved, Arc<AtomicUsize>) = Default::default();
    for mode in [Mode::Analyze, Mode::Check, Mode::Compile] {
        let mut cache = ModuleCache::default();
        let mut compiled = 0;
        #[cfg(feature = "native-project")]
        let taken_before = stored_count(&taken);
        for (n, (what, [base, mid, last], checks)) in steps.into_iter().enumerate() {
            let host = Memory(BTreeMap::from([
                (PathBuf::from("/p/src/A/Base.fl"), base.to_owned()),
                (PathBuf::from("/p/src/A/Mid.fl"), mid.to_owned()),
                (PathBuf::from("/p/src/A/Use.fl"), last.to_owned()),
            ]));
            let warm = said(&host, mode, Some(&mut cache));
            let cold = said(&host, mode, None);
            assert_eq!(cold.0.is_empty(), checks, "{what}: {:?}", cold.0);
            assert_eq!(warm.0, cold.0, "{what}: the diagnostics");
            assert_eq!(warm.1, cold.1, "{what}: the interfaces and the IR");
            compiled += warm.1.values().filter(|(_, ir)| ir.is_some()).count();
            #[cfg(not(feature = "native-project"))]
            let _ = n;
            #[cfg(feature = "native-project")]
            {
                let shift = n % 3;
                let mut apart = ModuleCache::stored(memory_store("one", &saved, &taken));
                let apart = said_in(&host, mode, Some(&mut apart), shift, |_| {});
                let alone = said_in(&host, mode, None, shift, |_| {});
                assert_eq!(apart, alone, "{what}: a process of its own");
            }
        }
        // an editor's run saves and takes nothing; a check and a build take
        // the modules no step changed
        #[cfg(feature = "native-project")]
        assert_eq!(stored_count(&taken) > taken_before, mode != Mode::Analyze);
        // a compilation with a cache still gives every module it lowered
        assert_eq!(compiled > 0, mode == Mode::Compile);
    }
}

/// A build that reuses its modules gives them the IR the cache keeps, with
/// their exports and package as the run before finished them, not copies:
/// also beside a refined type, whose companion every other module's IR is
/// relocated to.
#[test]
fn reused_modules_share_their_finished_ir_with_the_cache() {
    const BASE: &str = "module A.Base exposing (Small, x)\nrefined type Small = Float where fun n -> n >= 0\nx : Float\nlet x = 1\n";
    const USE: &str = "module A.Use exposing (y)\nimport A.Base exposing (x)\ny : Float\nlet y = x + 1\n";
    let host = Memory(BTreeMap::from([
        (PathBuf::from("/p/src/A/Base.fl"), BASE.to_owned()),
        (PathBuf::from("/p/src/A/Use.fl"), USE.to_owned()),
    ]));
    let mut cache = ModuleCache::default();
    let first = said(&host, Mode::Compile, Some(&mut cache)).1;
    let second = said(&host, Mode::Compile, Some(&mut cache)).1;
    assert_eq!(second, said(&host, Mode::Compile, None).1);
    for name in ["A.Base", "A.Use"] {
        let ir = |said: &BTreeMap<String, (_, Option<_>)>| said[name].1.clone().expect("lowered");
        let (first, second): (Arc<ir::Module>, _) = (ir(&first), ir(&second));
        assert!(!first.exports.values.is_empty(), "{name}: the run filled its exports");
        assert!(Arc::ptr_eq(&first, &second), "{name}: one IR, not a copy");
    }
}

#[test]
fn the_module_cache_retains_only_loaded_paths_in_both_maps() {
    const USE_BASE: &str =
        "module A.Use exposing (y)\nimport A.Base exposing (x)\ny : Int\nlet y = x\n";
    const USE_RENAMED: &str =
        "module A.Use exposing (y)\nimport A.Next exposing (x)\ny : Int\nlet y = x\n";
    let modules = |files: &[(&str, &str)]| {
        Memory(
            files
                .iter()
                .map(|(name, text)| (PathBuf::from(format!("/p/src/A/{name}.fl")), (*text).into()))
                .collect(),
        )
    };
    let before = modules(&[
        ("Use", USE_BASE),
        ("Base", "module A.Base exposing (x)\nx : Int\nlet x = 1\n"),
        ("Extra", "module A.Extra exposing (z)\nz : Int\nlet z = 2\n"),
    ]);
    let after_rename = modules(&[
        ("Use", USE_RENAMED),
        ("Next", "module A.Next exposing (x)\n\nx : Int\nlet x = 1\n"),
    ]);
    let other = modules(&[(
        "Other",
        "module A.Other exposing (x)\nx : Int\nlet x = unknown\n",
    )]);
    let use_file = PathBuf::from("/p/src/A/Use.fl");
    let extra = PathBuf::from("/p/src/A/Extra.fl");
    let other_file = PathBuf::from("/p/src/A/Other.fl");
    let both_roots = [use_file.clone(), extra];
    let use_only = [use_file];
    let other_only = [other_file];
    let steps: [(_, &[_], &[_], _); 6] = [
        (&before, &both_roots, &["Base", "Extra", "Use"], true),
        (&before, &both_roots, &["Base", "Extra", "Use"], true),
        (&before, &use_only, &["Base", "Use"], true),
        (&after_rename, &use_only, &["Next", "Use"], true),
        (&other, &other_only, &["Other"], false),
        (&other, &[], &[], true),
    ];
    let mut cache = ModuleCache::default();
    for (host, roots, retained, valid) in steps {
        let warm = said_for(host, roots, Mode::Analyze, Some(&mut cache), 0, |_| {});
        let cold = said_for(host, roots, Mode::Analyze, None, 0, |_| {});
        assert_eq!(warm.0.is_empty(), valid, "{:?}", warm.0);
        assert_eq!(warm, cold, "cached diagnostics, interfaces and spans");
        let paths: Vec<_> = retained
            .iter()
            .map(|name| PathBuf::from(format!("/p/src/A/{name}.fl")))
            .collect();
        let expected = paths.iter().map(PathBuf::as_path).collect();
        let (checked, parsed) = cache.cached_paths();
        assert_eq!(checked, expected, "checked cache");
        assert_eq!(parsed, expected, "parse cache");
    }
}

fn effect_row_project(exported_error: &str, caller_error: &str, comment: &str) -> Memory {
    let caller = format!(
        "module A.Use exposing (run)\n\
         import A.Base exposing ({caller_error}, read)\n\
         run : Int ->{{; {caller_error}}} Int\n\
         let run x = read x\n"
    );
    let base = format!(
        "module A.Base exposing (Miss, Gone, read)\n\
         type error Miss = Miss\n\
         type error Gone = Gone\n\
         read : Int ->{{; {exported_error}}} Int\n\
         let read x = x\n{comment}"
    );
    Memory(BTreeMap::from([
        (PathBuf::from("/p/src/A/Base.fl"), base),
        (PathBuf::from("/p/src/A/Use.fl"), caller),
    ]))
}

/// T11: changing an error label in an exported arrow affects callers even
/// when the complete lowered provider (including source positions) is equal.
#[test]
fn effect_row_edit_rechecks_the_importer_with_identical_executable_ir() {
    use crate::iface::fingerprint;

    const COMMENT: &str = "// comment\n";

    let mut cache = ModuleCache::default();
    cache.explain(true);
    #[cfg(feature = "native-project")]
    let saved = Saved::default();
    let mut replay = |host: &Memory, base_reason: &str, use_reason: &str| {
        let clean = said(host, Mode::Compile, None);
        assert_eq!(
            said(host, Mode::Compile, Some(&mut cache)),
            clean,
            "in-memory replay"
        );
        assert_eq!(
            cache.reasons(),
            [
                ("A.Base".into(), base_reason.into()),
                ("A.Use".into(), use_reason.into())
            ]
        );
        #[cfg(feature = "native-project")]
        {
            let taken = Arc::default();
            let mut store = ModuleCache::stored(memory_store("T11", &saved, &taken));
            assert_eq!(
                said(host, Mode::Compile, Some(&mut store)),
                clean,
                "stored replay"
            );
            let hits = usize::from(base_reason == "reused") + usize::from(use_reason == "reused");
            assert_eq!(
                stored_count(&taken),
                hits,
                "modules restored in a fresh run"
            );
        }
        clean
    };
    let initial = effect_row_project("Miss", "Miss", "");
    let commented = effect_row_project("Miss", "Miss", COMMENT);
    let changed = effect_row_project("Gone", "Miss", COMMENT);
    let original = replay(&initial, "no earlier entry", "no earlier entry");
    assert!(original.0.is_empty(), "{:?}", original.0);
    assert_eq!(replay(&initial, "reused", "reused"), original);
    assert_eq!(replay(&commented, "source", "reused"), original);

    let (rejected, _) = replay(&changed, "source", "import A.Base ← source");
    assert_eq!(rejected.len(), 1, "{rejected:?}");
    assert!(
        rejected[0].starts_with("FLICK-E002 ") && rejected[0].contains("Use.fl:"),
        "{rejected:?}"
    );

    // Updating the caller to accept Gone lets the edited project lower, with
    // both files in the same positions as in the original build.
    let (diagnostics, edited) = replay(
        &effect_row_project("Gone", "Gone", COMMENT),
        "reused",
        "source",
    );
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let (before, before_ir) = &original.1["A.Base"];
    let (after, after_ir) = &edited["A.Base"];
    assert_ne!(
        fingerprint(before).expect("valid original interface"),
        fingerprint(after).expect("valid edited interface"),
    );
    for (interface, error) in [(before, "Miss"), (after, "Gone")] {
        let export = interface
            .find(Namespace::Value, "read")
            .expect("checked read export");
        let Some(types::Type::Fun {
            effects: Some(effects),
            ..
        }) = &export.scheme
        else {
            panic!("expected an effectful read signature: {:?}", export.scheme)
        };
        let entry = (
            types::Elem::named(format!("A.Base.{error}")),
            types::Type::con("A.Base", error),
        );
        assert_eq!(
            effects.errors,
            types::Type::Row(types::Row::closed(vec![entry]))
        );
    }

    let before_ir = before_ir.as_ref().expect("lowered read provider");
    let ty = before_ir
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ir::ItemKind::Value { name, ty, .. } if name == "read" => ty.as_ref(),
            _ => None,
        })
        .expect("read has an executable type");
    let mut types = ir::TypeInterner::new();
    let int = types.named("Prelude", "Int", vec![]);
    assert_eq!(*ty, types.fun(int.clone(), ir::Stage::Runtime, int));
    assert_eq!(
        before_ir,
        after_ir.as_ref().expect("lowered edited provider"),
        "effect labels erase at the IR boundary"
    );
}
