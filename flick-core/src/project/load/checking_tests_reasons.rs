/// The three modules of a step, as `/p/src/A/{Base,Mid,Use}.fl`, with
/// `extra` as `/p/src/A/Extra.fl` when given.
fn three(base: &str, mid: &str, last: &str, extra: Option<&str>) -> Memory {
    let mut files = BTreeMap::from([
        (PathBuf::from("/p/src/A/Base.fl"), base.to_owned()),
        (PathBuf::from("/p/src/A/Mid.fl"), mid.to_owned()),
        (PathBuf::from("/p/src/A/Use.fl"), last.to_owned()),
    ]);
    if let Some(extra) = extra {
        files.insert(PathBuf::from("/p/src/A/Extra.fl"), extra.to_owned());
    }
    Memory(files)
}

const R_BASE: &str = "module A.Base exposing (x)\nx : Float\nlet x = 1\n";
const R_MID: &str =
    "module A.Mid exposing (twice)\nimport A.Base exposing (x)\ntwice : Float\nlet twice = x + x\n";
const R_USE: &str =
    "module A.Use exposing (y)\nimport A.Mid exposing (twice)\ny : Float\nlet y = twice + 1\n";
const R_BODY: &str = "module A.Base exposing (x)\nx : Float\nlet x = 1 + 2\n";
const R_EXPORT: &str =
    "module A.Base exposing (x, W)\nx : Float\nlet x = 1 + 2\ntype W = Float\n";
const R_EXTRA: &str = "module A.Extra exposing (e)\ne : Float\nlet e = 1\n";
const R_USE_EXTRA: &str = "module A.Use exposing (y)\nimport A.Mid exposing (twice)\nimport A.Extra exposing (e)\ny : Float\nlet y = twice + e\n";

/// What the run with `cache` did with each module, as `module: reason`.
fn reasons_of(host: &Memory, cache: &mut ModuleCache, edit: impl Fn(&mut Project)) -> Vec<String> {
    said_in(host, Mode::Check, Some(&mut *cache), 0, edit);
    (cache.reasons().into_iter())
        .map(|(module, reason)| format!("{module}: {reason}"))
        .collect()
}

/// A body edit rechecks its module alone, an edit of the types it exports its
/// importers too, each with the chain to the edit; a module added, an
/// import removed and the configuration name what changed.
#[test]
fn a_kept_cache_says_why_each_module_was_checked_again() {
    // an editor's cache is not asked, and compares no key again
    let mut quiet = ModuleCache::default();
    assert!(reasons_of(&three(R_BASE, R_MID, R_USE, None), &mut quiet, |_| {}).is_empty());
    let mut cache = ModuleCache::default();
    cache.explain(true);
    let mut step = |host: &Memory, edit: &dyn Fn(&mut Project)| reasons_of(host, &mut cache, edit);
    let same = |_: &mut Project| {};
    assert_eq!(
        step(&three(R_BASE, R_MID, R_USE, None), &same),
        ["A.Base: no earlier entry", "A.Mid: no earlier entry", "A.Use: no earlier entry"]
    );
    assert_eq!(
        step(&three(R_BODY, R_MID, R_USE, None), &same),
        ["A.Base: source", "A.Mid: reused", "A.Use: reused"]
    );
    assert_eq!(
        step(&three(R_EXPORT, R_MID, R_USE, None), &same),
        ["A.Base: source", "A.Mid: import A.Base ← source", "A.Use: reused"]
    );
    // the added module is loaded before A.Base, which takes another file
    assert_eq!(
        step(&three(R_EXPORT, R_MID, R_USE_EXTRA, Some(R_EXTRA)), &same),
        ["A.Base: file", "A.Extra: no earlier entry", "A.Mid: reused", "A.Use: source"]
    );
    // the removed module is no module of the run, and A.Base's file is the
    // one it had before
    assert_eq!(
        step(&three(R_EXPORT, R_MID, R_USE, Some(R_EXTRA)), &same),
        ["A.Base: file", "A.Mid: reused", "A.Use: source"]
    );
    assert_eq!(
        step(&three(R_EXPORT, R_MID, R_USE, None), &|p| p.config.no_let_assert = true),
        ["A.Base: config", "A.Mid: config", "A.Use: config"]
    );
}

/// The same edits, each run a process of its own with a store: an
/// interface edit names the chain, a module added is nothing to those that
/// do not import it.
#[cfg(feature = "native-project")]
#[test]
fn a_store_says_why_each_module_was_checked_again() {
    let saved = Saved::default();
    let step = |host: &Memory| {
        let mut cache = ModuleCache::of_process("one", &saved);
        reasons_of(host, &mut cache, |_| {})
    };
    let start = three(R_BASE, R_MID, R_USE, None);
    assert_eq!(
        step(&start),
        ["A.Base: no earlier entry", "A.Mid: no earlier entry", "A.Use: no earlier entry"]
    );
    assert_eq!(
        step(&start),
        ["A.Base: taken from the store", "A.Mid: taken from the store", "A.Use: taken from the store"]
    );
    assert_eq!(
        step(&three(R_BODY, R_MID, R_USE, None)),
        ["A.Base: source", "A.Mid: taken from the store", "A.Use: taken from the store"]
    );
    assert_eq!(
        step(&three(R_EXPORT, R_MID, R_USE, None)),
        ["A.Base: source", "A.Mid: import A.Base ← source", "A.Use: taken from the store"]
    );
    assert_eq!(
        step(&three(R_EXPORT, R_MID, R_USE_EXTRA, Some(R_EXTRA))),
        [
            "A.Base: taken from the store",
            "A.Extra: no earlier entry",
            "A.Mid: taken from the store",
            "A.Use: source",
        ]
    );
    assert_eq!(
        step(&three(R_EXPORT, R_MID, R_USE, Some(R_EXTRA))),
        ["A.Base: taken from the store", "A.Mid: taken from the store", "A.Use: taken from the store"],
        "the text of before the last edit"
    );
}

/// A cache that reuses a module whose text is unchanged, whatever its
/// imports became, says what a run without a cache does not: the replay of
/// edits catches the wrong reuse that its reasons call `reused`.
#[test]
fn a_replay_catches_a_cache_that_reuses_a_module_its_imports_changed() {
    let mut cache = ModuleCache::default();
    cache.shown = Shown::Unrecorded;
    cache.explain(true);
    let start = three(R_BASE, R_MID, R_USE, None);
    let retyped = three(
        "module A.Base exposing (x)\nx : String\nlet x = \"one\"\n",
        R_MID,
        R_USE,
        None,
    );
    let first = said(&start, Mode::Check, Some(&mut cache));
    assert_eq!(first, said(&start, Mode::Check, None), "nothing to reuse yet");
    let warm = said(&retyped, Mode::Check, Some(&mut cache));
    let cold = said(&retyped, Mode::Check, None);
    assert_ne!(warm.0, cold.0, "the stale reuse hides the type error of A.Mid");
    let reasons = cache.reasons();
    assert!(reasons.contains(&("A.Mid".to_owned(), "reused".to_owned())), "{reasons:?}");
}
