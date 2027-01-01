//! What a run says it did: how much stood, what was asked anew and why, and
//! which interfaces changed.

use serde_json::{Value, json};

use super::*;
use crate::project::{CheckReport, Gave, Question};

const BASE: &str = "module A.Base exposing (x, z)\nx : Float\nlet x = 1\nz : Float\nlet z = 1\n";
const MID: &str =
    "module A.Mid exposing (twice)\nimport A.Base exposing (x)\ntwice : Float\nlet twice = x + x\n";
const USE: &str =
    "module A.Use exposing (y)\nimport A.Mid exposing (twice)\ny : Float\nlet y = twice + 1\n";

fn with_base(base: &str) -> Memory {
    three(base, MID, USE, None)
}

/// What a check with `cache` did.
fn report(host: &Memory, cache: &mut ModuleCache) -> CheckReport {
    said_in(host, Mode::Check, Some(&mut *cache), 0, |_| {});
    cache.report().expect("a report").clone()
}

/// The same of a process of its own.
fn stored(host: &Memory, saved: &Saved) -> CheckReport {
    report(host, &mut ModuleCache::of_process("one", saved))
}

/// `ran same confirmed returned loaded` of a query.
fn counts(report: &CheckReport, query: &str) -> [u64; 5] {
    (report.queries.iter())
        .find(|count| count.query == query)
        .map_or([0; 5], |c| {
            [c.ran, c.same, c.confirmed, c.returned, c.loaded]
        })
}

/// `query of: because gave` of all that was asked anew.
fn renewed(report: &CheckReport) -> Vec<String> {
    let named = |q: &Question| {
        let by =
            q.by.as_ref()
                .map_or(String::new(), |by| format!(" by {by}"));
        format!("{} {}{by}", q.query, q.of)
    };
    (report.renewed.iter())
        .map(|r| {
            let because = r.because.as_ref().map_or("itself".to_owned(), named);
            let gave = serde_json::to_value(r.gave).expect("a word");
            let gave = gave.as_str().expect("a word").to_owned();
            format!("{}: {because}: {gave}", named(&r.question))
        })
        .collect()
}

#[test]
fn a_report_counts_what_ran_and_what_stood() {
    let saved = Saved::default();
    let first = stored(&with_base(BASE), &saved);
    assert_eq!(counts(&first, "module"), [3, 0, 0, 0, 0]);
    assert_eq!(first.renewed, [], "nothing had an answer before");
    assert_eq!(first.interfaces, []);

    let again = stored(&with_base(BASE), &saved);
    assert_eq!(counts(&again, "module"), [0, 0, 3, 0, 0]);
    assert_eq!(
        counts(&again, "source"),
        [3, 3, 0, 0, 0],
        "an input is asked in every run"
    );
    assert_eq!(
        counts(&again, "said"),
        [0, 0, 3, 0, 3],
        "what a run says comes from the store"
    );
    assert_eq!(again.renewed, []);

    // one body: one check, whose interface stops the edit; a number is a
    // word of the text, which names nothing
    let body = with_base(&BASE.replace("let x = 1", "let x = 2"));
    let edited = stored(&body, &saved);
    assert_eq!(counts(&edited, "module"), [1, 0, 2, 0, 0]);
    assert_eq!(counts(&edited, "exported")[..2], [1, 1]);
    assert_eq!(edited.interfaces, []);
    assert_eq!(
        renewed(&edited),
        [
            "exported A.Base: module A.Base: same",
            "module A.Base: source A.Base: changed",
            "said A.Base: module A.Base: changed",
            "source A.Base: itself: changed",
            "words A.Base: source A.Base: changed",
            "world A.Base: words A.Base: same",
        ]
    );
}

#[test]
fn a_report_tells_which_values_of_an_interface_changed() {
    let edits = [
        // no one names `z`
        (
            BASE.replace("z : Float", "z : Int"),
            json!([[], ["z"], [], false]),
            1,
        ),
        (
            BASE.replace("(x, z)", "(x)"),
            json!([[], [], ["z"], false]),
            1,
        ),
        (
            BASE.replace("(x, z)", "(x, z, w)") + "let w = 1\n",
            json!([["w"], [], [], false]),
            1,
        ),
        (
            BASE.replace("(x, z)", "(x, z, W)") + "type W = Float\n",
            json!([[], [], [], true]),
            2,
        ),
    ];
    for (text, expected, checked) in edits {
        let saved = Saved::default();
        stored(&with_base(BASE), &saved);
        let mut memory = ModuleCache::default();
        memory.explain(true);
        report(&with_base(BASE), &mut memory);
        let edit = with_base(&text);
        for report in [stored(&edit, &saved), report(&edit, &mut memory)] {
            assert_eq!(counts(&report, "module")[0], checked, "{text}");
            let changes: Vec<Value> = (report.interfaces.iter())
                .map(|i| {
                    assert_eq!(i.module, "A.Base");
                    json!([i.added, i.changed, i.removed, i.types])
                })
                .collect();
            assert_eq!(changes, slice::from_ref(&expected), "{text}");
        }
        // the text of before: its answers come back, and so does the interface
        let undone = stored(&with_base(BASE), &saved);
        assert_eq!(counts(&undone, "module")[..1], [0]);
        assert_eq!(counts(&undone, "module")[3], checked, "{text}");
        assert_eq!(undone.interfaces.len(), 1, "{text}");
        assert!(undone.renewed.iter().any(|r| r.gave == Gave::Returned));
    }
}

/// Reports go to logs and tools: the same edit gives the same one, without
/// the place of the project or a word of its text.
#[test]
fn a_report_is_the_same_for_the_same_edit_and_says_no_path_and_no_text() {
    let edit = with_base(&BASE.replace("x : Float\nlet x = 1", "x : Int\nlet x = 987"));
    let reports: Vec<String> = (0..3)
        .map(|_| {
            let saved = Saved::default();
            stored(&with_base(BASE), &saved);
            serde_json::to_string(&stored(&edit, &saved)).expect("JSON")
        })
        .collect();
    assert!(reports.iter().all(|report| *report == reports[0]));
    assert!(reports[0].contains("A.Mid"), "{}", reports[0]);
    for private in ["/p", "src", ".fl", "987"] {
        assert!(!reports[0].contains(private), "{private}: {}", reports[0]);
    }
}

/// A chain of imports each of which changed is as long as the project: the
/// reason of the last names the first links and says that there are more.
#[test]
fn a_long_chain_of_reasons_ends_with_a_mark() {
    const LENGTH: usize = 40;
    let name = |i| match i {
        LENGTH => "Use".to_owned(),
        _ => format!("M{i}"),
    };
    let chain = |ty: &str| {
        let files = (0..=LENGTH).map(|i| {
            let own = name(i);
            let text = match i.checked_sub(1) {
                None => format!("module A.M0 exposing (v0)\nv0 : {ty}\nlet v0 = 1\n"),
                Some(on) => format!(
                    "module A.{own} exposing (v{i})\nimport A.M{on} exposing (v{on})\nlet v{i} = v{on}\n"
                ),
            };
            (PathBuf::from(format!("/p/src/A/{own}.fl")), text)
        });
        Memory(files.collect())
    };
    let mut cache = ModuleCache::default();
    cache.explain(true);
    report(&chain("Float"), &mut cache);
    report(&chain("Int"), &mut cache);
    let reasons: BTreeMap<String, String> = cache.reasons().into_iter().collect();
    assert_eq!(reasons["A.M2"], "import A.M1 ← import A.M0 ← source");
    let last = &reasons["A.Use"];
    assert!(last.ends_with(" ← …"), "{last}");
    assert!(!last.contains("A.M0 "), "{last}");
}
