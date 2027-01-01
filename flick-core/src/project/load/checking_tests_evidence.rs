//! What a check finds by searching: an instance, a type that a functional
//! dependency determines, the module an application stands for, a clause of a
//! contract. Its answer has no name in the text, and after an edit it has to
//! be the one that a clean run finds.

use super::*;

/// A project whose edits are followed by an editor that stays open and by a
/// process of its own for each, which has only what those before it saved.
#[derive(Default)]
struct Followed {
    editor: ModuleCache,
    saved: Saved,
}

/// What an editor and a build say of a step, and which modules the editor
/// checked again.
struct Step {
    said: Said,
    built: Said,
    checked: Vec<String>,
}

fn project(modules: &[(&str, &str)]) -> Memory {
    let files = modules.iter().map(|(name, text)| {
        let (exports, text) = text.split_once('\n').unwrap_or((text, ""));
        let text = if exports.starts_with(['(', ':']) {
            format!("module A.{name}{exports}\n{text}")
        } else {
            format!("module A.{name} exposing ({exports})\n{text}")
        };
        (PathBuf::from(format!("/p/src/A/{name}.fl")), text)
    });
    Memory(files.collect())
}

/// The modules whose reason to be checked is none of `not`.
fn checked(cache: &ModuleCache, not: &[&str]) -> Vec<String> {
    (cache.reasons().into_iter())
        .filter(|(_, reason)| !not.contains(&reason.as_str()))
        .map(|(module, _)| module)
        .collect()
}

impl Followed {
    /// Checks and lowers all of `modules`, each with the first line of its
    /// text for what it exports or takes.
    fn step(&mut self, modules: &[(&str, &str)]) -> Step {
        let host = project(modules);
        let roots: Vec<PathBuf> = host.0.keys().cloned().collect();
        let run =
            |mode, cache: Option<&mut ModuleCache>| said_for(&host, &roots, mode, cache, 0, |_| {});
        self.editor.explain(true);
        let said = run(Mode::Analyze, Some(&mut self.editor));
        assert_eq!(said, run(Mode::Analyze, None));
        let mut process = ModuleCache::of_process("one", &self.saved);
        process.explain(true);
        let built = run(Mode::Compile, Some(&mut process));
        assert_eq!(built, run(Mode::Compile, None));
        // every process checks code that comes from several places, and takes
        // the answers to any text before, of which an editor has the last
        let anew = checked(&process, &["taken from the store", "not storable"]);
        let checked = checked(&self.editor, &["reused"]);
        let beside = anew.iter().find(|module| !checked.contains(module));
        assert_eq!(beside, None, "{:?}", process.reasons());
        Step {
            said,
            built,
            checked,
        }
    }
}

impl Step {
    /// The codes of what is wrong, each with the module it is in.
    fn wrong(&self) -> Vec<String> {
        (self.said.0.iter())
            .map(|diagnostic| {
                let code = diagnostic.split(' ').next().unwrap_or_default();
                let module = diagnostic.rsplit("/A/").next().unwrap_or_default();
                format!("{code} {}", module.split('.').next().unwrap_or_default())
            })
            .collect()
    }
}

const SIZED: &str = "Sized(..)\nclass Sized a =\n  size : a -> Int\n";
const SIZED_INT: &str = "instance Sized Int =\n  let size n = n\n";
/// It asks its caller for the instance.
const GENERIC: &str = "twice\nimport A.Class exposing (Sized(..))\ntwice : Sized a => a -> Int\nlet twice a = size a + size a\n";
const CALL: &str =
    "result\nimport A.Class exposing (Sized(..))\nresult : Int\nlet result = size (3 : Int)\n";
const APART: &str = "apart\napart : Int\nlet apart = 1\n";

#[test]
fn the_body_of_a_method_reaches_no_module_that_calls_it() {
    let mut project = Followed::default();
    let mut step = |instance: &str| {
        let class = format!("{SIZED}{instance}");
        project.step(&[
            ("Apart", APART),
            ("Call", CALL),
            ("Class", &class),
            ("Generic", GENERIC),
        ])
    };
    let all = ["A.Apart", "A.Call", "A.Class", "A.Generic"];
    let none = step("");
    assert_eq!(none.wrong(), ["FLICK-C001 Call"]);
    assert_eq!(none.checked, all);
    // the search that found nothing finds the instance now
    let found = step(SIZED_INT);
    assert_eq!(found.wrong(), [""; 0]);
    assert_eq!(found.checked, ["A.Call", "A.Class", "A.Generic"]);
    // which one it is stays the same, whatever its method does
    let edited = step(&SIZED_INT.replace("size n = n", "size n = n * 2"));
    assert_eq!(edited.checked, ["A.Class"]);
    assert_ne!(edited.built.1["A.Class"].1, found.built.1["A.Class"].1);
    assert_eq!(edited.built.1["A.Call"], found.built.1["A.Call"]);
}

#[test]
fn an_instance_beside_another_is_told_as_a_clean_run_tells_it() {
    const ORPHAN: &str =
        "\nimport A.Class exposing (Sized(..))\ninstance Sized Int =\n  let size n = n + 1\n";
    let mut project = Followed::default();
    let class = format!("{SIZED}{SIZED_INT}");
    let one = project.step(&[("Call", CALL), ("Class", &class)]);
    assert_eq!(one.wrong(), [""; 0]);
    let two = project.step(&[("Call", CALL), ("Class", &class), ("Orphan", ORPHAN)]);
    assert!(
        two.wrong().iter().any(|wrong| wrong.ends_with(" Orphan")),
        "{:?}",
        two.said.0
    );
    assert_eq!(two.checked, ["A.Orphan"]);
    let one = project.step(&[("Call", CALL), ("Class", &class)]);
    assert_eq!((one.wrong(), one.checked), (vec![], vec![]));
}

const RELATION: &str = "Into(..)\nclass Into a b | a -> b =\n  into : a -> b\n";
/// Its type is what the relation determines, and nothing in the text says it.
const DETERMINED: &str =
    "result\nimport A.Relation exposing (Into(..))\nlet result = into (3 : Int)\n";
const READER: &str = "read\nimport A.Determined exposing (result)\nread : Int\nlet read = result\n";
const OTHER: &str =
    "other\nimport A.Unrelated exposing (Onto(..))\nother : Bool\nlet other = onto (3 : Int)\n";
const UNRELATED: &str = "Onto(..)\nclass Onto a b | a -> b =\n  onto : a -> b\ninstance Onto Int Bool =\n  let onto _ = true\n";

#[test]
fn a_type_that_a_relation_determines_follows_its_instance() {
    let mut project = Followed::default();
    let mut step = |instances: &str| {
        let relation = format!("{RELATION}{instances}");
        project.step(&[
            ("Determined", DETERMINED),
            ("Other", OTHER),
            ("Reader", READER),
            ("Relation", &relation),
            ("Unrelated", UNRELATED),
        ])
    };
    let instance =
        |to: &str, value: &str| format!("instance Into Int {to} =\n  let into n = {value}\n");
    let ty = |step: &Step| {
        let interface = &step.said.1["A.Determined"].0;
        let export = (interface.exports.iter()).find(|export| export.entity.name == "result");
        format!("{:?}", export.expect("the result").scheme)
    };
    let int = step(&instance("Int", "n"));
    assert_eq!(int.wrong(), [""; 0]);
    // the relation gives another type: who wrote none has it, who reads that
    // one is told, and the other relation has nothing to do with it
    let string = step(&instance("String", "show n"));
    assert_eq!(string.checked, ["A.Determined", "A.Reader", "A.Relation"]);
    assert_eq!(string.wrong(), ["FLICK-T003 Reader"]);
    assert_ne!(ty(&int), ty(&string));
    // two types for one
    let both = step(&(instance("Int", "n") + &instance("String", "show n")));
    assert!(
        both.wrong()
            .iter()
            .any(|wrong| wrong.ends_with(" Relation")),
        "{:?}",
        both.said.0
    );
    let again = step(&instance("Int", "n"));
    assert_eq!(again.wrong(), [""; 0]);
    assert_eq!(again.built, int.built);
}

const SIGNATURES: &str = "Source, Output\ntype module Source =\n  type Key\n  first : Key\ntype module Output =\n  type Value\n  value : Value\n";
const MAKE: &str = "(K : A.Signatures.Source) : A.Signatures.Output with type Value = K.Key\ntype alias Value = K.Key\nvalue : Value\nlet value = K.first\n";
const LEFT: &str =
    "Key, first\nopaque type alias Key = String\nfirst : Key\nlet first = \"left\"\n";

#[test]
fn an_application_follows_its_argument_and_not_its_shape() {
    let mut project = Followed::default();
    let mut step = |left: &str, applied: &str| {
        let right = LEFT.replace("left", "right");
        let user = format!(
            "same\nimport A.Left\nmodule One = A.Make({applied})\nsame : A.Left.Key\nlet same = One.value\n"
        );
        project.step(&[
            ("Left", left),
            ("Make", MAKE),
            ("Right", &right),
            ("Signatures", SIGNATURES),
            ("User", &user),
        ])
    };
    let first = step(LEFT, "A.Left");
    assert_eq!(first.wrong(), [""; 0]);
    assert_eq!(step(LEFT, "A.Left").checked, [""; 0]);
    // two hidden types of one shape are two types
    let other = step(LEFT, "A.Right");
    assert!(
        other.wrong().contains(&"FLICK-T003 User".to_owned()),
        "{:?}",
        other.said.0
    );
    // the value behind the argument is no part of what is checked
    let edited = step(&LEFT.replace("\"left\"", "\"west\""), "A.Left");
    assert_eq!(edited.wrong(), [""; 0]);
    // another type behind the hidden one is still the same hidden type
    let witness = LEFT.replace("String", "Int").replace("\"left\"", "7");
    let witness = step(&witness, "A.Left");
    assert_eq!(witness.wrong(), [""; 0]);
    let shown = LEFT.replace("opaque ", "");
    let shown = step(&shown, "A.Left");
    assert_eq!(shown.wrong(), [""; 0]);
}

/// A verdict stands on the clauses of the functions that are called. It is
/// kept for no later run, so a clause that changes is seen without any text of
/// the caller, and a check that proves nothing has nothing to do with it.
#[test]
fn a_verdict_follows_the_clauses_of_what_is_called() {
    const CALLER: &str = "fee\nimport A.Bank exposing (take)\nfee : Int -> Int\nlet fee n\nwhere\n  require (0 <= n && n <= 5)\n  ensure (fun paid -> 0 <= paid)\n=\n  take n\n";
    let bank = |clause: &str| {
        format!(
            "take\ntake : Int -> Int\nlet take n\nwhere\n  require ({clause})\n  ensure (fun taken -> 0 <= taken)\n=\n  n\n"
        )
    };
    let mut project = Followed::default();
    let mut cache = ModuleCache::default();
    for (clause, holds) in [("0 <= n", true), ("0 <= n", true), ("9 <= n", false)] {
        let bank = bank(clause);
        let modules = [("Bank", &*bank), ("Caller", CALLER)];
        let host = self::project(&modules);
        let roots: Vec<PathBuf> = host.0.keys().cloned().collect();
        let proved = |cache| said_for(&host, &roots, Mode::Prove, cache, 0, |_| {}).0;
        let kept = proved(Some(&mut cache));
        assert_eq!(kept, proved(None));
        let caller = kept.iter().any(|d| d.contains("/Caller.fl:"));
        assert_eq!(caller, !holds, "{clause}: {kept:?}");
        let step = project.step(&modules);
        assert_eq!(step.wrong(), [""; 0]);
    }
    let last = project.step(&[("Bank", &bank("1 <= n")), ("Caller", CALLER)]);
    assert_eq!(last.checked, ["A.Bank"]);
}
