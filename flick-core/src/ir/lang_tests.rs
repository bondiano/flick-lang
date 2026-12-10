//! The compiler finds the built-in entities it relies on by lang item, not
//! by name: core modules that rename them still check, and a program over
//! them checks and lowers.

use super::{lang_items, lang_items_of};
use crate::diagnostics::codes;
use crate::types::lang::{self, Lang, Table};
use crate::types::{builtin_sources, check_sources, implicit_package_of};

/// The built-in modules up to this one hold the core and what it reaches.
const LAST: &str = "Validation";

const PROGRAM: &str = "module Main exposing (bump, next, evens, half)

bump : Maybe Whole -> Maybe Whole
let bump x =
  match x with
  | Just n -> Just (n + 1)
  | None -> None

next : Maybe Whole -> Maybe Whole
let next x =
  let n = x?
  Just (n * 2)

evens : List Whole
let evens = [for n <- [1..<10] yield n * 2]

half : Float -> Float
let half x = x / 2.0
";

/// `text` with each whole word `from` spelled `to`.
fn rename(text: &str, renames: &[(&str, &str)]) -> String {
    let mut out = String::with_capacity(text.len());
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        let hit = renames.iter().find(|(from, _)| *from == word.as_str());
        out.push_str(hit.map_or(word.as_str(), |(_, to)| to));
        word.clear();
    };
    for c in text.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            word.push(c);
        } else {
            flush(&mut word, &mut out);
            out.push(c);
        }
    }
    flush(&mut word, &mut out);
    out
}

#[test]
fn renamed_lang_items_still_compile() {
    let renames = [("Option", "Maybe"), ("Some", "Just"), ("Int", "Whole")];
    let last = builtin_sources()
        .iter()
        .position(|(name, _)| *name == LAST)
        .expect("built in");
    let sources: Vec<(String, String)> = builtin_sources()[..=last]
        .iter()
        .map(|(module, text)| (rename(module, &renames), rename(text, &renames)))
        .collect();
    let sources: Vec<(&str, &str)> = sources
        .iter()
        .map(|(name, text)| (name.as_str(), text.as_str()))
        .collect();
    lang::with_table(Table::of(&sources), || {
        assert_eq!(lang::item(Lang::Option).name, "Maybe");
        assert_eq!(lang::item(Lang::Some).name, "Just");
        // a backend finds them in the table the program gives it
        let named = |role: &str| {
            (lang_items().into_iter())
                .find(|i| i.lang == role)
                .map(|i| format!("{}.{}", i.module, i.name))
        };
        assert_eq!(named("option").as_deref(), Some("Prelude.Maybe"));
        assert_eq!(named("some").as_deref(), Some("Prelude.Just"));
        assert_eq!(named("int").as_deref(), Some("Prelude.Whole"));
        let builtins = check_sources(&sources);
        let lowered = super::tests::check_text_with("Main", PROGRAM, &builtins);
        assert!(lowered.is_ok(), "{:?}", lowered.err());
    });
}

/// A set of built-in modules without `Fiber` has no `Fiber.Outlives` to give
/// a `retention owner` declaration: it is an error to report, not a lang item
/// to panic over.
#[test]
fn retention_owner_without_fiber_is_reported() {
    let core: Vec<(&str, &str)> = builtin_sources()
        .iter()
        .copied()
        .take_while(|(module, _)| *module != "Fiber")
        .collect();
    lang::with_table(Table::of(&core), || {
        assert_eq!(lang::module_of(Lang::Outlives), None, "Fiber is not loaded");
        let builtins = check_sources(&core);
        let errors = super::tests::check_text_with("Main", RETAINED, &builtins).err();
        let codes: Vec<_> = errors.iter().flatten().map(|d| d.code).collect();
        assert_eq!(codes, [codes::F010], "{errors:?}");
    });
}

/// `Fiber` is the language package's, so the core modules alone, without std,
/// check a `retention owner` declaration.
#[test]
fn retention_owner_checks_with_the_core_modules_alone() {
    let core: Vec<(&str, &str)> = builtin_sources()
        .iter()
        .copied()
        .take_while(|(module, _)| implicit_package_of(module).is_none())
        .collect();
    lang::with_table(Table::of(&core), || {
        assert_eq!(lang::module_of(Lang::Outlives), Some("Fiber"));
        let builtins = check_sources(&core);
        let checked = super::tests::check_text_with("Main", RETAINED, &builtins);
        assert!(checked.is_ok(), "{:?}", checked.err());
    });
}

const RETAINED: &str = "module Main exposing (keep)\n\n\
                        keep : (Eff r none Unit)^c ->{Scope s | r} Unit\n\
                        foreign effect keep from \"./keep.js\" \"keep\"\n  retention owner\n";

/// The lang items a program gives its backend, one a line. A change here
/// changes what a backend reads: `flick_ir::VERSION` takes a new minor
/// version with it.
#[test]
fn a_program_gives_its_backend_every_lang_item() {
    let items: Vec<String> = (lang_items().iter())
        .map(|i| {
            let package = (i.package.as_ref()).map_or_else(String::new, |p| format!(" in {p}"));
            format!(
                "{} {:?} {}.{}{package}",
                i.lang, i.namespace, i.module, i.name
            )
        })
        .collect();
    for role in Lang::ALL {
        assert!(
            lang::table().find(*role).is_some(),
            "missing @lang {}",
            role.name()
        );
    }
    assert_eq!(items.len(), Lang::BACKEND.len());
    insta::assert_snapshot!(items.join("\n"));
}

/// A program's own module of a built-in name stands in that module's place,
/// so the program's lang items name none of its entities.
#[test]
fn an_own_module_of_a_built_in_name_declares_no_lang_item() {
    let list = lang::module_of(Lang::ListMap).expect("std's `List` declares `list_map`");
    let all = lang_items();
    let own = lang_items_of([list, "App.Main"]);
    assert!(all.iter().any(|item| item.module == list));
    assert!(own.iter().all(|item| item.module != list));
    assert_eq!(
        own.len(),
        all.iter().filter(|item| item.module != list).count()
    );
}
