//! A file of the host that a binding names is a part of what the function is.

use super::super::definitions::main_with;
use super::{Affected, Files, LOW, MAIN, Standing, Unchanged, compared, function};

const HOST: &str = "App/host.mjs";
const FIRST: &str = "export const outer = (n) => n;\n";
const SECOND: &str = "export const outer = (n) => n + 1;\n";

/// `App.Low`, whose `helper` calls a function of the host file.
fn low(from: &str) -> String {
    format!(
        "module App.Low exposing (helper, other)\n\n\
         outer : Int -> Int\nforeign pure outer from \"{from}\" \"outer\"\n\n{}{}",
        function("helper", "outer n + 1"),
        function("other", "n + 1")
    )
}

/// Where `f`, which reaches the binding through `helper`, and `other`, which
/// does not, stand when only files of the host differ.
fn found(from: &str, old: Files, new: Files) -> [Standing; 2] {
    let imports = "import App.Low exposing (helper)\n\n";
    let main = main_with("f", &format!("{imports}{}", function("f", "helper n + 2")));
    let low = low(from);
    let sources = [(MAIN, &*main), (LOW, &*low)];
    let all = compared(&[&sources[..], old].concat(), &[&sources[..], new].concat());
    ["App.Main.f", "App.Low.other"].map(|name| {
        let own = all.iter().find(|(own, _)| own == name);
        own.expect("exposed").1
    })
}

#[test]
fn a_change_to_the_host_file_alone_affects_what_reaches_it() {
    let of = |old, new| found("./host.mjs", old, new);
    let (first, second) = (&[(HOST, FIRST)][..], &[(HOST, SECOND)][..]);
    assert_eq!(of(first, first), [Unchanged, Unchanged]);
    assert_eq!(of(first, second), [Affected, Unchanged]);
    assert_eq!(of(first, &[]), [Affected, Unchanged]);
    assert_eq!(of(&[], first), [Affected, Unchanged]);
    // a path is relative to the module and may leave its directory
    let above = |text| [("host.mjs", text)];
    assert_eq!(
        found("../host.mjs", &above(FIRST), &above(SECOND)),
        [Affected, Unchanged]
    );
}

#[test]
fn a_file_that_a_target_takes_in_place_of_the_named_one_counts() {
    let named = (HOST, FIRST);
    for beside in ["App/host.go", "App/host.rt.mjs"] {
        let old = [named, (beside, "first")];
        for new in [&[named, (beside, "second")][..], &[named]] {
            assert_eq!(
                found("./host.mjs", &old, new),
                [Affected, Unchanged],
                "{beside}"
            );
        }
    }
}

#[test]
fn a_name_that_is_no_relative_path_is_of_a_package() {
    let of = |text| [("App/kit", text)];
    assert_eq!(
        found("kit", &of(FIRST), &of(SECOND)),
        [Unchanged, Unchanged]
    );
}

#[test]
fn a_module_with_parameters_reaches_its_host_file_too() {
    let contracts = "module App.Contracts exposing (Source, Answer)\n\n\
         type module Source =\n  value : Int\n\n\
         type module Answer =\n  answer : Int -> Int\n";
    let make = "module App.Make(S : App.Contracts.Source) : App.Contracts.Answer\n\n\
         import App.Contracts\n\n\
         outer : Int -> Int\nforeign pure outer from \"./host.mjs\" \"outer\"\n\n\
         answer : Int -> Int\nlet answer n = outer n + S.value\n";
    let one = "module App.One exposing (value)\n\nvalue : Int\nlet value = 1\n";
    let main = main_with(
        "Chosen",
        "import App.Make\nimport App.One\n\nmodule Chosen = App.Make(App.One)\n",
    );
    let of = |text| {
        [
            (MAIN, &*main),
            ("App/Contracts.fl", contracts),
            ("App/Make.fl", make),
            ("App/One.fl", one),
            (HOST, text),
        ]
    };
    let all = compared(&of(FIRST), &of(SECOND));
    let standing = |name: &str| all.iter().find(|(own, _)| own == name).map(|(_, s)| *s);
    assert_eq!(standing("App.Main.Chosen.answer"), Some(Affected));
    assert_eq!(standing("App.Make.answer"), Some(Affected));
    assert_eq!(standing("App.One.value"), Some(Unchanged));
}
