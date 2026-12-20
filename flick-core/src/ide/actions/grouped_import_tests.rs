//! IDE coverage for grouped imports `import Prefix.{A, B}`:
//! go-to-definition, submodule completion, qualify/unqualify, and rename.

use super::super::Target;
use super::super::tests::fixture_of;
use super::tests::{action, applied};

#[test]
fn grouped_import_supports_definition_completion_qualify_and_rename() {
    let f = fixture_of(&[
        (
            "src/App/Domain/Accounts.fl",
            "module App.Domain.Accounts exposing (id)\n\nid : Int\nlet id = 1\n",
        ),
        (
            "src/App/Domain/Articles.fl",
            "module App.Domain.Articles exposing (title)\n\ntitle : String\nlet title = \"ok\"\n",
        ),
        (
            "src/App/Main.fl",
            "module App.Main exposing (out)\n\nimport App.Domain.{Accounts, Articles}\n\nout : String\nlet out = Articles.title ++ show Accounts.id\n",
        ),
    ]);
    let ide = f.ide();
    let main_file = f.file("App.Main");
    let main_text = ide.text(main_file).to_owned();

    // Go-to-definition on grouped item `Accounts` jumps to App.Domain.Accounts.
    let accounts_at = f.at("App.Main", "Accounts,", 0);
    let (sym, _) = ide.symbol_at(main_file, accounts_at).expect("symbol");
    let def = ide.definition(&sym).expect("definition");
    assert_eq!(def.target, Target::File(f.file("App.Domain.Accounts")));

    // Unqualify `Accounts.id` adds `exposing (id)` to the `Accounts` item, not after `}`.
    let id_at = f.at("App.Main", "Accounts.id", 0) + 9;
    let act = action(&f, id_at, id_at, "import `id`").expect("unqualify");
    let unqualified = applied(&main_text, &act);
    assert!(
        unqualified.contains("import App.Domain.{Accounts exposing (id), Articles}"),
        "{unqualified}"
    );

    // Rename `title` in App.Domain.Articles updates exposed item inside a grouped import.
    let f2 = fixture_of(&[
        (
            "src/App/Domain/Articles.fl",
            "module App.Domain.Articles exposing (title)\n\ntitle : String\nlet title = \"ok\"\n",
        ),
        (
            "src/App/Main.fl",
            "module App.Main exposing (out)\n\nimport App.Domain.{Articles exposing (title)}\n\nout : String\nlet out = title\n",
        ),
    ]);
    let def_at = f2.at("App.Domain.Articles", "title =", 0);
    let edits = f2
        .ide()
        .rename(f2.file("App.Domain.Articles"), def_at, "heading")
        .expect("rename");
    let main_edits: Vec<_> = edits
        .iter()
        .filter(|e| e.0 == f2.file("App.Main"))
        .collect();
    assert_eq!(main_edits.len(), 2, "{main_edits:?}");

    // Completion inside `import App.Domain.{` suggests missing submodules under `App.Domain.`.
    let f3 = fixture_of(&[
        (
            "src/App/Domain/Articles.fl",
            "module App.Domain.Articles exposing (title)\n\ntitle : String\nlet title = \"ok\"\n",
        ),
        (
            "src/App/Domain/Accounts.fl",
            "module App.Domain.Accounts exposing (id)\n\nimport App.Domain.Articles\n\nid : Int\nlet id = String.length Articles.title\n",
        ),
        (
            "src/App/Main.fl",
            "module App.Main exposing (out)\n\nimport App.Domain.{Accounts, }\n\nout : Int\nlet out = Accounts.id\n",
        ),
    ]);
    let pos = f3.at("App.Main", "Accounts, }", 0) + 10;
    let items = f3.ide().complete(f3.file("App.Main"), pos, false);
    assert!(
        items.iter().any(|c| c.label == "Articles"),
        "expected Articles in {items:?}"
    );
    assert!(
        !items.iter().any(|c| c.label == "Accounts"),
        "already imported Accounts should be omitted: {items:?}"
    );
}
