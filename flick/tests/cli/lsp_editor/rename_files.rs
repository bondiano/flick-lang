use super::*;

fn rename(lsp: &mut Lsp, from: &Path, to: &Path) -> Value {
    let reply = lsp.request(
        "workspace/willRenameFiles",
        &json!({ "files": [{ "oldUri": uri(from), "newUri": uri(to) }] }),
    );
    assert!(reply.get("error").is_none(), "{reply}");
    reply["result"].clone()
}

#[test]
fn moving_a_module_edits_the_old_uri_and_unsaved_uses_across_members() {
    let root = "schema-version = 1\n[workspace]\nmembers = [\"library\", \"client\"]\n";
    let client = "schema-version = 1\n[project]\nkind = \"lib\"\n[dependencies]\nlibrary = { path = \"../library\" }\n";
    let main = "module Main exposing (..)\nimport App.Domain\nrun : App.Domain.User -> String\nlet run u = \"🦔 App.Domain\" ++ App.Domain.greet u // App.Domain\n";
    let alias = "module Alias exposing (..)\nimport App.Domain as D exposing (User)\nrun : User -> String\nlet run u = D.greet u\n";
    let dir = project(
        "lsp_rename_files",
        &[
            ("flick.toml", root),
            ("library/flick.toml", LIB),
            ("library/src/App/Domain.fl", DOMAIN),
            ("library/src/Alias.fl", alias),
            ("client/flick.toml", client),
            ("client/src/Main.fl", "module Main exposing (..)\n"),
        ],
    );
    let old = dir.join("library/src/App/Domain.fl");
    let new = dir.join("library/src/Data/People.fl");
    let app = uri(&dir.join("client/src/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &app, main);
    let edit = rename(&mut lsp, &old, &new);
    assert_eq!(
        edit["changes"].as_object().expect("changes").len(),
        3,
        "{edit}"
    );
    let action = json!({ "edit": edit });
    assert_eq!(
        apply_action(DOMAIN, &uri(&old), &action),
        DOMAIN.replace("App.Domain", "Data.People")
    );
    assert_eq!(
        apply_action(alias, &uri(&dir.join("library/src/Alias.fl")), &action),
        alias.replace("App.Domain", "Data.People")
    );
    assert_eq!(
        apply_action(main, &app, &action),
        "module Main exposing (..)\nimport Data.People\nrun : Data.People.User -> String\nlet run u = \"🦔 App.Domain\" ++ Data.People.greet u // App.Domain\n"
    );
    assert_eq!(fs::read_to_string(&old).expect("old file"), DOMAIN);
    assert!(!new.exists());
    lsp.close();
}

#[test]
fn renaming_one_grouped_import_updates_its_qualifier_and_declines_collisions() {
    let main = "module Main exposing (..)\nimport App.{Domain, Other as O}\nlet run u = Domain.greet u ++ O.value\n";
    let dir = project(
        "lsp_rename_group",
        &[
            ("flick.toml", LIB),
            ("src/App/Domain.fl", DOMAIN),
            (
                "src/App/Other.fl",
                "module App.Other exposing (..)\nlet value = \"ok\"\n",
            ),
            ("src/Main.fl", main),
        ],
    );
    let old = dir.join("src/App/Domain.fl");
    let mut lsp = Lsp::start(&dir);
    for name in ["Other.fl", "bad.fl", "O.fl", "Domain.txt"] {
        let reply = rename(&mut lsp, &old, &old.with_file_name(name));
        assert!(reply.is_null(), "{name}: {reply}");
    }
    let edit = rename(&mut lsp, &old, &old.with_file_name("People.fl"));
    assert_eq!(
        apply_action(
            main,
            &uri(&dir.join("src/Main.fl")),
            &json!({ "edit": edit })
        ),
        main.replace("Domain", "People")
    );
    lsp.close();
}

#[test]
fn a_batch_cannot_create_duplicate_grouped_qualifiers() {
    let main = "module Main exposing (..)\nimport App.{A, B}\nlet n = A.a + B.b\n";
    let dir = project(
        "lsp_rename_batch",
        &[
            ("flick.toml", LIB),
            ("src/App/A.fl", "module App.A exposing (..)\nlet a = 1\n"),
            ("src/App/B.fl", "module App.B exposing (..)\nlet b = 2\n"),
            ("src/Main.fl", main),
        ],
    );
    let mut lsp = Lsp::start(&dir);
    let change = |from: &str, to: &str| {
        json!({
            "oldUri": uri(&dir.join(format!("src/App/{from}.fl"))),
            "newUri": uri(&dir.join(format!("src/App/{to}.fl"))),
        })
    };
    let mut batch = |second: &str| {
        lsp.request(
            "workspace/willRenameFiles",
            &json!({
                "files": [change("A", "Left/User"), change("B", second)]
            }),
        )
    };
    let clash = batch("Right/User");
    assert_eq!(clash.get("result"), Some(&Value::Null), "{clash}");
    let fresh = batch("Right/Name");
    assert_eq!(
        apply_action(
            main,
            &uri(&dir.join("src/Main.fl")),
            &json!({ "edit": fresh["result"] })
        ),
        "module Main exposing (..)\nimport App.{Left.User, Right.Name}\nlet n = User.a + Name.b\n"
    );
    lsp.close();
}
