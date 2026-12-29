//! An answer is about the files as they are now, buffers over the disk.

use super::*;

/// The project with the type of `Users.find` changed, which `preview` uses.
fn renamed(dir: &Path) -> String {
    let store = fs::read_to_string(dir.join(STORE)).expect("source");
    let edited = store.replace("find : Int ->", "find : String ->");
    assert_ne!(store, edited);
    edited
}

#[test]
fn a_buffer_changes_what_depends_on_it_until_it_is_closed() {
    let dir = project("mcp_buffer");
    let before = tree(&dir);
    let mut mcp = Mcp::start(&dir);
    let emails = json!({ "symbol": "emails" });
    let disk = mcp.call("flick_hover", &emails);
    assert!(
        disk["payload"]["markdown"]
            .to_string()
            .contains("emails : List Int")
    );
    assert_eq!(mcp.codes(&json!({})), [""; 0]);

    let opened = mcp.ask(
        "flick_buffer",
        &json!({ "path": STORE, "text": renamed(&dir) }),
    );
    assert_eq!(opened, json!({ "path": STORE, "open": true }));
    let edited = mcp.call("flick_hover", &emails);
    // the error is in what uses `emails`, so the answer is not complete
    assert_eq!(edited["outcome"], "partial");
    assert!(
        edited["payload"]["markdown"]
            .to_string()
            .contains("emails : List String")
    );
    assert_ne!(edited["revision"], disk["revision"]);
    let codes = mcp.codes(&json!({ "path": CHECKOUT }));
    assert!(
        codes
            .iter()
            .any(|code| code == "FLICK-T001" || code == "FLICK-T003"),
        "{codes:?}"
    );
    assert_eq!(edited["diagnostics"][0]["path"], CHECKOUT);

    let closed = mcp.ask("flick_buffer", &json!({ "path": STORE }));
    assert_eq!(closed, json!({ "path": STORE, "open": false }));
    // the same text again: the same answer, revision included
    assert_eq!(mcp.call("flick_hover", &emails), disk);
    assert_eq!(mcp.codes(&json!({})), [""; 0]);

    // a file that is only a buffer
    let new = "module App.New exposing (two)\n\ntwo : Int\nlet two = 2\n";
    mcp.ask(
        "flick_buffer",
        &json!({ "path": "src/App/New.fl", "text": new }),
    );
    assert!(mcp.hover("App.New.two").contains("two : Int"));
    mcp.ask("flick_buffer", &json!({ "path": "src/App/New.fl" }));
    let gone = mcp.call("flick_hover", &json!({ "symbol": "App.New.two" }));
    assert_eq!(gone["outcome"], "missing");
    assert_eq!(mcp.call("flick_hover", &emails), disk);
    mcp.close();
    assert!(tree(&dir) == before, "a buffer reached the disk");
}

#[test]
fn a_file_changed_behind_the_server_is_read_again() {
    let dir = project("mcp_disk");
    let store = fs::read_to_string(dir.join(STORE)).expect("source");
    let mut mcp = Mcp::start(&dir);
    let emails = json!({ "symbol": "emails" });
    let first = mcp.call("flick_hover", &emails);
    assert_eq!(mcp.call("flick_hover", &emails), first);

    fs::write(dir.join(STORE), renamed(&dir)).expect("edit");
    let second = mcp.call("flick_hover", &emails);
    assert!(
        second["payload"]["markdown"]
            .to_string()
            .contains("emails : List String")
    );
    assert_ne!(second["revision"], first["revision"]);
    fs::write(dir.join(STORE), &store).expect("edit");
    assert_eq!(mcp.call("flick_hover", &emails), first);

    // a new module, and one that goes, which another imports
    let new = "module App.New exposing (two)\n\ntwo : Int\nlet two = 2\n";
    fs::write(dir.join("src/App/New.fl"), new).expect("new");
    assert!(mcp.hover("App.New.two").contains("two : Int"));
    fs::remove_file(dir.join("src/App/New.fl")).expect("removed");
    fs::remove_file(dir.join(STORE)).expect("removed");
    let gone = mcp.call("flick_hover", &json!({ "symbol": "App.New.two" }));
    assert_eq!(gone["outcome"], "missing");
    assert!(!mcp.codes(&json!({ "path": CHECKOUT })).is_empty());
    fs::write(dir.join(STORE), &store).expect("restored");
    assert_eq!(mcp.call("flick_hover", &emails), first);

    // the manifest is read again too, and says what is wrong with it
    let manifest = fs::read_to_string(dir.join("flick.toml")).expect("manifest");
    fs::write(
        dir.join("flick.toml"),
        "schema-version = 1\n[project]\nkind = \"nope\"\n",
    )
    .expect("edit");
    let codes = mcp.codes(&json!({ "path": "flick.toml" }));
    assert_eq!(codes, ["FLICK-P005"]);
    fs::write(dir.join("flick.toml"), manifest).expect("edit");
    assert_eq!(mcp.call("flick_hover", &emails), first);
    mcp.close();
}
