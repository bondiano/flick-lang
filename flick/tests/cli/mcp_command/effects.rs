//! What code requires and who is affected, from the tables behind the
//! diagnostics and `flick agent context`.

use std::thread;

use super::*;
use crate::common::flick_in;

const ORDERS: &str = "src/App/Orders.fl";
const JOURNAL: &str = "src/App/Journal.fl";

/// `preview` may not write and `submit` writes one line; both use `total`.
fn orders(name: &str) -> PathBuf {
    let manifest = format!(
        "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n[dependencies]\nstd = \"{}\"\n",
        flick_core::DEFAULT_STD_VERSION
    );
    files(
        name,
        &[
            ("flick.toml", &manifest),
            (
                JOURNAL,
                "module App.Journal exposing (Journal, Full(..))

type error Full = Full

service Journal =
  append : String ->{; Full} Unit
",
            ),
            (
                ORDERS,
                "module App.Orders exposing (preview, submit, quiet)

import List
import App.Journal exposing (Journal, Full(..))

let total items =
  List.length items * 10

preview : List Int -> Int
let preview items = total items

submit : List Int ->{Journal; Full} Int
let submit items =
  let sum = total items
  Journal.append (show sum)
  sum

quiet : List Int ->{Journal} Int
let quiet items =
  submit items catch
  | Full -> 0
",
            ),
            (
                "test/App/OrdersTest.fl",
                "module App.OrdersTest exposing (tests)

import App.Journal exposing (Journal)
import App.Orders
import List
import Ref
import Test

tests : List Test.Test
let tests = [
  Test.effect_test \"submit writes one line\" (task {
    let lines = Ref.make []
    let sum = provide Journal ({ append = fun line -> Ref.update lines (List.append _ [line]) }) {
      App.Orders.submit [1, 2]
    }
    Test.check (Test.equal 20 sum)
    Test.check (Test.equal [\"20\"] (Ref.get lines))
  }),
]
",
            ),
        ],
    )
}

/// `path` with `new` in place of `old`.
fn edited(dir: &Path, path: &str, old: &str, new: &str) -> String {
    let text = fs::read_to_string(dir.join(path)).expect("source");
    assert_eq!(text.matches(old).count(), 1, "{old}");
    text.replace(old, new)
}

/// `Journal.append` in the helper both functions use.
fn leaking(dir: &Path) -> String {
    let body = "let total items =\n";
    let write = format!("{body}  Journal.append \"total\"\n");
    edited(dir, ORDERS, body, &write)
}

fn names(list: &Value) -> Vec<&str> {
    let list = list.as_array().unwrap_or_else(|| panic!("a list: {list}"));
    list.iter()
        .filter_map(|item| item["name"].as_str())
        .collect()
}

fn preview() -> Value {
    json!({ "symbol": "Orders.preview" })
}

#[test]
fn an_effect_is_explained_by_the_uses_that_bring_it() {
    let dir = orders("mcp_effects");
    let mut mcp = Mcp::start(&dir);
    let before = mcp.call("flick_effects", &preview());
    assert_eq!(before["outcome"], "success", "{before:#}");
    let payload = &before["payload"];
    assert_eq!(payload["signature"], "preview : List Int -> Int");
    assert_eq!(payload["declared"], json!({ "state": "pure" }));
    assert_eq!(payload["inferred"], json!({ "state": "pure" }));
    assert_eq!(payload["requirements"], json!([]));

    let text = leaking(&dir);
    mcp.ask("flick_buffer", &json!({ "path": ORDERS, "text": text }));
    let answer = mcp.call("flick_effects", &preview());
    assert_eq!(answer["outcome"], "partial");
    assert_ne!(answer["revision"], before["revision"]);
    let requirements = answer["payload"]["requirements"].as_array();
    let requirements = requirements.expect("requirements");
    assert_eq!(requirements.len(), 2);
    let journal = &requirements[0];
    assert_eq!(
        (&journal["kind"], &journal["name"]),
        (&"service".into(), &"App.Journal.Journal".into())
    );
    assert_eq!(names(&journal["path"]), ["total", "Journal.append"]);
    let place = |needle: &str| {
        let (line, column) = position(&text, needle);
        (json!(ORDERS), json!(line), json!(column))
    };
    let at = |step: &Value| {
        let place = &step["place"];
        (
            place["path"].clone(),
            place["line"].clone(),
            place["column"].clone(),
        )
    };
    let used = position(&text, "= total items\n\nsubmit");
    assert_eq!(at(&journal["path"][0]).1, used.0);
    assert_eq!(at(&journal["path"][0]).2, used.1 + 2);
    assert_eq!(at(&journal["path"][1]), place("Journal.append \"total\""));

    // the conflict is the compiler's own diagnostic, of the same revision
    let diagnostics = mcp.call("flick_diagnostics", &json!({ "path": ORDERS }));
    assert_eq!(diagnostics["revision"], answer["revision"]);
    let listed = diagnostics["payload"]["diagnostics"].as_array();
    for requirement in requirements {
        let conflict = &requirement["conflict"];
        let same = |d: &&Value| {
            ["path", "range", "line", "column"]
                .iter()
                .all(|field| d[*field] == conflict["place"][*field])
                && d["code"] == conflict["code"]
        };
        let found = listed.expect("diagnostics").iter().find(same);
        assert!(found.is_some(), "{conflict:#} in {diagnostics:#}");
        assert_eq!(conflict["annotation"]["line"], place("preview : List").1);
    }

    // taken back: nothing of it is left, the revision included
    mcp.ask("flick_buffer", &json!({ "path": ORDERS }));
    assert_eq!(mcp.call("flick_effects", &preview()), before);
    mcp.close();
}

#[test]
fn an_unsaved_dependency_changes_the_answer() {
    let dir = orders("mcp_effects_dependency");
    let mut mcp = Mcp::start(&dir);
    let submit = json!({ "symbol": "submit" });
    let before = mcp.call("flick_effects", &submit);
    assert_eq!(before["outcome"], "success", "{before:#}");
    assert_eq!(names(&before["payload"]["requirements"]).len(), 2);
    let text = edited(&dir, JOURNAL, "->{; Full} Unit", "->{} Unit");
    mcp.ask("flick_buffer", &json!({ "path": JOURNAL, "text": text }));
    let after = mcp.call("flick_effects", &submit);
    assert_ne!(after["revision"], before["revision"]);
    let payload = &after["payload"];
    assert_eq!(payload["inferred"]["errors"], json!([]), "{payload:#}");
    // still declared, and nothing brings it any more
    assert_eq!(payload["declared"]["errors"], json!(["App.Journal.Full"]));
    let full = &payload["requirements"][1];
    assert_eq!(
        (&full["path"], &full["conflict"]),
        (&json!([]), &Value::Null)
    );
    mcp.close();
}

#[test]
fn a_handler_is_shown_where_it_is_and_its_callers_are_clean() {
    let dir = orders("mcp_effects_handled");
    let mut mcp = Mcp::start(&dir);
    let quiet = mcp.ask("flick_effects", &json!({ "symbol": "quiet" }));
    assert_eq!(names(&quiet["requirements"]), ["App.Journal.Journal"]);
    let handled = &quiet["handled"][0];
    assert_eq!(handled["name"], "App.Journal.Full");
    assert_eq!(
        (&handled["by"], &handled["complete"]),
        (&"catch".into(), &true.into())
    );
    let text = fs::read_to_string(dir.join(ORDERS)).expect("source");
    assert_eq!(handled["place"]["line"], position(&text, "catch\n").0);

    let impact = mcp.ask("flick_impact", &json!({ "symbol": "Journal.Full" }));
    assert_eq!(names(&impact["requiring"]), ["submit"]);
    // the service names it in its operation
    assert_eq!(names(&impact["reaching"]), ["Journal", "quiet", "tests"]);
    assert_eq!(impact["reaching"][1]["handled"][0]["by"], "catch");
    assert_eq!(impact["projects-not-searched"], json!([]));
    let submit = json!({ "symbol": "submit" });
    let service = mcp.ask("flick_impact", &submit);
    assert_eq!(names(&service["requiring"]), ["quiet"]);
    mcp.close();
}

#[test]
fn an_impact_is_what_a_change_reaches() {
    let dir = orders("mcp_impact");
    let mut mcp = Mcp::start(&dir);
    let total = json!({ "path": ORDERS, "symbol": "total" });
    // it needs nothing: whoever uses it only reaches it
    let clean = mcp.ask("flick_impact", &total);
    assert_eq!(clean["requiring"], json!([]));
    assert_eq!(
        names(&clean["reaching"]),
        ["preview", "submit", "quiet", "tests"]
    );
    let direct = json!({ "path": ORDERS, "symbol": "total", "depth": 1, "limit": 1 });
    let direct = mcp.ask("flick_impact", &direct);
    assert_eq!(names(&direct["reaching"]), ["preview"]);
    assert_eq!(direct["omitted-reaching"], 3);

    let text = leaking(&dir);
    mcp.ask("flick_buffer", &json!({ "path": ORDERS, "text": text }));
    let leaked = mcp.call("flick_impact", &total);
    let payload = &leaked["payload"];
    assert_eq!(names(&payload["requiring"])[..2], ["preview", "submit"]);
    assert_eq!(payload["requiring"][0]["distance"], 1);
    assert_ne!(payload["requiring"][0]["conflict"], Value::Null);
    assert_eq!(payload["requiring"][1]["conflict"], Value::Null);
    mcp.close();
}

#[test]
fn dependencies_are_followed_as_far_as_asked() {
    let dir = orders("mcp_dependencies");
    let mut mcp = Mcp::start(&dir);
    let mut asked = json!({ "symbol": "quiet" });
    let one = mcp.ask("flick_dependencies", &asked);
    let direct = names(&one["dependencies"]);
    assert!(
        direct.contains(&"submit") && !direct.contains(&"total"),
        "{one:#}"
    );
    asked["depth"] = 2.into();
    let two = mcp.ask("flick_dependencies", &asked);
    let total = (two["dependencies"].as_array().expect("a list").iter())
        .find(|d| d["name"] == "total")
        .expect("two steps away");
    assert_eq!(
        (&total["distance"], &total["via"]["name"]),
        (&2.into(), &"submit".into())
    );
    assert_eq!(total["at"]["path"], ORDERS);
    let cut = mcp.ask(
        "flick_dependencies",
        &json!({ "symbol": "quiet", "limit": 1 }),
    );
    assert_eq!(names(&cut["dependencies"]).len(), 1);
    assert_eq!(cut["omitted-dependencies"], direct.len() - 1);
    mcp.close();
}

/// The payload and the outcome of `flick agent --json context`.
fn printed(dir: &Path, args: &[&str]) -> (Value, Value) {
    let out = flick_in(dir, &[&["agent", "--json", "context"], args].concat());
    let text = String::from_utf8(out.stdout).expect("utf-8");
    let answer: Value = serde_json::from_str(&text).expect("JSON");
    (answer["outcome"].clone(), answer["payload"].clone())
}

#[test]
fn a_context_is_what_the_command_prints() {
    let dir = orders("mcp_context");
    let mut mcp = Mcp::start(&dir);
    // the command starts once per case: together, they wait for each other less
    let check = |mcp: &mut Mcp, cases: &[(Value, &[&str])]| {
        let expected: Vec<_> = thread::scope(|scope| {
            let runs: Vec<_> = (cases.iter())
                .map(|(_, args)| scope.spawn(|| printed(&dir, args)))
                .collect();
            (runs.into_iter())
                .map(|run| run.join().expect("a run"))
                .collect()
        });
        for ((asked, _), expected) in cases.iter().zip(expected) {
            let answer = mcp.call("flick_context", asked);
            let found = (answer["outcome"].clone(), answer["payload"].clone());
            assert_eq!(found, expected, "{asked}");
        }
    };
    let limits = json!({ "path": ORDERS, "depth": 2, "limit": 3 });
    let module: (Value, &[&str]) = (json!({ "path": ORDERS }), &[ORDERS]);
    let submit: (Value, &[&str]) = (
        json!({ "symbol": "App.Orders.submit" }),
        &["Orders", "--symbol", "submit"],
    );
    check(
        &mut mcp,
        &[
            module.clone(),
            submit.clone(),
            (limits, &[ORDERS, "--depth", "2", "--limit", "3"]),
            (
                json!({ "path": JOURNAL, "symbol": "Full" }),
                &[JOURNAL, "--symbol", "Full"],
            ),
        ],
    );
    // and of a program with an error
    fs::write(dir.join(ORDERS), leaking(&dir)).expect("source");
    check(&mut mcp, &[module, submit]);
    // the effects tell the same row as the context
    let submit = json!({ "symbol": "submit" });
    let context = mcp.call("flick_context", &submit)["payload"].take();
    let effects = mcp.call("flick_effects", &submit)["payload"].take();
    assert_eq!(context["declarations"][0]["effects"], effects["declared"]);
    mcp.close();
}

#[test]
#[cfg(feature = "vm")]
fn a_second_write_is_seen_by_a_test_and_by_no_requirement() {
    let dir = orders("mcp_effects_twice");
    let mut mcp = Mcp::start(&dir);
    let submit = json!({ "symbol": "submit" });
    let once = mcp.ask("flick_effects", &submit);
    let test = |dir: &Path| {
        let args = ["test", "--target", "vm", "--reporter", "json"];
        let text = String::from_utf8(flick_in(dir, &args).stdout).expect("utf-8");
        serde_json::from_str::<Value>(&text).unwrap_or_else(|_| panic!("a report: {text}"))
    };
    assert_eq!(test(&dir)["passed"], 1);

    let write = "  Journal.append (show sum)\n";
    let twice = edited(&dir, ORDERS, write, &write.repeat(2));
    fs::write(dir.join(ORDERS), twice).expect("source");
    assert_eq!(mcp.codes(&json!({})), [""; 0]);
    let again = mcp.ask("flick_effects", &submit);
    assert_eq!(again["inferred"], once["inferred"]);
    assert_eq!(names(&again["requirements"]), names(&once["requirements"]));
    let report = test(&dir);
    assert_eq!(
        (&report["passed"], &report["failed"]),
        (&0.into(), &1.into())
    );
    let message = report["tests"][0]["message"].as_str().expect("a message");
    assert!(message.contains("got [\"20\", \"20\"]"), "{message}");

    let listed = mcp.request("tools/list", &json!({}));
    let tools = listed["result"]["tools"].as_array().expect("tools");
    for name in ["flick_effects", "flick_impact"] {
        let tool = tools.iter().find(|t| t["name"] == name).expect("a tool");
        let says = tool["description"].as_str().expect("a description");
        assert!(says.contains("how many times"), "{says}");
    }
    mcp.close();
}

#[test]
fn a_question_about_no_declaration_is_refused() {
    let dir = orders("mcp_effects_refused");
    let mut mcp = Mcp::start(&dir);
    // a local, and a keyword
    for needle in ["sum = total", "catch\n"] {
        for tool in ["flick_effects", "flick_dependencies", "flick_impact"] {
            let answer = mcp.call(tool, &at(&dir, ORDERS, needle));
            assert_eq!(answer["outcome"], "missing", "{tool} {needle}: {answer:#}");
        }
    }
    for tool in ["flick_effects", "flick_context"] {
        assert_eq!(mcp.call(tool, &json!({}))["outcome"], "invalid");
        let unknown = mcp.call(tool, &json!({ "symbol": "submitt" }));
        assert_eq!(
            unknown["payload"]["candidates"],
            json!(["App.Orders.submit"])
        );
    }
    mcp.close();
}
