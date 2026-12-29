//! What a definition requires and why, what it handles, and who is affected
//! by it: against the rows and the diagnostics of the checker.

use super::context::{
    Dependencies, Effect, EffectKind, EffectRow, Effects, Graph, HandledBy, Impact, Name, Place,
    Reason, Reference, Requirement, Standing,
};
use super::tests::{Fixture, fixture_of};
use crate::diagnostics::Severity;

const JOURNAL: &str = "module App.Journal exposing (Journal, Full(..), Broken(..))

type error Full = Full

type error Broken = Broken Int

service Journal =
  append : String ->{; Full} Unit
";

const ORDERS: &str = "module App.Orders exposing (preview, submit)

import List
import App.Journal exposing (Journal, Full)

let total items =
  Journal.append \"total\"
  List.length items + 1

preview : List Int -> Int
let preview items = total items

submit : List Int ->{Journal; Full} Int
let submit items =
  let n = total items
  Journal.append (show n)
  n
";

const JOURNAL_NAME: &str = "App.Journal.Journal";
const FULL: &str = "App.Journal.Full";

struct Query {
    fixture: Fixture,
    graph: Graph,
}

impl Query {
    fn new(orders: &str) -> Self {
        let fixture = fixture_of(&[
            ("src/App/Journal.fl", JOURNAL),
            ("src/App/Orders.fl", orders),
        ]);
        let graph = Graph::of(&fixture.ide());
        Self { fixture, graph }
    }

    /// Orders whose `body` the compiler accepts.
    fn sound(body: &str) -> Self {
        let query = Self::new(&format!(
            "module App.Orders exposing (one)

import List
import Layer
import App.Journal as J
import App.Journal exposing (Journal, Full(..), Broken(..))

one : Int
let one = 1

let total n =
  Journal.append \"total\"
  n + one

{body}"
        ));
        assert_eq!(query.errors(), Vec::<String>::new());
        query
    }

    fn errors(&self) -> Vec<String> {
        (self.fixture.analysis.diagnostics.iter())
            .filter(|d| d.severity == Severity::Error)
            .map(|d| format!("{} {}", d.code, d.message))
            .collect()
    }

    fn name(&self, symbol: &str) -> Name {
        // where it is declared
        let orders = |before: &str| {
            let at = self
                .fixture
                .at("App.Orders", &format!("{before}{symbol} "), 0);
            (
                "App.Orders",
                at + u32::try_from(before.len()).expect("small"),
            )
        };
        let journal = |needle| ("App.Journal", self.fixture.at("App.Journal", needle, 0));
        let (module, at) = match symbol {
            "Journal" => journal("Journal ="),
            "Journal.append" => journal("append :"),
            "Full" => journal("Full ="),
            "wire" => orders(""),
            _ => orders("let "),
        };
        let m = self.fixture.analysis.module(module).expect("a module");
        let name = self.fixture.ide().declaration_at(m, at);
        name.unwrap_or_else(|| panic!("a declaration `{symbol}`"))
    }

    fn effects(&self, symbol: &str) -> Effects {
        self.limited(symbol, 40)
    }

    fn limited(&self, symbol: &str, limit: usize) -> Effects {
        (self.fixture.ide()).effects(&self.graph, &self.name(symbol), limit)
    }

    fn impact(&self, symbol: &str, depth: usize, limit: usize) -> Impact {
        (self.fixture.ide()).impact(&self.graph, &self.name(symbol), depth, limit)
    }

    fn dependencies(&self, symbol: &str, depth: usize, limit: usize) -> Dependencies {
        (self.fixture.ide()).dependencies(&self.graph, &self.name(symbol), depth, limit)
    }
}

fn wanted<'a>(effects: &'a Effects, name: &str) -> &'a Requirement {
    (effects.requirements.iter())
        .find(|r| r.effect.name == name)
        .unwrap_or_else(|| panic!("{name} in {effects:#?}"))
}

fn known(services: &[&str], errors: &[&str], open: &[&str]) -> EffectRow {
    let own = |names: &[&str]| names.iter().map(|n| (*n).to_owned()).collect();
    EffectRow::Known {
        services: own(services),
        errors: own(errors),
        open: own(open),
    }
}

fn names<'a>(references: impl IntoIterator<Item = &'a Reference>) -> Vec<&'a str> {
    references.into_iter().map(|r| r.name.as_str()).collect()
}

fn path(requirement: &Requirement) -> Vec<&str> {
    names(requirement.path.iter().map(|step| &step.reference))
}

fn handled(effects: &Effects) -> Vec<(&str, HandledBy, bool)> {
    (effects.handled.iter())
        .map(|h| (h.effect.name.as_str(), h.by, h.complete))
        .collect()
}

fn unknown(effects: &Effects) -> Vec<(Reason, &str)> {
    (effects.unknown.iter())
        .map(|u| (u.reason, u.name.as_str()))
        .collect()
}

fn text<'a>(source: &'a str, place: &Place) -> &'a str {
    &source[place.range.0 as usize..place.range.1 as usize]
}

#[test]
fn an_effect_of_a_helper_is_traced_to_the_call_that_needs_it() {
    let query = Query::new(ORDERS);
    let effects = query.effects("preview");

    assert_eq!(effects.declared, Some(EffectRow::Pure));
    assert_eq!(effects.inferred, Some(known(&[JOURNAL_NAME], &[FULL], &[])));
    assert_eq!(effects.standing, Standing::Unconfirmed);
    let journal = wanted(&effects, JOURNAL_NAME);
    assert_eq!(journal.effect.kind, EffectKind::Service);
    assert_eq!(path(journal), ["total", "Journal.append"]);
    assert_eq!(text(ORDERS, &journal.path[0].place), "total");
    assert_eq!(journal.path[0].place.line, 11);
    assert_eq!(text(ORDERS, &journal.path[1].place), "Journal.append");
    assert_eq!(journal.path[1].place.line, 7);
    assert_eq!((journal.omitted_path, journal.other_paths), (0, 0));
    assert_eq!(effects.unknown, []);
}

#[test]
fn a_conflict_is_the_diagnostic_of_the_compiler() {
    let query = Query::new(ORDERS);
    let effects = query.effects("preview");
    for effect in [JOURNAL_NAME, FULL] {
        let conflict = wanted(&effects, effect).conflict.as_ref().expect("one");
        assert_eq!(
            text(ORDERS, &conflict.annotation),
            "preview : List Int -> Int"
        );
        assert_eq!(text(ORDERS, &conflict.place), "total items");
        let short = effect.rsplit('.').next().expect("a name");
        let reported = (query.errors().iter())
            .any(|e| e.starts_with(&conflict.code) && e.contains(&format!("`{short}`")));
        assert!(reported, "{conflict:?} in {:?}", query.errors());
    }
    let submit = query.effects("submit");
    assert_eq!(submit.declared, submit.inferred);
    assert!(submit.requirements.iter().all(|r| r.conflict.is_none()));
}

#[test]
fn nothing_is_left_when_the_edit_is_taken_back() {
    let before = ORDERS.replacen("  Journal.append \"total\"\n", "", 1);
    let query = Query::new(&before);
    assert_eq!(query.errors(), Vec::<String>::new());
    let effects = query.effects("preview");
    assert_eq!(effects.inferred, Some(EffectRow::Pure));
    assert_eq!(effects.requirements, []);
    assert_eq!(effects.unknown, []);
}

#[test]
fn a_requirement_does_not_count_the_calls() {
    let twice = ORDERS.replacen("(show n)\n", "(show n)\n  Journal.append (show n)\n", 1);
    let (once, twice) = (Query::new(ORDERS), Query::new(&twice));
    let (once, twice) = (once.effects("submit"), twice.effects("submit"));
    assert_eq!(once.inferred, twice.inferred);
    assert_eq!(once.declared, twice.declared);
    let paths = |e: &Effects| wanted(e, JOURNAL_NAME).other_paths;
    assert_eq!((paths(&once), paths(&twice)), (1, 2));
}

#[test]
fn a_handled_error_and_a_provided_service_stay_where_they_are_handled() {
    let query = Query::sound(
        "let quiet n = total n catch
  | Full -> 0

let local n = provide Journal ({ append = fun _ -> () }) { total n }

journal_live : Layer none none {Journal}
let journal_live = Layer.succeed Journal { append = fun _ -> () }

let layered n = provide journal_live { total n }

let whole n = quiet n + local n catch
  | _ -> 0
",
    );
    let quiet = query.effects("quiet");
    assert_eq!(handled(&quiet), [(FULL, HandledBy::Catch, true)]);
    assert_eq!(names_of(&quiet), [JOURNAL_NAME]);
    let source = &query
        .fixture
        .sources
        .get(query.fixture.file("App.Orders"))
        .text;
    assert_eq!(text(source, &quiet.handled[0].place), "catch");
    for provided in ["local", "layered"] {
        let effects = query.effects(provided);
        assert_eq!(
            handled(&effects),
            [(JOURNAL_NAME, HandledBy::Provide, true)],
            "{provided}"
        );
        assert_eq!(names_of(&effects), [FULL], "{provided}");
        assert_eq!(
            text(source, &effects.handled[0].place),
            "provide",
            "{provided}"
        );
    }
    let whole = query.effects("whole");
    assert_eq!(names_of(&whole), [JOURNAL_NAME]);
    assert_eq!(
        path(wanted(&whole, JOURNAL_NAME)),
        ["quiet", "total", "Journal.append"]
    );
    assert_eq!(handled(&whole), [(FULL, HandledBy::Catch, true)]);
}

fn names_of(effects: &Effects) -> Vec<&str> {
    let names = effects.requirements.iter();
    names.map(|r| r.effect.name.as_str()).collect()
}

#[test]
fn a_guarded_arm_leaves_the_error() {
    let query = Query::sound(
        "let partly n =
  try total n with
  | Full when n > 0 -> 0
",
    );
    let effects = query.effects("partly");
    assert_eq!(handled(&effects), [(FULL, HandledBy::Try, false)]);
    assert_eq!(path(wanted(&effects, FULL)), ["total", "Journal.append"]);
}

#[test]
fn a_result_a_task_and_a_scope_are_followed() {
    let query = Query::sound(
        "let sure n = result { total n }

let tasked n = task { total n }

let waits n = await (tasked n)

let raises n = if n > 0 then Fail.fail (Broken n) else n

let asks n = (sure n)?
",
    );
    let sure = query.effects("sure");
    assert_eq!(handled(&sure), [(FULL, HandledBy::Result, true)]);
    assert_eq!(names_of(&sure), [JOURNAL_NAME]);
    let waits = query.effects("waits");
    assert_eq!(names_of(&waits), [JOURNAL_NAME, FULL]);
    assert_eq!(
        path(wanted(&waits, FULL)),
        ["tasked", "total", "Journal.append"]
    );
    let raises = query.effects("raises");
    assert_eq!(names_of(&raises), ["App.Journal.Broken"]);
    assert_eq!(path(&raises.requirements[0]), ["fail"]);
    let asks = query.effects("asks");
    assert_eq!(names_of(&asks), [JOURNAL_NAME, FULL]);
    assert_eq!(path(wanted(&asks, FULL)), ["from_result"]);
    assert_eq!(asks.unknown, []);
}

#[test]
fn a_callback_brings_what_it_needs_and_an_open_row_stays_open() {
    let query = Query::sound(
        "let each = List.each Journal.append _

let picked items = List.length (List.map (fun n -> total n + one) items)

let write = Journal.append

let aliased text = J.Journal.append (text ++ \"!\")

apply : forall (r : ServiceRow) (e : ErrorRow). (Int ->{r; e} Int) ->{r; e} Int
let apply f = List.length (List.map f [1])

type alias Sink = { save : Int ->{Journal; Full} Int }

kept : Sink ->{Journal; Full} Int
let kept sink = sink.save 1
",
    );
    for (user, chain) in [
        ("each", vec!["Journal.append"]),
        ("picked", vec!["total", "Journal.append"]),
        ("write", vec!["Journal.append"]),
        ("aliased", vec!["Journal.append"]),
    ] {
        let effects = query.effects(user);
        assert_eq!(path(wanted(&effects, JOURNAL_NAME)), chain, "{user}");
        assert_eq!(effects.unknown, [], "{user}");
    }
    let apply = query.effects("apply");
    assert_eq!(apply.declared, Some(known(&[], &[], &["e", "r"])));
    assert_eq!(apply.inferred, apply.declared);
    assert_eq!(unknown(&apply), [(Reason::Callback, "f")]);
    let kept = query.effects("kept");
    assert_eq!(unknown(&kept), [(Reason::Callback, "save")]);
    assert_eq!(names_of(&kept), [JOURNAL_NAME, FULL]);
    assert_eq!(path(wanted(&kept, FULL)), Vec::<&str>::new());
    assert_eq!(kept.inferred, kept.declared);
}

#[test]
fn mutual_recursion_has_one_path_and_names_each_caller_once() {
    let query = Query::sound(
        "even : Int ->{Journal; Full} Int
let even n = if n < 1 then total n else odd (n - 1)

odd : Int ->{Journal; Full} Int
let odd n = if n < 1 then 0 else even (n - 1)

let start n = odd n + one
",
    );
    let odd = query.effects("odd");
    let journal = wanted(&odd, JOURNAL_NAME);
    assert_eq!(path(journal), ["even", "total", "Journal.append"]);
    assert_eq!(journal.other_paths, 0);
    let impact = query.impact("total", usize::MAX, 40);
    assert_eq!(requiring(&impact), [("even", 1), ("odd", 2), ("start", 3)]);
    assert_eq!(reaching(&impact), []);
    let own = query.impact("odd", usize::MAX, 40);
    assert_eq!(requiring(&own), [("even", 1), ("start", 1)]);
    let used = query.dependencies("odd", 9, 40);
    let used = names(used.dependencies.iter().map(|d| &d.reached.reference));
    assert_eq!(used.iter().filter(|n| **n == "even").count(), 1);
    assert!(!used.contains(&"odd"), "{used:?}");
}

fn requiring(impact: &Impact) -> Vec<(&str, usize)> {
    (impact.requiring.iter())
        .map(|c| (c.reached.reference.name.as_str(), c.reached.distance))
        .collect()
}

fn reaching(impact: &Impact) -> Vec<(&str, usize)> {
    (impact.reaching.iter())
        .map(|c| (c.reached.reference.name.as_str(), c.reached.distance))
        .collect()
}

const CALLERS: &str = "let quiet n = total n catch
  | Full -> 0

let local n = provide Journal ({ append = fun _ -> () }) { total n }

let sealed n = local n catch
  | Full -> 0

let above n = sealed n + quiet n

let far n = sealed n + one
";

#[test]
fn callers_that_require_an_effect_are_apart_from_those_that_reach_it() {
    let query = Query::sound(CALLERS);
    let impact = query.impact("total", usize::MAX, 40);
    assert_eq!(
        requiring(&impact),
        [("local", 1), ("quiet", 1), ("above", 2)]
    );
    let needs = |i: usize| -> Vec<&str> {
        let requires = impact.requiring[i].requires.iter();
        requires.map(|e| e.name.as_str()).collect()
    };
    assert_eq!(needs(0), [FULL]);
    assert_eq!(needs(1), [JOURNAL_NAME]);
    assert_eq!(needs(2), [JOURNAL_NAME]);
    assert_eq!(impact.requiring[2].reached.via.name, "quiet");
    assert_eq!(reaching(&impact), [("sealed", 2), ("far", 3)]);
    let sealed = &impact.reaching[0];
    assert_eq!(sealed.reached.via.name, "local");
    let taken: Vec<_> = (sealed.handled.iter())
        .map(|h| (h.effect.name.as_str(), h.by))
        .collect();
    assert_eq!(taken, [(FULL, HandledBy::Catch)]);
    let source = &query
        .fixture
        .sources
        .get(query.fixture.file("App.Orders"))
        .text;
    assert_eq!(
        text(source, sealed.reached.at.as_ref().expect("a place")),
        "local"
    );
}

#[test]
fn a_service_and_an_error_have_callers_of_their_own() {
    let query = Query::sound(CALLERS);
    let service = query.impact("Journal", usize::MAX, 40);
    assert_eq!(
        requiring(&service),
        [("total", 1), ("quiet", 2), ("above", 3)]
    );
    assert!(reaching(&service).contains(&("local", 1)), "{service:#?}");
    let error = query.impact("Full", usize::MAX, 40);
    assert_eq!(requiring(&error), [("total", 1), ("local", 2)]);
    let quiet = (error.reaching.iter())
        .find(|c| c.reached.reference.name == "quiet")
        .expect("it handles the error");
    assert_eq!(quiet.handled[0].by, HandledBy::Catch);
    let operation = query.impact("Journal.append", usize::MAX, 40);
    assert_eq!(requiring(&operation)[0], ("total", 1));
}

#[test]
fn a_caller_whose_signature_lacks_the_effect_carries_the_conflict() {
    let impact = Query::new(ORDERS).impact("total", usize::MAX, 40);
    assert_eq!(requiring(&impact), [("preview", 1), ("submit", 1)]);
    let conflict = impact.requiring[0].conflict.as_ref().expect("one");
    assert_eq!(text(ORDERS, &conflict.place), "total items");
    assert_eq!(impact.requiring[1].conflict, None);
}

#[test]
fn a_broken_definition_is_unknown_not_pure() {
    let broken = ORDERS.replacen("  List.length items", "  List.length missing", 1);
    let query = Query::new(&broken);
    let total = query.effects("total");
    assert_eq!(total.inferred, Some(EffectRow::Unknown));
    assert_eq!(total.standing, Standing::Unknown);
    assert_eq!(unknown(&total)[0], (Reason::Error, "App.Orders.total"));
    let preview = query.effects("preview");
    assert_eq!(preview.inferred, Some(EffectRow::Unknown));
    assert!(unknown(&preview).contains(&(Reason::Error, "App.Orders.total")));
}

#[test]
fn every_list_is_cut_and_counted() {
    let query = Query::sound(CALLERS);
    let effects = query.limited("above", 1);
    assert_eq!(effects.requirements.len(), 1);
    assert_eq!(effects.requirements[0].path.len(), 1);
    assert_eq!(effects.requirements[0].omitted_path, 2);
    let total = query.limited("total", 1);
    assert_eq!(
        (total.requirements.len(), total.omitted_requirements),
        (1, 1)
    );
    let impact = query.impact("total", usize::MAX, 1);
    assert_eq!((impact.requiring.len(), impact.omitted_requiring), (1, 2));
    assert_eq!((impact.reaching.len(), impact.omitted_reaching), (1, 1));
    let near = query.impact("total", 1, 40);
    assert_eq!((near.requiring.len(), near.omitted_requiring), (2, 1));
    assert_eq!((near.reaching.len(), near.omitted_reaching), (0, 2));
}

#[test]
fn dependencies_go_as_deep_as_asked() {
    let query = Query::sound(CALLERS);
    let one = query.dependencies("above", 1, 40);
    let direct = names(one.dependencies.iter().map(|d| &d.reached.reference));
    assert_eq!(direct, ["quiet", "sealed"]);
    assert!(one.dependencies.iter().all(|d| d.uses > 0));
    let two = query.dependencies("above", 2, 40);
    let local = (two.dependencies.iter())
        .find(|d| d.reached.reference.name == "local")
        .expect("two steps away");
    assert_eq!(
        (local.reached.distance, local.reached.via.name.as_str()),
        (2, "sealed")
    );
    let cut = query.dependencies("above", 1, 1);
    assert_eq!((cut.dependencies.len(), cut.omitted_dependencies), (1, 1));
}

#[test]
fn a_type_has_no_row_and_an_operation_no_body() {
    let query = Query::sound(
        "wire : Int ->{; Full} Int
foreign effect wire from \"./wire.js\" \"wire\"

let sent n = wire n + one
",
    );
    let wire = query.effects("wire");
    assert_eq!((wire.inferred, wire.unknown), (None, Vec::new()));
    let sent = query.effects("sent");
    assert_eq!(path(wanted(&sent, FULL)), ["wire"]);
    let service = query.effects("Journal");
    assert_eq!((service.declared, service.inferred), (None, None));
    let operation = query.effects("Journal.append");
    assert_eq!(
        operation.declared,
        Some(known(&[JOURNAL_NAME], &[FULL], &[]))
    );
    assert_eq!(operation.inferred, None);
    let service = Effect {
        kind: EffectKind::Service,
        name: JOURNAL_NAME.to_owned(),
    };
    assert_eq!(operation.requirements[0].effect, service);
    assert_eq!(operation.requirements[0].path, []);
    assert_eq!(operation.unknown, []);
}
