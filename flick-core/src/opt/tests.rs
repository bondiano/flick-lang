use std::collections::{BTreeMap, HashMap, HashSet};

use crate::build::builtin_modules;
use crate::codegen::test_options::resolved_by;
use crate::codegen::{EffectBridge, Known, Labels, Options, Worker, js};
use crate::ir::lang_items;
use crate::ir::tests::check_text;
use crate::types::builtins;
use flick_backend_support::opt::Generic;

/// A generic function of a built-in module, as a build offers it.
pub(super) fn builtin_generic(module: &str, name: &str) -> Option<Generic> {
    let ir = builtin_modules().iter().find(|m| m.name == module)?;
    let interface = builtins().iter().find(|i| i.module == module)?;
    super::names_only(ir, name, &|n| interface.exports_value(n))
}

/// A value or method of a built-in module, also one that names what its
/// module keeps, as a build gives the evaluator.
pub(super) fn builtin_definition(module: &str, name: &str) -> Option<Generic> {
    let ir = builtin_modules().iter().find(|m| m.name == module)?;
    super::names_only(ir, name, &|_| true)
}

/// How many arguments a function of a built-in module takes, as a build
/// tells the optimizer.
pub(super) fn builtin_arity(module: &str, name: &str) -> Option<usize> {
    let ir = builtin_modules().iter().find(|m| m.name == module)?;
    (ir.items.iter().filter_map(super::arity)).find_map(|(n, arity)| (n == name).then_some(arity))
}

/// The JS of a self-contained module in the release profile.
pub(super) fn release(text: &str) -> String {
    release_with(text, &HashMap::new())
}

/// The workers `named` by module and value, with their arity.
fn workers(named: &[(&str, &str, usize)]) -> HashMap<(String, String), Worker> {
    (named.iter())
        .map(|&(m, name, n)| {
            (
                (m.to_owned(), name.to_owned()),
                Worker {
                    dicts: 0,
                    arity: n,
                    raw_callbacks: None,
                    layout: None,
                },
            )
        })
        .collect()
}

/// `release` where `workers` names the workers modules export.
pub(super) fn release_with(text: &str, workers: &HashMap<(String, String), Worker>) -> String {
    let (mut ir, interface) = check_text("App", text).expect("lowers");
    super::optimize(
        &mut ir,
        &|name: &str| interface.exports_value(name),
        &builtin_generic,
        &builtin_arity,
    );
    let resolved = resolved_by(&ir, &str::to_owned);
    let lang = lang_items();
    let known = Known::of(&lang);
    let options = Options {
        builtins: &[],
        paths: None,
        packages: &BTreeMap::new(),
        resolved: &resolved,
        typescript: None,
        release: true,
        workers,
        direct: &HashSet::new(),
        labels: Labels::default(),
        rt: false,
        effect_bridge: EffectBridge::Absent,
        lang: &known,
        adapter_stubs: None,
        types: None,
        sync_foreigns: None,
    };
    js(&ir, &options).code
}

#[test]
fn sum_pair_allocates_no_object() {
    let js = release(
        "module App exposing (sum_pair, total)\n\n\
         sum_pair : Float -> Float -> Float\n\
         let sum_pair left right =\n  let pair = { left = left; right = right }\n  pair.left + pair.right\n\n\
         total : Float -> Float\nlet total n = sum_pair n 1\n",
    );
    insta::assert_snapshot!(js);
}

#[test]
fn a_full_application_and_a_partially_applied_value_call_the_worker() {
    let js = release(
        "module App exposing (add, both, inc, staged, first)\n\n\
         add : Float -> Float -> Float\nlet add left right =\n  if left > right then left - right else left + right\n\n\
         both : Float -> Float\nlet both x = add x 2\n\n\
         inc : Float -> Float\nlet inc = add 1\n\n\
         staged : BigInt -> BigInt -> BigInt\n\
         let staged x =\n  let checked = 2n ** x\n  fun y -> checked + y\n\n\
         first : BigInt -> BigInt\nlet first y = staged (-1n) y\n",
    );
    assert!(js.contains("const add$2 = (left, right) =>"), "{js}");
    assert!(
        js.contains("export const both = (x) => add$2(x, 2);"),
        "{js}"
    );
    // `add 1` makes a closure: as a value it is the function it stands for
    assert!(
        js.contains("export const inc = ($eta0) => add$2(1, $eta0);"),
        "{js}"
    );
    // the first stage of `staged` computes: no worker joins its stages
    assert!(!js.contains("staged$2"), "{js}");
    // inlined, the first stage still runs before the second gets its argument
    assert!(js.contains("const checked$i1 = 2n ** (-1n);"), "{js}");
}

#[test]
fn a_canonical_instance_is_called_directly_and_a_witness_stays_chosen() {
    let js = release(
        "module App exposing (..)\n\nimport EqHash\nimport HashSet\n\n\
         type Shape = Circle Int | Square Int\n\n\
         instance Show Shape =\n  let show s =\n    match s with\n    | Circle _ -> \"circle\"\n    | Square _ -> \"square\"\n\n\
         label : Shape -> String\nlet label s = show s\n\n\
         by_size : Shape -> Int\nlet by_size s =\n  match s with\n  | Circle r -> r\n  | Square r -> r\n\n\
         count : List Shape -> Int\n\
         let count shapes =\n  EqHash.with (fun a b -> by_size a == by_size b) by_size (fun witness ->\n    HashSet.size (HashSet.from_list witness shapes)\n  )\n",
    );
    assert!(
        js.contains("export const label = (s) => $i_Show_Shape$show(s);"),
        "{js}"
    );
    assert!(js.contains("$show(s);"), "{js}");
    assert!(js.contains("EqHash.with"), "{js}");
}

#[test]
fn forbidden_transformations_stay_out() {
    let js = release(
        "module App exposing (..)\n\nimport Codec\nimport Schema\n\n\
         type error Boom = Boom String\n\n\
         service Clock =\n  now : Unit ->{} Float\n\n\
         sum : Float -> Float -> Float -> Float\nlet sum a b c = (a + b) + c\n\n\
         zero : Float -> Float\nlet zero x = x * 0\n\n\
         twice : Eff none none Float -> Unit ->{IO} Float\nlet twice t () =\n  let a = await t\n  let b = await t\n  a + b\n\n\
         layers : Unit -> (Layer none none {Clock}, Layer none none {Clock})\n\
         let layers () =\n  (Layer.succeed Clock { now = fun () -> 1 }, Layer.succeed Clock { now = fun () -> 1 })\n\n\
         read : Layer none none {Clock} -> Unit ->{IO} Float\n\
         let read layer () =\n  provide layer {\n    Clock.now ()\n  }\n\n\
         checked : Unknown -> Unit\nlet checked input =\n  let decoded = Codec.decode_result (Codec.json Schema.number) input\n  ()\n",
    );
    // no reassociation (`a + b + c` is `(a + b) + c`), no `x * 0 -> 0`
    assert!(js.contains("a + b + c"), "{js}");
    assert!(js.contains("x * 0"), "{js}");
    // a task runs as often as it is awaited
    assert_eq!(
        js.matches("yield* $m_Prelude.await_eff(t);").count(),
        2,
        "{js}"
    );
    // two layers stay two builds
    assert_eq!(js.matches("Layer.succeed").count(), 2, "{js}");
    // the lookup stays inside `provide`
    let provide = js.find("Layer.run(").expect("provide");
    assert!(js[provide..].contains("operation("), "{js}");
    // a schema check is a call, never dropped for an unused result
    assert!(js.contains("Codec.decode_result"), "{js}");
}

#[test]
fn literal_expressions_fold_with_js_semantics() {
    let js = release(
        "module App exposing (..)\n\n\
         day : Float\nlet day = 60 * 60 * 24\n\n\
         text : String\nlet text = \"Hello, \" ++ \"world\"\n\n\
         sum : Bool\nlet sum = 0.1 + 0.2 == 0.3\n\n\
         minus_zero : Float\nlet minus_zero = 0 * -1\n\n\
         big : BigInt\nlet big = 2n ** 100n\n\n\
         by_zero : BigInt\nlet by_zero = 1n / 0n\n\n\
         rounded : Float\nlet rounded = 2 ** 0.5\n\n\
         pick : Float\nlet pick = if 1 < 2 then 10 else 20\n",
    );
    for expected in [
        "export const day = 86400;",
        "export const text = \"Hello, world\";",
        "export const sum = false;",
        "export const minus_zero = -0;",
        "export const big = 1267650600228229401496703205376n;",
        "export const by_zero = 0n;",
        "export const rounded = 2 ** 0.5;",
        "export const pick = 10;",
    ] {
        assert!(js.contains(expected), "{expected} in\n{js}");
    }
}

#[test]
fn unused_pure_code_is_dropped_and_effects_stay() {
    let js = release(
        "module App exposing (main)\n\nimport Log\n\n\
         helper : Float -> Float\nlet helper x = x * 2 + 1\n\n\
         unused : Float -> Float\nlet unused x = x\n\n\
         main : Unit ->{Log.Log; none} Unit\n\
         let main () =\n  let later = task { Log.info \"never run\" }\n  let ignored = Log.info \"runs\"\n  ignore (helper 2)\n",
    );
    assert!(!js.contains("never run"), "{js}");
    assert!(js.contains("\"runs\""), "{js}");
    assert!(!js.contains("unused"), "{js}");
}

#[test]
fn a_lone_tail_effect_needs_no_generator() {
    let js = release(
        "module App exposing (once, twice, nested)\n\nimport Host\nimport Platform\n\n\
         once : Float ->{Host.Console} Unit\nlet once n = Platform.stdout_line (show n)\n\n\
         twice : Float ->{Host.Console} Unit\n\
         let twice n =\n  Platform.stdout_line (show n)\n  Platform.stdout_line (show n)\n\n\
         nested : Unit ->{Host.Environment, Host.Console} Unit\nlet nested () = Platform.stdout_line (show (Platform.env \"HOME\"))\n",
    );
    // the printer may break the line: whitespace aside
    let squashed: String = js.split_whitespace().collect();
    assert!(
        squashed.contains("exportconstonce=(n)=>Effect.suspend(()=>$m_Platform.stdout_line("),
        "{js}"
    );
    // two steps, or an effect inside the arguments, keep the generator
    assert_eq!(js.matches("Effect.gen(function* () {").count(), 2, "{js}");
}

#[test]
fn exported_workers_take_full_applications_across_modules() {
    let workers = workers(&[("Ui", "div", 2), ("App", "add", 2)]);
    let js = release_with(
        "module App exposing (add, view)\n\nimport Ui exposing (Ui)\n\n\
         add : Float -> Float -> Float\nlet add a b = a + b\n\n\
         view : Unit -> Ui\nlet view () = Ui.div { class_name = \"x\" } []\n",
        &workers,
    );
    assert!(js.contains("export const add$2 = (a, b) =>"), "{js}");
    assert!(
        js.contains("export const add = ($a0) => ($a1) => add$2($a0, $a1);"),
        "{js}"
    );
    assert!(
        js.contains("$m_Ui.div$2({ class_name: \"x\" }, [])"),
        "{js}"
    );
}

#[test]
fn equality_whose_identity_decides_is_strict() {
    let js = release(
        "module App exposing (same)\n\n\
         type Locale = En | Ru\n\n\
         same : String -> Locale -> Float -> Bool -> Bool\n\
         let same s l n b = s == \"a\" && l != Ru && n == 1 && b == true\n",
    );
    assert!(js.contains("s === \"a\" &&"), "{js}");
    assert!(js.contains("&& l._tag !== Ru._tag &&"), "{js}");
    // SameValueZero against a non-NaN Float literal is strict `===` (#1068)
    assert!(js.contains("&& (n === 1) &&"), "{js}");
    assert!(js.contains("&& b === true"), "{js}");
}

#[test]
fn matches_test_each_tag_once_and_skip_the_last_test() {
    let js = release(
        "module App exposing (area, name, make, unit)\n\n\
         type Shape = Circle Float | Rect Float Float | Dot\n\n\
         area : Shape -> Float\n\
         let area s =\n  match s with\n  | Circle r -> r * r\n  | Rect w h -> w * h\n  | Dot -> 0\n\n\
         name : Shape -> String\n\
         let name s =\n  match s with\n  | Circle _ -> \"circle\"\n  | _ -> \"other\"\n\n\
         make : Unit -> Shape\nlet make () = Rect 2 3\n\n\
         unit : Unit -> Float\nlet unit () = area (Rect 2 3)\n",
    );
    // the last arm runs whatever reaches it: three arms, two tests; two, one
    assert_eq!(js.matches("if (s._tag === \"Circle#").count(), 2, "{js}");
    assert_eq!(js.matches("if (s._tag === \"Rect#").count(), 1, "{js}");
    assert!(!js.contains("s._tag === \"Dot#"), "{js}");
    assert!(js.contains("{ _tag: \"Rect#"), "{js}");
    assert!(js.contains("_0: 2, _1: 3 }"), "{js}");
    assert!(js.contains("export const unit = () => 6;"), "{js}");
}

#[test]
fn a_worker_names_each_ignored_parameter_apart() {
    let workers = workers(&[("App", "first", 3)]);
    let js = release_with(
        "module App exposing (first)\n\n\
         first : Float -> String -> Bool -> Float\nlet first n _ _ = n\n",
        &workers,
    );
    assert!(
        js.contains("export const first$3 = (n, $_, $_2) => n;"),
        "{js}"
    );
}

#[test]
fn a_plain_foreign_named_as_a_value_is_defined_in_its_module() {
    let workers = workers(&[("App", "join", 2)]);
    let js = release_with(
        "module App exposing (join, both, pick)\n\n\
         import List\n\njoin : String -> String -> String\nforeign pure join from \"./x.mjs\" \"join\"\n\n\
         upper : String -> String\nforeign pure upper from \"./x.mjs\" \"upper\"\n\n\
         both : List String -> List String\nlet both xs = List.map upper xs\n\n\
         pick : (String -> String -> String)\nlet pick = join\n",
        &workers,
    );
    assert!(js.contains("export const upper = $f_upper;"), "{js}");
    assert!(js.contains("export const join$2 = $f_join;"), "{js}");
    assert!(
        js.contains("export const join = ($a0) => ($a1) => join$2($a0, $a1);"),
        "{js}"
    );
}

#[test]
fn effect_backend_keeps_direct_pure_foreigns_with_schema_values() {
    let js = release(
        "module App exposing (keep, pick)\n\n\
         keep : Schema String -> Schema String\n\
foreign pure keep from \"./x.mjs\" \"keep\"\n\n\
         pick : Schema String -> Schema String\n\
let pick = keep\n",
    );
    assert!(js.contains("export const keep = $f_keep;"), "{js}");
}

mod eval_order;
mod folding;
mod local_arrays;
mod runtime_and_direct;

#[test]
fn a_read_of_a_variable_stays_before_the_assignment_after_it() {
    let js = release(
        "module App exposing (counted)\n\n\
         counted : Int -> (Int, Int)\n\
         let counted n =\n  let mut x = n\n  let before = x\n  x = x + 1\n  (before, x)\n",
    );
    let read = js.find("const before = x;").expect(&js);
    let write = js.find("x = x + 1 | 0;").expect(&js);
    assert!(read < write, "{js}");
    assert!(js.contains("return [before, x];"), "{js}");
}

#[test]
fn an_inlined_function_takes_the_value_a_variable_has_at_the_call() {
    let js = release(
        "module App exposing (made)\n\n\
         keep : Int -> (Unit -> Int)\nlet keep a = fun () -> a\n\n\
         made : Int -> Int\n\
         let made n =\n  let mut x = n\n  let f = keep x\n  x = x + 100\n  f ()\n",
    );
    // the argument is bound where it is read: the closure holds that, not `x`
    assert!(!js.contains("() => x"), "{js}");
    assert!(js.contains("let x = n;"), "{js}");
}

#[test]
fn a_variable_assigned_again_is_no_known_constant() {
    let js = release(
        "module App exposing (constant)\n\n\
         constant : Unit -> Int\nlet constant () =\n  let mut k = 1\n  k = 2\n  k * 10\n",
    );
    assert!(!js.contains("return 10;"), "{js}");
    assert!(js.contains("k = 2;"), "{js}");
}
