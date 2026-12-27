use std::collections::{BTreeMap, HashMap, HashSet};

use super::test_options::resolved_by;
use super::{EffectBridge, Known, Labels, Options, js};
use crate::effects::{effect_specifier, rt_specifier};
use crate::ir::lang_items;
use crate::ir::tests::lower_text;
use crate::project::builtins::builtin_modules;
use crate::types::{Constructor, Rep};

mod layout;
mod statements;

fn compile(text: &str) -> String {
    compile_with(text, false, Labels::default()).code
}

pub(super) fn compile_with(text: &str, release: bool, labels: Labels) -> super::Output {
    emit(text, release, labels, false)
}

/// The code of `text` with TypeScript annotations, in debug.
fn in_typescript(text: &str) -> String {
    emit(text, false, Labels::default(), true).code
}

fn emit(text: &str, release: bool, labels: Labels, typescript: bool) -> super::Output {
    let ir = lower_text("App", text).expect("lowers");
    let packages = BTreeMap::from([("App.Users".to_owned(), "@acme/users".to_owned())]);
    // as a build on Effect has it: a key is the module of the adapter
    let resolved = resolved_by(&ir, &effect_specifier);
    let lang = lang_items();
    let known = Known::of(&lang);
    let untyped = BTreeMap::new();
    let options = Options {
        builtins: &[],
        paths: None,
        packages: &packages,
        resolved: &resolved,
        typescript: typescript.then_some(&untyped),
        release,
        workers: &HashMap::new(),
        direct: &HashSet::new(),
        labels,
        rt: false,
        effect_bridge: EffectBridge::Absent,
        lang: &known,
        adapter_stubs: None,
        types: None,
        sync_foreigns: None,
    };
    js(&ir, &options)
}

/// The code of `text` on Flick's own runtime, in debug.
fn on_rt(text: &str) -> String {
    on_rt_with_bridge(text, EffectBridge::Absent)
}

fn on_rt_with_bridge(text: &str, effect_bridge: EffectBridge) -> String {
    let ir = lower_text("App", text).expect("lowers");
    // as a build on Effect has it: a key is the module of the adapter
    let resolved = resolved_by(&ir, &effect_specifier);
    let lang = lang_items();
    let known = Known::of(&lang);
    let options = Options {
        builtins: &[],
        paths: None,
        packages: &BTreeMap::new(),
        resolved: &resolved,
        typescript: None,
        release: false,
        workers: &HashMap::new(),
        direct: &HashSet::new(),
        labels: Labels::default(),
        rt: true,
        effect_bridge,
        lang: &known,
        adapter_stubs: None,
        types: None,
        sync_foreigns: None,
    };
    js(&ir, &options).code
}

#[test]
fn effect_bridge_converts_the_public_chunks_underlying_core_type() {
    let code = on_rt_with_bridge(
        "module App exposing (convert)\n\nimport Chunk\n\
         convert : Chunk.Chunk Int ->{IO} Chunk.Chunk Int\n\
         foreign effect convert from \"@flick-lang/effect-ts/effect/TxChunk\" \"convert\"\n",
        EffectBridge::Available,
    );
    assert!(code.contains("chunkToEffect"), "{code}");
    assert!(code.contains("chunkFromEffect"), "{code}");
}

#[test]
fn effect_bridge_converts_optional_effect_values_before_unwrapping_them() {
    let code = on_rt_with_bridge(
        "module App exposing (choose)\n\
         choose : Option (Eff none none Int) -> Eff none none Int\n\
         foreign pure choose from \"./bindings.mjs\" \"choose\"\n  optional 0\n",
        EffectBridge::Available,
    );
    let compact: String = code.split_whitespace().collect();
    assert!(
        compact.contains("optionalArg($bridge_optionToEffect("),
        "{code}"
    );
    assert!(compact.contains("$bridge_callEffect("), "{code}");
}

#[test]
fn on_flick_runtime_a_runtime_stage_is_a_generator_and_a_tail_call_is_returned() {
    let code = on_rt(
        "module App exposing (f, g)\n\
         g : Int ->{Async;} Int\n\
         let g n = n\n\
         f : Int ->{Async;} Int\n\
         let f n =\n  let a = g n\n  g a\n",
    );
    assert!(code.contains("function* (n)"), "{code}");
    assert!(code.contains("const a = yield g(n);"), "{code}");
    assert!(code.contains("return g(a);"), "{code}");
    assert!(!code.contains("Effect."), "{code}");
}

#[test]
fn on_flick_runtime_a_jump_of_a_generator_is_a_step_of_the_driver() {
    let code = on_rt(
        "module App exposing (spin)\n\
         spin : Int ->{Async;} Int\n\
         let rec spin n = if n == 0 then 0 else spin (n - 1)\n",
    );
    assert!(code.contains("yield;\n"), "{code}");
    assert!(code.contains("continue;"), "{code}");
}

#[test]
fn top_level_atoms_views_and_actions_are_labelled_by_their_names() {
    let text = "module App.Counter exposing (..)\n\nimport Atom\nimport Action\nimport Ui exposing (plugin ui)\n\
         count : Atom.Writable Float\nlet count = Atom.make 0\n\
         reset : Action.Action Ui.ClickSnapshot\n\
         let reset = Action.exhaust (fun _ -> task { Atom.set count 0 })\n\
         counter : Ui.View Unit\n\
         let counter = Ui.view (fun () -> ui { button { disabled = false; on_click = reset } (text (show (Atom.value count))) })\n\
         start : Float\nlet start = 0\n";
    let labels = |release, labels| {
        let code = compile_with(text, release, labels).code;
        assert_eq!(
            code.contains("$rt.label("),
            labels != Labels::None || !release,
            "{code}"
        );
        // a write's `CallSite` names its definition as data, not as a label
        let code = code.replace("definition: \"App.Counter.reset\"", "");
        ["count", "reset", "counter", "start"]
            .into_iter()
            // a long call breaks after `$rt.label(`
            .filter(|name| code.contains(&format!("\"App.Counter.{name}\"")))
            .collect::<Vec<_>>()
    };
    assert_eq!(labels(false, Labels::None), ["count", "reset", "counter"]);
    assert_eq!(labels(true, Labels::All), ["count", "reset", "counter"]);
    assert_eq!(labels(true, Labels::Components), ["reset", "counter"]);
    assert!(labels(true, Labels::None).is_empty());
    #[cfg(feature = "native-project")]
    {
        let named: Vec<_> = compile_with(text, false, Labels::default())
            .mappings
            .into_iter()
            .filter_map(|(.., name)| name)
            .collect();
        assert_eq!(named, ["count", "reset", "counter", "start"]);
    }
}

/// A label is a mark of the type, which any module may give its own.
#[test]
fn a_value_of_a_type_marked_label_is_labelled_by_its_name() {
    let text = "module App.Gauges exposing (..)\n\
         @label gauge\ntype Gauge = Gauge Float\n\
         type Plain = Plain Float\n\
         level : Gauge\nlet level = Gauge 1\n\
         plain : Plain\nlet plain = Plain 1\n\
         raise : Gauge -> Gauge\nlet raise g = g\n";
    let labelled = |release, labels| {
        let code = compile_with(text, release, labels).code;
        ["level", "plain", "raise"]
            .into_iter()
            .filter(|name| code.contains(&format!("\"App.Gauges.{name}\"")))
            .collect::<Vec<_>>()
    };
    assert_eq!(labelled(false, Labels::None), ["level"]);
    assert_eq!(labelled(true, Labels::All), ["level"]);
    // a release build that keeps the components' alone drops another kind
    assert!(labelled(true, Labels::Components).is_empty());
}

#[test]
fn pure_functions_are_plain_js() {
    let js = compile(
        "module App.Text exposing (..)\n\
         identity : a -> a\nlet identity value = value\n\
         greet : String -> String -> String\nlet greet prefix name = prefix ++ \", \" ++ name\n\
         hello : String -> String\nlet hello = greet \"Hello\"\n\
         with_default : a -> Option a -> a\n\
         let with_default fallback value =\n  match value with\n  | None -> fallback\n  | Some x -> x\n",
    );
    assert!(!js.contains("Effect"), "{js}");
    assert!(!js.contains("yield"), "{js}");
    insta::assert_snapshot!(js);
}

#[test]
fn runtime_stages_yield_only_on_runtime_calls() {
    let js = compile(
        "module App.Users exposing (..)\n\
         import String\ntype alias User = { id : Float; name : String }\n\
         type error NotFound = NotFound Float\n\
         service Users =\n  get : Float ->{none; NotFound} User\n\
         service Log =\n  info : String ->{} Unit\n\
         normalize_name : String -> String\nlet normalize_name name = String.trim name\n\
         load_name : Float ->{Users, Log; NotFound} String\n\
         let load_name id =\n  let user = Users.get id\n  let name = normalize_name user.name\n\n  Log.info name\n\n  name\n",
    );
    insta::assert_snapshot!(js);
    let body = js
        .split("export const load_name")
        .nth(1)
        .expect("load_name");
    assert!(body.contains("Effect.gen(function* ()"), "{body}");
    assert_eq!(body.matches("yield*").count(), 2, "{body}");
}

#[test]
fn constructor_ids_name_package_module_and_type() {
    let js = compile(
        "module App.Users exposing (..)\n\
         type Choice = Some Float | Empty\n",
    );
    // the name, and a hash of package, module, type and name
    let c = |module: &str| Constructor {
        module: module.to_owned(),
        ty: "Choice".to_owned(),
        name: "Some".to_owned(),
        arity: 1,
        rep: Rep::Tagged,
        dicts: 0,
        fields: Vec::new(),
        type_args: Vec::new(),
    };
    let tag = super::tag(&c("App.Users"), Some("@acme/users"));
    assert!(
        tag.starts_with("Some#") && tag.len() == "Some#".len() + 12,
        "{tag}"
    );
    assert!(js.contains(&format!("_tag: \"{tag}\"")), "{js}");
    assert_ne!(tag, super::tag(&c("App.Users"), Some("@acme/other")));
    assert_ne!(tag, super::tag(&c("App.Other"), Some("@acme/users")));
    let native =
        compile("module App.Main exposing (..)\nnative : Option Float\nlet native = Some 1\n");
    assert!(
        native.contains("export const native = /*#__PURE__*/ $rt.some(1);"),
        "{native}"
    );
}

#[test]
fn debug_imports_a_module_by_its_own_name_unless_taken() {
    let js = compile(
        "module App.Main exposing (..)\n\nimport Option\nimport Host\nimport Platform\n\n\
         type Shape = Option Float | Dot\n\n\
         line : Unit ->{Host.Console} Unit\nlet line _ = Platform.stdout_line (show (Option.with_default 0 (Some 1)))\n",
    );
    assert!(js.contains("import * as Platform from"), "{js}");
    assert!(js.contains("Platform.stdout_line("), "{js}");
    // the constructor `Option` keeps the module `Option` apart
    assert!(js.contains("import * as $m_Option from"), "{js}");
    assert!(js.contains("export const line = (_) =>"), "{js}");
}

/// The top-level constant `name` in `js`, up to the next one.
fn export_of<'a>(js: &'a str, name: &str) -> &'a str {
    let start = js
        .find(&format!("const {name} "))
        .unwrap_or_else(|| panic!("no {name} in {js}"));
    let rest = &js[start + 1..];
    let end = [rest.find("\nexport "), rest.find("\nconst ")]
        .into_iter()
        .flatten()
        .min()
        .unwrap_or(rest.len());
    &js[start..start + 1 + end]
}

#[test]
fn release_specializes_closed_type_equality_and_keeps_generic_equals_for_open_and_opaque_types() {
    let closed = compile_with(
        "module App.EqClosed exposing (..)\n\
         type Pair = Pair Float Int\n\
         same_rec : { x : Int; y : Float; label : String } -> { x : Int; y : Float; label : String } -> Bool\n\
         let same_rec a b = a == b\n\
         diff_opt : Option (Option Int) -> Option (Option Int) -> Bool\n\
         let diff_opt a b = a != b\n\
         same_adt : Pair -> Pair -> Bool\n\
         let same_adt a b = a == b\n\
         same_lits : Int -> Int -> Bool\n\
         let same_lits x y = [Some x, None] == [Some y, None]\n",
        true,
        Labels::default(),
    )
    .code;
    assert!(!closed.contains("$rt.equals"), "{closed}");

    let fallback = compile_with(
        "module App.EqFallback exposing (..)\n\nimport HashMap\nimport EqHash\n\
         poly : a -> a -> Bool\n\
         let poly a b = (a, 1) == (b, 1)\n\
         with_map : { m : HashMap.HashMap EqHash.Canonical Int Int; f : Int -> Int } -> { m : HashMap.HashMap EqHash.Canonical Int Int; f : Int -> Int } -> Bool\n\
         let with_map a b = a == b\n\
         with_ref : { r : Ref Int; x : Int } -> { r : Ref Int; x : Int } -> Bool\n\
         let with_ref a b = a == b\n\
         with_fn : { f : Int -> Int; x : Int } -> { f : Int -> Int; x : Int } -> Bool\n\
         let with_fn a b = a == b\n",
        true,
        Labels::default(),
    )
    .code;
    for name in ["poly", "with_map", "with_ref", "with_fn"] {
        let body = export_of(&fallback, name);
        assert!(
            body.contains("$rt.equals"),
            "{name} should use $rt.equals: {body}"
        );
    }
}

#[test]
fn js_keeps_byte_loop_helpers_only_when_a_byte_producer_is_reached() {
    use flick_backend_js::codegen::reachable_builtin_items;
    use flick_backend_support::reach;
    use flick_ir::Lang;

    let modules: Vec<_> = builtin_modules().iter().collect();
    let index = reach::index(&modules);
    let roles = lang_items();
    let lang = Known::of(&roles);
    for (name, needed) in [("bytes_to_seq", true), ("to_list", true), ("empty", false)] {
        let seed = ("Bytes".to_owned(), name.to_owned());
        assert!(index.contains_key(&seed), "{name}");
        let reached = reachable_builtin_items(&modules, &|_| false, &[seed], &lang);
        for role in [Lang::BytesLength, Lang::BytesGetProven] {
            let (module, helper) = lang.get(role).expect("builtin byte operation");
            let key = (module.to_owned(), helper.to_owned());
            assert_eq!(
                reached.items.contains(&index[&key]),
                needed,
                "{name} -> {helper}"
            );
            assert_eq!(
                reached.external_refs.contains(&key),
                needed,
                "{name} -> {helper}"
            );
        }
    }
}

#[test]
fn curried_pure_std_bindings_only_shrink() {
    use flick_ir::{ForeignMode, ItemKind};

    let mut actual: Vec<String> = Vec::new();
    for module in builtin_modules() {
        for item in &module.items {
            let ItemKind::Foreign(f) = &item.kind else {
                continue;
            };
            if f.mode == ForeignMode::Pure
                && f.arity > 0
                && f.arity < f.stages.len()
                && f.stages.iter().all(|&runtime| !runtime)
            {
                actual.push(format!(
                    "{}.{} ({}/{})",
                    module.name,
                    f.name,
                    f.arity,
                    f.stages.len()
                ));
            }
        }
    }
    actual.sort();
    for converted in [
        "String.",
        "Instances.",
        "List.Search.",
        "List.Slice.",
        "List.Transform.",
        "NonEmpty.",
        "Float.",
        "BigInt.",
        "Bool.",
        "Hash.",
        "Option.",
        "Result.",
        "RegExp.",
    ] {
        // List.Transform keeps 2 flick:Iterable bindings (`filter_map_while`, `repeat`).
        let unexpected: Vec<&String> = actual
            .iter()
            .filter(|entry| {
                entry.starts_with(converted)
                    && !matches!(
                        entry.as_str(),
                        "List.Transform.filter_map_while (1/2)" | "List.Transform.repeat_all (1/2)"
                    )
            })
            .collect();
        assert!(
            unexpected.is_empty(),
            "converted std module `{converted}` still has curried pure bindings: {unexpected:?}"
        );
    }
    let allowed: Vec<&str> = include_str!("tests/curried_std_bindings.txt")
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .collect();
    let added: Vec<&str> = actual
        .iter()
        .map(String::as_str)
        .filter(|entry| !allowed.contains(entry))
        .collect();
    let removed: Vec<&str> = allowed
        .iter()
        .copied()
        .filter(|entry| !actual.iter().any(|a| a == entry))
        .collect();
    assert!(
        added.is_empty() && removed.is_empty(),
        "curried pure std bindings list changed (update flick-core/src/codegen/tests/curried_std_bindings.txt only when shrinking):\nadded ({}): {added:#?}\nremoved ({}): {removed:#?}",
        added.len(),
        removed.len()
    );
}

include!("tests/tail_calls_and_bridge.rs");
