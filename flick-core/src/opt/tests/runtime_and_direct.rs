//! Direct instance/foreign calls and Flick runtime (`--runtime rt`) release lowering tests.

use std::collections::{BTreeMap, HashMap, HashSet};

use super::{builtin_arity, builtin_generic, release};
use crate::build::builtin_modules;
use crate::codegen::test_options::resolved_by;
use crate::codegen::{
    EffectBridge, Known, Labels, Options, direct_methods, exported_worker_for, js,
};
use crate::effects::{rt_specifier, runtime_specifier};
use crate::ir::lang_items;
use crate::ir::tests::check_text;
use crate::opt::optimize;
use crate::types::builtins;

#[test]
fn known_instances_and_plain_foreigns_are_called_directly() {
    let direct = HashSet::from([(
        "Instances".to_owned(),
        "Show Float".to_owned(),
        "show".to_owned(),
    )]);
    let (mut ir, interface) = check_text(
        "App",
        "module App exposing (label, both)\n\n\
         label : Float -> String\nlet label n = show n\n\n\
         join : String -> String -> String\nforeign pure join from \"./x.mjs\" \"join\"\n\n\
         both : String -> String\nlet both s = join s s\n",
    )
    .expect("lowers");
    optimize(
        &mut ir,
        &|name: &str| interface.exports_value(name),
        &builtin_generic,
        &builtin_arity,
    );
    let lang = lang_items();
    let known = Known::of(&lang);
    let resolved = resolved_by(&ir, &str::to_owned);
    let options = Options {
        builtins: &[],
        paths: None,
        packages: &BTreeMap::new(),
        resolved: &resolved,
        typescript: None,
        release: true,
        workers: &HashMap::new(),
        direct: &direct,
        labels: Labels::default(),
        rt: false,
        effect_bridge: EffectBridge::Absent,
        lang: &known,
        adapter_stubs: None,
        types: None,
        sync_foreigns: None,
    };
    let js = js(&ir, &options).code;
    assert!(js.contains("$m_Instances.$i_Show_Float$show(n)"), "{js}");
    assert!(!js.contains(".show("), "{js}");
    assert!(js.contains("$f_join(s, s)"), "{js}");
}

#[test]
fn derived_and_context_instances_are_called_directly_given_their_dictionaries() {
    // each value is a parameter: the optimizer takes known data apart itself
    let js = release(
        "module App exposing (colored, boxed, given, shown, sized)\n\n\
         import String\n\ntype Color = Red | Green\n  deriving Show\n\n\
         type Box a = Box a\n\n\
         instance Show a => Show (Box a) =\n  let show b =\n    match b with\n    | Box x -> \"[\" ++ show x ++ \"]\"\n\n\
         class Size a =\n  size : a -> Int\n  name : a -> String\n\n\
         instance Size a => Size (Box a) =\n  let size =\n    let base = String.length \"four\"\n    fun _ -> base\n  \
         let name _ = \"box\"\n\n\
         colored : Color -> String\nlet colored c = show c\n\n\
         boxed : Box Color -> String\nlet boxed b = show b\n\n\
         given : Show a => Box a -> String\nlet given b = show b\n\n\
         shown : Show a => a -> String\nlet shown x = show x ++ given (Box x)\n\n\
         sized : Size a => Box a -> String\nlet sized b = name b\n",
    );
    // a derived method, and a written one given the dictionaries of its context
    assert!(js.contains("$i_Show_Color$show(c)"), "{js}");
    // closed application of direct method to a same-module dictionary is hoisted lazily (#1071)
    assert!(js.contains("$show($i_Show_Color)"), "{js}");
    assert!(js.contains("$dm_0$()(b)"), "{js}");
    assert!(js.contains("$show = ($d0) => (b) =>"), "{js}");
    // a constraint's dictionary, also as the context of a known instance
    assert!(js.contains("$d0.show(x)"), "{js}");
    assert!(js.contains("$show($d0)(b)"), "{js}");
    // constrained function gets a worker with leading dictionary (#1071), and a computing instance builds its dict
    assert!(js.contains("given$2($d0,"), "{js}");
    assert!(js.contains("($d0).name)(b)"), "{js}");
}

#[test]
fn a_native_binding_with_a_schema_is_called_directly_on_flicks_runtime() {
    let (mut ir, interface) = check_text(
        "App",
        "module App exposing (both)\n\n\
         wrap : Schema String -> PureCodec Json String\n\
         foreign pure wrap from \"flick:rt\" \"schemaJsonCodec\"\n\n\
         both : Schema String -> PureCodec Json String\nlet both s = wrap s\n",
    )
    .expect("lowers");
    optimize(
        &mut ir,
        &|name: &str| interface.exports_value(name),
        &builtin_generic,
        &builtin_arity,
    );
    let rt = |spec: &str| rt_specifier(spec).expect("a module of the runtime");
    let resolved = resolved_by(&ir, &rt);
    let lang = lang_items();
    let known = Known::of(&lang);
    let options = Options {
        builtins: &[],
        paths: None,
        packages: &BTreeMap::new(),
        resolved: &resolved,
        typescript: None,
        release: true,
        workers: &HashMap::new(),
        direct: &HashSet::new(),
        labels: Labels::default(),
        rt: true,
        effect_bridge: EffectBridge::Available,
        lang: &known,
        adapter_stubs: None,
        types: None,
        sync_foreigns: None,
    };
    // the runtime's own binding takes the schema as it is: no wrapper of its own
    let js = js(&ir, &options).code;
    assert!(js.contains("$f_wrap(s)"), "{js}");
}

/// Release JS on `--runtime rt` using the real built-in worker and direct-method maps.
pub(super) fn release_rt_with_builtins(text: &str) -> String {
    let (mut ir, interface) = check_text("App", text).expect("lowers");
    optimize(
        &mut ir,
        &|name: &str| interface.exports_value(name),
        &builtin_generic,
        &builtin_arity,
    );
    let mut workers = HashMap::new();
    let mut direct = HashSet::new();
    for m in builtin_modules() {
        let Some(iface) = builtins().iter().find(|i| i.module == m.name) else {
            continue;
        };
        let foreign_spec = |spec: &str| runtime_specifier(true, spec);
        for item in &m.items {
            if let Some((name, w)) =
                exported_worker_for(item, &|_| None, true, EffectBridge::Absent, &foreign_spec)
                && iface.exports_runtime_value(name)
            {
                workers.insert((m.name.clone(), name.to_owned()), w);
            }
            for (inst, method) in direct_methods(item) {
                direct.insert((m.name.clone(), inst.to_owned(), method.to_owned()));
            }
        }
    }
    let resolved = resolved_by(&ir, &|spec| runtime_specifier(true, spec));
    let lang = lang_items();
    let known = Known::of(&lang);
    let options = Options {
        builtins: &[],
        paths: None,
        packages: &BTreeMap::new(),
        resolved: &resolved,
        typescript: None,
        release: true,
        workers: &workers,
        direct: &direct,
        labels: Labels::default(),
        rt: true,
        effect_bridge: EffectBridge::Absent,
        lang: &known,
        adapter_stubs: None,
        types: None,
        sync_foreigns: None,
    };
    js(&ir, &options).code
}

#[test]
fn pure_multi_arg_callbacks_call_uncurried_workers_and_stage_lambdas_keep_curried() {
    let js = release_rt_with_builtins(
        "module App exposing (sum, zipped, by_var, partial, staged, reduced)\n\nimport List\nimport HashMap\n\n\
         combine_with : Int -> Int -> Int -> Int\n\
         let combine_with k acc x = acc + x + k\n\n\
         sum : List Int -> Int\n\
         let sum xs = List.fold_left (fun acc x -> acc + x) 0 xs\n\n\
         zipped : List Int -> List Int -> List Int\n\
         let zipped xs ys = List.zip_with ys (fun a b -> a + b) xs\n\n\
         by_var : (Int -> Int -> Int) -> List Int -> Int\n\
         let by_var f xs = List.fold_left f 0 xs\n\n\
         partial : Int -> List Int -> Int\n\
         let partial k xs = List.fold_left (combine_with k) 0 xs\n\n\
         staged : List Int -> Int\n\
         let staged xs =\n\
         \x20 let step = fun acc ->\n\
         \x20   let k = acc + 1\n\
         \x20   fun x -> k + x\n\
         \x20 List.fold_left step 0 xs\n\n\
         reduced : Int -> Int\n\
         let reduced n =\n\
         \x20 let m = HashMap.insert n (n + 1) HashMap.empty\n\
         \x20 HashMap.reduce 0 (fun acc v k -> acc + v + k) m\n",
    );
    assert!(
        js.contains("for (let "),
        "expected inline for loop for pure List.fold_left lambda:\n{js}"
    );
    assert!(
        js.contains("zip_with$u3(ys, (a, b) => a + b | 0, xs)"),
        "expected uncurried zip_with$u3 for pure 2-arg lambda:\n{js}"
    );
    assert!(
        js.contains("fold_left_pure$3(f, 0, xs)"),
        "variable callback must keep curried adapter fold_left_pure$3:\n{js}"
    );
    assert!(
        js.contains("fold_left_pure$3(combine_with(k), 0, xs)"),
        "partial-application callback must keep curried adapter fold_left_pure$3:\n{js}"
    );
    assert!(
        js.contains("fold_left_pure$3(\n    (acc) => {"),
        "stage-computing lambda must keep curried adapter fold_left_pure$3:\n{js}"
    );
    assert!(
        js.contains("reduce$u3(0, (acc, v, k) =>"),
        "expected uncurried reduce$u3 for HashMap.reduce 3-arg lambda:\n{js}"
    );
}

#[test]
fn unboxed_local_list_of_option_prim_skips_some_allocation_while_escaping_keeps_some() {
    let js = release_rt_with_builtins(
        "module App exposing (sum_local, unboxed_local, escape_list)\n\n\
         import List\n\nsum_local : Int -> Int\n\
         let sum_local n =\n\
         \x20 let xs = List.map (fun i -> if i % 2 == 0 then Some i else None) (List.range 0 n)\n\
         \x20 List.fold_left (fun acc o -> match o with | Some x -> acc + x | None -> acc) 0 xs\n\n\
         unboxed_local : List Int -> Int\n\
         let unboxed_local raw =\n\
         \x20 let xs = List.map (fun i -> if i % 2 == 0 then Some i else None) raw\n\
         \x20 let s = List.fold_left (fun acc o -> match o with | Some x -> acc + x | None -> acc) 0 xs\n\
         \x20 s + List.length xs * List.length xs\n\n\
         escape_list : Int -> List (Option Int)\n\
         let escape_list n = List.map (fun i -> if i % 2 == 0 then Some i else None) (List.range 0 n)\n",
    );
    let fused_fn = js
        .split("export const unboxed_local")
        .next()
        .expect("sum_local before unboxed_local");
    assert!(
        !fused_fn.contains("_tag: \"Some\"")
            && !fused_fn.contains("!== null")
            && !fused_fn.contains("=== null"),
        "single-use local List (Option Int) chain must fuse into scalar loop without Some/null:\n{js}"
    );
    let unboxed_fn = js
        .split("export const unboxed_local")
        .nth(1)
        .and_then(|rest| rest.split("export const escape_list").next())
        .expect("unboxed_local body");
    assert!(
        !unboxed_fn.contains("_tag: \"Some\""),
        "non-escaping multi-use local List (Option Int) must unbox without Some wrappers:\n{js}"
    );
    assert!(
        unboxed_fn.contains("!== null") || unboxed_fn.contains("=== null"),
        "non-escaping multi-use local List (Option Int) must branch on null sentinel:\n{js}"
    );
    let escape_fn = js
        .split("export const escape_list")
        .nth(1)
        .expect("escape_list body");
    assert!(
        escape_fn.contains("_tag: \"Some\""),
        "escaping List (Option Int) must retain boxed Some objects:\n{js}"
    );
}

#[test]
fn unboxed_local_list_of_option_prim_from_range_skips_some_allocation() {
    let js = release_rt_with_builtins(
        "module App exposing (unboxed_range)\n\n\
         import List\n\nunboxed_range : Int -> Int\n\
         let unboxed_range n =\n\
         \x20 let xs = List.map (fun i -> if i % 2 == 0 then Some i else None) (List.range 0 n)\n\
         \x20 let s = List.fold_left (fun acc o -> match o with | Some x -> acc + x | None -> acc) 0 xs\n\
         \x20 s + List.length xs * List.length xs\n",
    );
    let body = js
        .split("export const unboxed_range")
        .nth(1)
        .expect("unboxed_range body");
    assert!(
        !body.contains("_tag: \"Some\""),
        "multi-use local List (Option Int) from List.range must unbox without Some wrappers:\n{body}"
    );
    assert!(
        body.contains("!== null") || body.contains("=== null"),
        "multi-use local List (Option Int) from List.range must branch on null sentinel:\n{body}"
    );
    assert!(
        body.contains("new Array("),
        "multi-use local List (Option Int) from List.range must preallocate array:\n{body}"
    );
}

#[test]
fn primitive_list_sort_uses_numeric_helpers_and_custom_ord_stays_dynamic() {
    let js = release_rt_with_builtins(
        "module App exposing (sort_int, sort_float, sort_str, sort_custom)\n\n\
         import List\n\ntype Boxed = Boxed Int\n\
         instance Eq Boxed =\n  let eq a b = match (a, b) with | (Boxed x, Boxed y) -> x == y\n\
         instance Ord Boxed =\n  let compare a b = match (a, b) with | (Boxed x, Boxed y) -> compare y x\n\n\
         sort_int : List Int -> List Int\n\
         let sort_int xs = List.sort xs\n\n\
         sort_float : List Float -> List Float\n\
         let sort_float xs = List.sort xs\n\n\
         sort_str : List String -> List String\n\
         let sort_str xs = List.sort xs\n\n\
         sort_custom : List Boxed -> List Boxed\n\
         let sort_custom xs = List.sort xs\n",
    );
    assert!(
        js.contains("listSortInt(xs)"),
        "expected listSortInt:\n{js}"
    );
    assert!(
        js.contains("listSortFloat(xs)"),
        "expected listSortFloat:\n{js}"
    );
    assert!(
        js.contains("listSortOrd(xs)"),
        "expected listSortOrd for String:\n{js}"
    );
    assert!(
        js.contains("sort$2($i_Ord_Boxed, xs)"),
        "custom Ord must keep constrained worker sort$2 with dynamic dictionary:\n{js}"
    );
}

#[test]
fn hoisted_constant_ctor_and_closed_dict_are_module_constants() {
    let js = release_rt_with_builtins(
        "module App exposing (below, insert_pair)\n\nimport List\nimport HashMap\n\n\
         below : List (Option Int) -> Int\n\
         let below xs = List.count_by (fun o -> compare o (Some 500) == LT) xs\n\n\
         insert_pair : List Int -> Int\n\
         let insert_pair xs =\n\
         \x20 let m = List.fold_left (fun acc i -> HashMap.insert (i, Some i) i acc) HashMap.empty xs\n\
         \x20 HashMap.size m\n",
    );
    assert!(
        js.contains("const $c_0 = { _tag: \"Some\", value: 500 };"),
        "expected hoisted module constant $c_0 for Some 500:\n{js}"
    );
    assert!(
        js.contains("const $dm_0 = /*#__PURE__*/"),
        "expected hoisted direct method $dm_0 for Ord (Option Int):\n{js}"
    );
    assert!(
        js.contains("const $dc_0 = /*#__PURE__*/"),
        "expected hoisted closed dictionary $dc_0 for Hash (Int, Option Int):\n{js}"
    );
    assert!(
        !js.contains("export const $c_0"),
        "$c_0 must be private, not exported:\n{js}"
    );
}

#[test]
fn js_globals_qualify_with_globalthis_when_shadowed_by_module_constructors() {
    let js = release_rt_with_builtins(
        "module App exposing (Val, fmt_int, check_fin, abs_f, map_inc)\n\n\
         import Int\nimport Float\nimport List\n\ntype Val = String String | Number Float | Math Float | Array (List Val)\n\n\
         fmt_int : Int -> String\n\
         let fmt_int n = Int.to_string n\n\n\
         check_fin : Float -> Bool\n\
         let check_fin x = Float.is_finite x\n\n\
         abs_f : Float -> Float\n\
         let abs_f x = Float.abs x\n\n\
         map_inc : List Int -> List Int\n\
         let map_inc xs = List.map (fun x -> x + 1) xs\n",
    );
    assert!(
        js.contains("globalThis.String(n)"),
        "String constructor must not shadow Int.to_string:\n{js}"
    );
    assert!(
        js.contains("globalThis.Number.isFinite(x)"),
        "Number constructor must not shadow Float.is_finite:\n{js}"
    );
    assert!(
        js.contains("globalThis.Math.abs(x)"),
        "Math constructor must not shadow Float.abs:\n{js}"
    );
    assert!(
        js.contains("export const Array$ =") && js.contains("new Array("),
        "Array constructor mangles to Array$ so new Array stays unshadowed:\n{js}"
    );
}

#[test]
fn single_entry_local_tail_loop_inlines_without_closure_and_non_tail_keeps_binding() {
    let js = release_rt_with_builtins(
        "module App exposing (sum_to, tree_count)\n\n\
         sum_to : Int -> Int\n\
         let sum_to n =\n\
         \x20 go : Int -> Int -> Int\n\
         \x20 let go i acc =\n\
         \x20   if i > n then acc else go (i + 1) (acc + i)\n\
         \x20 go 0 0\n\n\
         tree_count : Int -> Int\n\
         let tree_count n =\n\
         \x20 count : Int -> Int\n\
         \x20 let count k =\n\
         \x20   if k <= 1 then 1 else count (k - 1) + count (k - 2)\n\
         \x20 count n\n",
    );
    let sum_fn = js
        .split("export const tree_count")
        .next()
        .expect("sum_to before tree_count");
    assert!(
        sum_fn.contains("for (;;)") && !sum_fn.contains("const go ="),
        "single-entry tail-recursive local loop must inline without allocating a closure:\n{js}"
    );
    let count_fn = js
        .split("export const tree_count")
        .nth(1)
        .expect("tree_count body");
    assert!(
        count_fn.contains("const count ="),
        "non-tail recursive local function must keep its binding:\n{js}"
    );
}

#[test]
fn list_map_over_list_zip_fuses_into_single_indexed_loop() {
    let js = release_rt_with_builtins(
        "module App exposing (diffs)\n\n\
         import List\n\ndiffs : List Int -> List Int -> List Int\n\
         let diffs xs ys = List.map (fun (a, b) -> a - b) (List.zip xs ys)\n",
    );
    assert!(
        js.contains("for (let ") && !js.contains(".zip$2(") && !js.contains(".zip("),
        "List.map over List.zip must fuse into one indexed loop without allocating pair arrays:\n{js}"
    );
}
