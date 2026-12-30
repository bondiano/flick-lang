//! IR, JS, and Go tests for `List` combinator fusion outside `for` (#1053).

use std::collections::{BTreeMap, HashMap, HashSet};

use super::eval_primitives_tests::emit_js_with_reviewed_primitives;
#[cfg(feature = "native-project")]
use super::list_shape_tests::go_fn;
use super::list_shape_tests::{decl, validated};
use super::tests::{builtin_arity, builtin_generic};
use crate::build::builtin_modules;
use crate::codegen::test_options::resolved_by;
use crate::codegen::{
    EffectBridge, Known, Labels, Options, direct_methods, exported_worker_for, js as emit_js,
};
use crate::effects::runtime_specifier;
use crate::ir::lang_items;
use crate::ir::tests::check_text;
use crate::types::builtins;
use flick_backend_support::opt::eval::{EvalConfig, ReviewedPrimitives};

pub(super) const HEAD: &str = "module App exposing (..)\n\nimport Host\nimport Platform\nimport Int\nimport List\n\ntype error Boom = Boom String\n\n\
note : Int ->{Host.Console} Int\nlet note n =\n  Platform.stdout_line (show n)\n  n\n\n\
boom : String ->{; Boom} Int\nlet boom label = Fail.fail (Boom label)\n\n\
spin : Int -> Int\nlet spin n = spin n\n\n";

fn js_prims() -> ReviewedPrimitives {
    let table = lang_items();
    let known = Known::of(&table);
    ReviewedPrimitives::for_js(
        builtin_modules(),
        &|_| true,
        &known,
        false,
        EffectBridge::Absent,
        &|_, _| None,
    )
}

pub(super) fn js(decls: &str) -> String {
    emit_js_with_reviewed_primitives(&format!("{HEAD}{decls}"), &EvalConfig::default()).0
}

fn js_rt_release(text: &str) -> String {
    let (mut ir, interface) = check_text("App", text).expect("lowers");
    super::optimize_with_primitives(
        &mut ir,
        &|name: &str| interface.exports_value(name),
        &builtin_generic,
        &builtin_arity,
        &js_prims(),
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
    emit_js(&ir, &options).code
}

#[cfg(feature = "native-project")]
pub(super) fn go_release_of(text: &str) -> String {
    use crate::build::go::bindings;
    use crate::codegen::go;
    use crate::ir::Module;

    let (mut ir, interface) = check_text("App", text).expect("lowers");
    let table = lang_items();
    let known = Known::of(&table);
    let go_bindings = bindings();
    let prims = ReviewedPrimitives::build(builtin_modules(), &|_| true, &known, &|m, f, p| {
        go_bindings.allows_primitive(m, f, p)
    });
    super::optimize_with_primitives(
        &mut ir,
        &|name: &str| interface.exports_value(name),
        &builtin_generic,
        &builtin_arity,
        &prims,
    );
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let out = go::go_release(&go::Input {
        own: &[&ir],
        builtins: &builtins,
        entry: &ir.name,
        suites: &[],
        test: false,
        paths: &BTreeMap::new(),
        lines: &[],
        sources: &[],
        foreign: &BTreeMap::new(),
        bindings: go_bindings,
        lang: &known,
    });
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    (out.files.into_iter())
        .find_map(|(name, code)| name.ends_with("m_App.go").then_some(code))
        .expect("m_App.go")
}

#[test]
fn list_range_map_filter_fold_allocates_zero_intermediate_lists() {
    let src = "\
sum_triples : Int -> Int\n\
let sum_triples n = List.fold_left (fun a x -> a + x) 0 (List.filter (fun x -> x % 2 == 0) (List.map (fun i -> i * 3) (List.range 0 n)))\n";
    let ir = validated(&format!("{HEAD}{src}"));
    for forbidden in [
        "List.Core.range",
        "List.Core.map",
        "List.Core.filter",
        "List.Core.fold_left",
        "Cons(",
    ] {
        assert!(
            !ir.contains(forbidden),
            "unexpected {forbidden} in IR:\n{ir}"
        );
    }
    let out = js(src);
    let body = decl(&out, "sum_triples");
    for forbidden in ["range", "map", "filter", "fold_left", "Cons"] {
        assert!(
            !body.contains(forbidden),
            "unexpected {forbidden} in JS:\n{body}"
        );
    }
    assert!(body.contains("while (") || body.contains("for ("), "{body}");
    #[cfg(feature = "native-project")]
    {
        let go_out = go_release_of(&format!(
            "{HEAD}{src}\nmain : Unit ->{{Host.Console; AppError}} Unit\n\
             let main () = Platform.stdout_line (show (sum_triples 10))\n"
        ));
        let go_body = go_fn(&go_out, "sum_triples");
        for forbidden in [
            "ListRange",
            "ListMap",
            "ListFilter",
            "ListFold",
            "make([]",
            "append(",
        ] {
            assert!(
                !go_body.contains(forbidden),
                "unexpected {forbidden} in Go:\n{go_body}"
            );
        }
    }
}

#[test]
fn list_throwing_map_and_throwing_filter_preserve_debug_order() {
    let src = "\
both_throw : List Int -> List Int\n\
let both_throw xs = List.filter (fun x -> Int.unsafe_div 1 x == 0) (List.map (fun x -> Int.unsafe_div 1 (x - 1)) xs)\n\n\
total_fold_over_throwing_map : List Int -> Int\n\
let total_fold_over_throwing_map xs = List.fold_left (fun a x -> a + x) 0 (List.map (fun x -> Int.unsafe_div 10 x) xs)\n";
    let ir = validated(&format!("{HEAD}{src}"));
    assert!(
        ir.contains("List.map") && ir.contains("List.Core.filter"),
        "expected throwing-map + throwing-filter not to fuse in IR:\n{ir}"
    );
    let out = js(src);
    let both = decl(&out, "both_throw");
    assert!(
        both.contains("map") && both.contains("filter"),
        "expected intermediate list preserved in JS:\n{both}"
    );
    let fold_map = decl(&out, "total_fold_over_throwing_map");
    assert!(
        !fold_map.contains("fold_left") && !fold_map.contains("map("),
        "expected total fold over throwing map to fuse:\n{fold_map}"
    );
}

#[test]
fn list_any_stops_calling_map_on_first_match() {
    let total_src = "\
any_mapped_total : List Int -> Bool\n\
let any_mapped_total xs = List.any (fun x -> x > 10) (List.map (fun i -> i * 5 + 1) xs)\n";
    let div_src = "\
any_mapped_diverging : List Int -> Bool\n\
let any_mapped_diverging xs = List.any (fun x -> x > 10) (List.map (fun i -> if i == 4 then spin 0 else i * 5) xs)\n";
    let ir_total = validated(&format!("{HEAD}{total_src}"));
    for forbidden in ["List.Core.any", "List.map", "Cons("] {
        assert!(
            !ir_total.contains(forbidden),
            "unexpected {forbidden} in fused IR:\n{ir_total}"
        );
    }
    let ir_div = validated(&format!("{HEAD}{div_src}"));
    assert!(
        ir_div.contains("List.Core.any") && ir_div.contains("List.map"),
        "expected strict diverging map not to fuse before short-circuiting any:\n{ir_div}"
    );
    let total_out = js(total_src);
    let total_js = decl(&total_out, "any_mapped_total");
    assert!(
        !total_js.contains("listMap")
            && !total_js.contains("listAny")
            && !total_js.contains("List_"),
        "expected fused loop for total map + any:\n{total_js}"
    );
    assert!(
        total_js.contains("return true") || total_js.contains("break"),
        "expected early short-circuit in fused List.any over List.map:\n{total_js}"
    );
    let div_out = js(div_src);
    let div_js = decl(&div_out, "any_mapped_diverging");
    assert!(
        div_js.contains("map") && div_js.contains("any"),
        "expected strict diverging map not to fuse before short-circuiting any:\n{div_js}"
    );
}

#[test]
fn list_that_escapes_is_not_fused_and_single_use_let_chain_fuses() {
    let src = "\
escaping_map : List Int -> (Int, List Int)\n\
let escaping_map xs =\n  let ys = List.map (fun i -> i + 1) xs\n  (List.sum ys, ys)\n\n\
single_let_chain : List Int -> Int\n\
let single_let_chain xs =\n  let ys = List.map (fun i -> i + 1) xs\n  let zs = List.filter (fun x -> x > 0) ys\n  List.sum zs\n";
    let ir = validated(&format!("{HEAD}{src}"));
    assert!(
        ir.contains("List.map"),
        "a list that escapes must stay:\n{ir}"
    );
    assert!(
        !ir.contains("List.Core.filter"),
        "single-use filter+sum should fuse in IR:\n{ir}"
    );
    let out = js(src);
    let escaping = decl(&out, "escaping_map");
    assert!(
        escaping.contains("map"),
        "a list that escapes must remain in JS:\n{escaping}"
    );
    let single = decl(&out, "single_let_chain");
    for forbidden in ["map", "filter", "sum", "Cons("] {
        assert!(
            !single.contains(forbidden),
            "unexpected {forbidden} in single-use let chain JS:\n{single}"
        );
    }
}

#[test]
fn list_combinators_filter_map_take_all_count_by_validate() {
    let src = "\
keep_even_plus_one : Int -> List Int\n\
let keep_even_plus_one n = List.filter_map (fun x -> if x % 2 == 0 then Some (x + 1) else None) (List.range 0 n)\n\n\
take_len : Int -> Int\n\
let take_len n = List.length (List.take 5 (List.map (fun i -> i * 2) (List.range 0 n)))\n\n\
all_pos_count : Int -> (Bool, Int)\n\
let all_pos_count n =\n  let b = List.all (fun x -> x > 0) (List.map (fun i -> i + 1) (List.range 0 n))\n  let c = List.count_by (fun x -> x % 3 == 0) (List.range 0 n)\n  (b, c)\n";
    let ir = validated(&format!("{HEAD}{src}"));
    for forbidden in [
        "List.Core.range",
        "List.Core.map",
        "List.Core.filter_map",
        "List.Core.take",
        "List.Core.length",
        "List.Core.all",
        "List.Search.count_by",
    ] {
        assert!(
            !ir.contains(forbidden),
            "unexpected {forbidden} in IR:\n{ir}"
        );
    }
}

#[test]
fn list_map_over_range_preallocates_array_in_js_and_slice_in_go() {
    let src = "show_range : Int -> List String\n\
               let show_range n = List.map (fun i -> show (i * 7)) (List.range 0 n)\n";
    let js_out = js_rt_release(&format!("{HEAD}{src}"));
    let js_body = decl(&js_out, "show_range");
    assert!(
        js_body.contains("new Array(") && !js_body.contains(".push("),
        "expected JS rt release to preallocate with new Array(...) and avoid .push(...):\n{js_body}"
    );
    #[cfg(feature = "native-project")]
    {
        let go_out = go_release_of(&format!(
            "{HEAD}{src}\nmain : Unit ->{{Host.Console; AppError}} Unit\n\
             let main () = Platform.stdout_line (show (show_range 5))\n"
        ));
        let go_body = go_fn(&go_out, "show_range");
        assert!(
            go_body.contains("make([]string") && !go_body.contains("ListRangeSlice"),
            "expected Go release to preallocate make([]string, ...) without ListRangeSlice:\n{go_body}"
        );
    }
}

#[test]
fn piped_range_map_and_fold_preserve_js_release_eval_order() {
    let js = js_rt_release(
        "module App exposing (inline_map_range, piped_map_range_cb, unpiped_map_piped_range_cb, piped_fold_inline, unpiped_fold_piped_inline, piped_fold_rt, unboxed_map_range)\n\n\
         import List\n\n\
         note : String -> a -> a\n\
         foreign pure note from \"./x.mjs\" \"note\"\n\n\
         inline_map_range : Unit -> List Int\n\
         let inline_map_range () = List.map (fun i -> i * 2) (note \"hi\" 5 |> List.range (note \"lo\" 1))\n\n\
         piped_map_range_cb : Unit -> List Int\n\
         let piped_map_range_cb () = (note \"hi\" 5 |> List.range (note \"lo\" 1)) |> List.map (note \"cb\" (fun i -> i * 2))\n\n\
         unpiped_map_piped_range_cb : Unit -> List Int\n\
         let unpiped_map_piped_range_cb () = List.map (note \"cb\" (fun i -> i * 2)) (note \"hi\" 5 |> List.range (note \"lo\" 1))\n\n\
         piped_fold_inline : Unit -> Int\n\
         let piped_fold_inline () = (note \"hi\" 5 |> List.range (note \"lo\" 1)) |> List.fold_left (fun acc i -> acc + i) (note \"init\" 0)\n\n\
         unpiped_fold_piped_inline : Unit -> Int\n\
         let unpiped_fold_piped_inline () = List.fold_left (fun acc i -> acc + i) (note \"init\" 0) (note \"hi\" 5 |> List.range (note \"lo\" 1))\n\n\
         piped_fold_rt : Unit -> Option Int\n\
         let piped_fold_rt () = (note \"hi\" 5 |> List.range (note \"lo\" 1)) |> List.fold_left (fun acc i ->\n  let x = (if i > 0 then Some i else None)?\n  Some (acc? + x)) (note \"init\" (Some 0))\n\n\
         unboxed_map_range : Unit -> Int\n\
         let unboxed_map_range () =\n\
         \x20 let xs = List.map (fun i -> if i % 2 == 0 then Some i else None) (note \"hi\" 5 |> List.range (note \"lo\" 1))\n\
         \x20 List.fold_left (fun acc o -> match o with | Some x -> acc + x | None -> acc) 0 xs + List.length xs\n",
    );
    let assert_order = |name: &str, body: &str, labels: &[&str]| {
        let mut last = 0;
        for &label in labels {
            let needle = format!("note$2(\"{label}\"");
            let alt = format!("$f_note(\"{label}\"");
            let rel = body[last..]
                .find(&needle)
                .or_else(|| body[last..].find(&alt))
                .unwrap_or_else(|| {
                    panic!("{name}: missing {needle} or {alt} after offset {last} in:\n{body}")
                });
            last += rel + label.len();
        }
    };

    let b1 = decl(&js, "inline_map_range");
    assert!(b1.contains("for (let "), "{b1}");
    assert_order("inline_map_range", b1, &["hi", "lo"]);

    let b2 = decl(&js, "piped_map_range_cb");
    assert!(b2.contains("listMapRange("), "{b2}");
    assert_order("piped_map_range_cb", b2, &["hi", "lo", "cb"]);

    let b3 = decl(&js, "unpiped_map_piped_range_cb");
    assert!(b3.contains("listMapRange("), "{b3}");
    assert_order("unpiped_map_piped_range_cb", b3, &["cb", "hi", "lo"]);

    let b4 = decl(&js, "piped_fold_inline");
    assert!(b4.contains("for (let "), "{b4}");
    assert_order("piped_fold_inline", b4, &["hi", "lo", "init"]);

    let b5 = decl(&js, "unpiped_fold_piped_inline");
    assert!(b5.contains("for (let "), "{b5}");
    assert_order("unpiped_fold_piped_inline", b5, &["init", "hi", "lo"]);

    let b6 = decl(&js, "piped_fold_rt");
    assert!(b6.contains("listFoldRange("), "{b6}");
    assert_order("piped_fold_rt", b6, &["hi", "lo", "init"]);

    let b7 = decl(&js, "unboxed_map_range");
    assert!(!b7.contains("_tag: \"Some\""), "{b7}");
    assert_order("unboxed_map_range", b7, &["hi", "lo"]);
}
