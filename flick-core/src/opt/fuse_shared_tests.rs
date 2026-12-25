//! One loop for the two folds of a shared list (#2478): what fuses, and what
//! has to stay in two passes.

#[cfg(feature = "native-project")]
use super::fuse_list_tests::go_release_of;
use super::fuse_list_tests::{HEAD, js};
#[cfg(feature = "native-project")]
use super::list_shape_tests::go_fn;
use super::list_shape_tests::{decl, validated};

const STEPS: [&str; 8] = [
    "List.map",
    "List.Core.filter",
    "List.Core.filter_map",
    "List.Core.range",
    "List.Core.zip",
    "List.Core.sum",
    "List.Core.fold_left",
    "List.Search.count_by",
];

/// The optimized IR of `let f <params> =` with `body`.
fn optimized(ty: &str, params: &str, body: &str) -> String {
    let ir = validated(&format!("{HEAD}f : {ty}\nlet f {params} =\n{body}"));
    let line = ir.lines().find(|line| line.starts_with("let f = "));
    line.expect("the function is kept").to_owned()
}

fn loops(js: &str) -> usize {
    js.matches("for (").count() + js.matches("while (").count()
}

/// `f` calls no `List` function for the elements, and its JavaScript has one
/// loop.
fn fuses(ty: &str, params: &str, body: &str) -> String {
    let ir = optimized(ty, params, body);
    for step in STEPS {
        assert!(!ir.contains(step), "{step} stays in:\n{ir}");
    }
    let out = js(&format!("f : {ty}\nlet f {params} =\n{body}"));
    let code = decl(&out, "f").to_owned();
    assert_eq!(loops(&code), 1, "one loop:\n{code}");
    code
}

fn stays(ty: &str, params: &str, body: &str, step: &str) {
    let ir = optimized(ty, params, body);
    assert!(ir.contains(step), "{step} must stay in:\n{ir}");
}

const SUMMARY: &str = "  let prices = List.map (fun x -> x * 2) xs\n  \
                       (List.sum prices, List.count_by (fun x -> x > 100) prices)\n";

#[test]
fn a_sum_and_a_count_share_one_loop_and_map_each_element_once() {
    let code = fuses("List Int -> (Int, Int)", "xs", SUMMARY);
    let mapped = code.matches("Math.imul").count();
    assert_eq!(mapped, 1, "one mapped value:\n{code}");
    #[cfg(feature = "native-project")]
    {
        let go = go_release_of(&format!(
            "{HEAD}f : List Int -> (Int, Int)\nlet f xs =\n{SUMMARY}\n\
             main : Unit ->{{Host.Console; AppError}} Unit\n\
             let main () = Platform.stdout_line (show (f [50, 51, -2]))\n"
        ));
        let body = go_fn(&go, "f");
        assert_eq!(body.matches("for ").count(), 1, "one loop:\n{body}");
        for list in ["ListMap", "make([]", "append("] {
            assert!(!body.contains(list), "{list} in:\n{body}");
        }
    }
}

#[test]
fn the_folds_may_stand_in_neighbouring_lets_and_in_an_operator() {
    fuses(
        "List Int -> Int",
        "xs",
        "  let ys = List.filter (fun x -> x > 0) xs\n  let total = List.sum ys\n  \
         let count = List.length ys\n  if count == 0 then 0 else total / count\n",
    );
    fuses(
        "Int -> Int",
        "n",
        "  let ys = List.map (fun x -> x * x) (List.range 0 n)\n  \
         List.fold_left (fun a x -> a * 31 + x) 7 ys - List.length ys\n",
    );
    fuses(
        "List Int -> { all : Int; large : Int }",
        "xs",
        "  let ys = List.filter_map (fun x -> if x > 0 then Some (x + 1) else None) xs\n  \
         { all = List.length ys; large = List.count_by (fun x -> x > 9) ys }\n",
    );
}

#[test]
fn a_range_and_pairs_are_read_by_both_folds() {
    fuses(
        "Int -> (Int, Int)",
        "n",
        "  let ys = List.range 0 n\n  (List.sum ys, List.length ys)\n",
    );
    fuses(
        "List Int -> List Int -> (Int, Int)",
        "xs ys",
        "  let both = List.zip xs ys\n  \
         (List.fold_left (fun a (x, y) -> a + x * y) 0 both, List.count_by (fun (x, y) -> x < y) both)\n",
    );
}

#[test]
fn one_part_that_can_fail_still_shares_the_loop() {
    let failing = "(fun a x -> a + Int.unsafe_div 100 x)";
    for folds in [
        format!("(List.fold_left {failing} 0 ys, List.length ys)"),
        format!("(List.length ys, List.fold_left {failing} 0 ys)"),
    ] {
        fuses(
            "List Int -> (Int, Int)",
            "xs",
            &format!("  let ys = List.map (fun x -> x - 1) xs\n  {folds}\n"),
        );
    }
    fuses(
        "List Int -> (Int, Int)",
        "xs",
        "  let ys = List.map (fun x -> Int.unsafe_div 100 x) xs\n  (List.sum ys, List.length ys)\n",
    );
}

#[test]
fn two_parts_that_can_fail_keep_their_passes() {
    let ty = "List Int -> (Int, Int)";
    let failing = "(fun a x -> a + Int.unsafe_div 100 x)";
    stays(
        ty,
        "xs",
        &format!(
            "  let ys = List.map (fun x -> x - 1) xs\n  \
             (List.fold_left {failing} 0 ys, List.count_by (fun x -> Int.unsafe_div 9 x > 1) ys)\n"
        ),
        "List.map",
    );
    stays(
        ty,
        "xs",
        &format!(
            "  let ys = List.map (fun x -> Int.unsafe_div 100 x) xs\n  \
             (List.fold_left {failing} 0 ys, List.length ys)\n"
        ),
        "List.map",
    );
    // `spin` may never return, which hides a later failure as a failure does
    stays(
        ty,
        "xs",
        &format!(
            "  let ys = List.map (fun x -> if x == 4 then spin 0 else x) xs\n  \
             (List.fold_left {failing} 0 ys, List.length ys)\n"
        ),
        "List.map",
    );
}

#[test]
fn a_list_with_any_other_use_stays() {
    let mapped = "  let ys = List.map (fun x -> x * 2) xs\n";
    for (ty, rest) in [
        ("(Int, List Int)", "(List.sum ys, ys)"),
        (
            "(Int, Int, Int)",
            "(List.sum ys, List.length ys, List.count_by (fun x -> x > 3) ys)",
        ),
        (
            "(Int, Bool)",
            "(List.sum ys, List.any (fun x -> x > 100) ys)",
        ),
        ("(Int, List Int)", "(List.sum ys, List.take 2 ys)"),
        (
            "(Int, Unit -> Int)",
            "(List.sum ys, fun () -> List.length ys)",
        ),
        ("Int", "if List.sum ys > 9 then List.length ys else 0"),
    ] {
        stays(
            &format!("List Int -> {ty}"),
            "xs",
            &format!("{mapped}  {rest}\n"),
            "List.map",
        );
    }
}

#[test]
fn a_fold_that_needs_an_earlier_value_stays_in_its_pass() {
    stays(
        "List Int -> Int",
        "xs",
        "  let ys = List.map (fun x -> x * 2) xs\n  let total = List.sum ys\n  \
         List.count_by (fun x -> x * 3 > total) ys\n",
        "List.map",
    );
}

#[test]
fn an_effect_between_the_folds_keeps_their_passes() {
    stays(
        "List Int ->{Host.Console} Int",
        "xs",
        "  let ys = List.map (fun x -> x * 2) xs\n  let total = List.sum ys\n  \
         let shown = note total\n  shown + List.length ys\n",
        "List.map",
    );
}

#[test]
fn two_folds_that_match_an_option_build_none_in_the_loop() {
    let code = fuses(
        "List Int -> (Int, Int)",
        "xs",
        "  let ys = List.map (fun x -> if x % 2 == 0 then Some x else None) xs\n  \
         (List.fold_left (fun a y -> match y with | Some x -> a + x | None -> a) 0 ys, \
         List.count_by (fun y -> match y with | Some x -> x > 9 | None -> false) ys)\n",
    );
    assert!(
        !code.contains("Some"),
        "an option for each element:\n{code}"
    );
}
