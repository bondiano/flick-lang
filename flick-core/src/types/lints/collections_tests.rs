use crate::diagnostics::{Code, codes};
use crate::types::lint_tests::{HEAD, assert_fix, assert_fix_allowing, check, fixed};

/// T097 left on a `fun` argument: as a section it would come back from these
/// fixes in a second pair of parentheses, and T047 would not see it as total.
const FUN_ARGUMENT: &[Code] = &[codes::T097];

const NUMS: &str = "f : List Float -> Option Float\n";
const ANY: &str = "f : List Float -> Bool\n";

#[test]
fn the_head_of_a_filter_is_find() {
    assert_fix_allowing(
        &format!("{NUMS}let f xs = List.head (List.filter (fun x -> x > 1) xs)\n"),
        "FLICK-T047",
        &format!("{NUMS}let f xs = List.find (fun x -> x > 1) xs\n"),
        FUN_ARGUMENT,
    );
    assert_fix_allowing(
        &format!("{NUMS}let f xs = xs |> List.filter (fun x -> x > 1) |> List.head\n"),
        "FLICK-T047",
        &format!("{NUMS}let f xs = List.find (fun x -> x > 1) xs\n"),
        FUN_ARGUMENT,
    );
}

#[test]
fn a_filtered_length_against_zero_is_any() {
    assert_fix_allowing(
        &format!("{ANY}let f xs = List.length (List.filter (fun x -> x > 1) xs) > 0\n"),
        "FLICK-T048",
        &format!("{ANY}let f xs = List.any (fun x -> x > 1) xs\n"),
        FUN_ARGUMENT,
    );
    assert_fix_allowing(
        &format!("{ANY}let f xs = List.length (List.filter (fun x -> x > 1) xs) == 0\n"),
        "FLICK-T048",
        &format!("{ANY}let f xs = not (List.any (fun x -> x > 1) xs)\n"),
        FUN_ARGUMENT,
    );
}

#[test]
fn a_length_against_zero_is_is_empty() {
    assert_fix(
        &format!("{ANY}let f xs = List.length xs == 0\n"),
        "FLICK-T049",
        &format!("{ANY}let f xs = List.is_empty xs\n"),
    );
    assert_fix(
        &format!("{ANY}let f xs = List.length xs >= 1\n"),
        "FLICK-T049",
        &format!("{ANY}let f xs = not (List.is_empty xs)\n"),
    );
    let two = format!("{HEAD}{ANY}let f xs = List.length xs == 2\n");
    assert_eq!(fixed(&two, "FLICK-T049"), None);
}

#[test]
fn concat_of_map_is_flat_map() {
    assert_fix_allowing(
        "f : List Float -> List Float\nlet f xs = List.concat (List.map (fun x -> [x, x]) xs)\n",
        "FLICK-T050",
        "f : List Float -> List Float\nlet f xs = List.flat_map (fun x -> [x, x]) xs\n",
        FUN_ARGUMENT,
    );
}

#[test]
fn an_option_match_with_a_default_is_with_default() {
    assert_fix(
        "f : Option Float -> Float\nlet f o = match o with\n  | Some x -> x\n  | None -> 0\n",
        "FLICK-T051",
        "f : Option Float -> Float\nlet f o = Option.with_default 0 o\n",
    );
    let used = format!(
        "{HEAD}f : Option Float -> Float\nlet f o = match o with\n  | Some x -> x + 1\n  | None -> 0\n"
    );
    assert_eq!(fixed(&used, "FLICK-T051"), None);
}

#[test]
fn option_default_does_not_move_a_mutable_read_before_the_scrutinee() {
    let text = format!(
        "{HEAD}f : Unit -> Int\nlet f () =\n  let mut fallback = 0\n  match (loop {{ fallback = 1; break None }}) with\n  | Some value -> value\n  | None -> fallback\n"
    );
    assert_eq!(fixed(&text, "FLICK-T051"), None);
}

#[test]
fn option_default_rejects_effectful_or_non_trivial_field_receivers() {
    // Issue #1208: `(fallback ()).value` must not be eagerly evaluated by `Option.with_default`.
    let cases = [
        // Effectful call as field receiver
        "fallback : Unit ->{Host.Console} { value : Int }\nlet fallback () =\n  Platform.stdout_line \"fallback ran\"\n  { value = 2 }\npick : Option Int ->{Host.Console} Int\nlet pick opt =\n  match opt with\n  | Some x -> x\n  | None -> (fallback ()).value\n",
        // Pure function call as nested field receiver
        "make : Unit -> { inner : { value : Int } }\nlet make () = { inner = { value = 2 } }\npick : Option Int -> Int\nlet pick opt =\n  match opt with\n  | Some x -> x\n  | None -> ((make ()).inner).value\n",
        // Early-returning `?` in field receiver
        "pick : Option { value : Int } -> Option Int -> Option Int\nlet pick r opt =\n  let v =\n    match opt with\n    | Some x -> x\n    | None -> r?.value\n  Some v\n",
        // Mutable local as field receiver
        "pick : Option Int -> Int\nlet pick opt =\n  let mut r = { value = 0 }\n  r = { value = 1 }\n  match opt with\n  | Some x -> x\n  | None -> r.value\n",
        // Record expression containing a call as field receiver
        "make : Unit -> Int\nlet make () = 2\npick : Option Int -> Int\nlet pick opt =\n  match opt with\n  | Some x -> x\n  | None -> ({ value = make () }).value\n",
    ];
    for body in cases {
        let text = format!("{HEAD}{body}");
        assert!(
            !check(&text).iter().any(|d| d.code == codes::T051),
            "T051 must not fire on:\n{body}"
        );
        assert_eq!(fixed(&text, "FLICK-T051"), None, "{body}");
    }
}

#[test]
fn option_default_keeps_safe_fix_for_pure_local_and_field_fallbacks() {
    assert_fix(
        "pick : Int -> Option Int -> Int\nlet pick fallback opt =\n  match opt with\n  | Some x -> x\n  | None -> fallback\n",
        "FLICK-T051",
        "pick : Int -> Option Int -> Int\nlet pick fallback opt =\n  Option.with_default fallback opt\n",
    );
    assert_fix(
        "pick : { value : Int } -> Option Int -> Int\nlet pick r opt =\n  match opt with\n  | Some x -> x\n  | None -> r.value\n",
        "FLICK-T051",
        "pick : { value : Int } -> Option Int -> Int\nlet pick r opt =\n  Option.with_default r.value opt\n",
    );
    assert_fix(
        "pick : { inner : { value : Int } } -> Option Int -> Int\nlet pick r opt =\n  match opt with\n  | Some x -> x\n  | None -> r.inner.value\n",
        "FLICK-T051",
        "pick : { inner : { value : Int } } -> Option Int -> Int\nlet pick r opt =\n  Option.with_default r.inner.value opt\n",
    );
}

#[test]
fn t047_marks_fix_unsafe_for_partial_or_opaque_predicates() {
    // Issue #1222: `List.find` short-circuits, so rewriting `List.head (List.filter p xs)`
    // can hide assertion failures / defects in `p` on later elements.
    let cases = [
        // Named partial predicate (exact #1222 reproducer)
        "only_first : Option Int -> Bool\nlet only_first item =\n  let assert Some n = item as \"missing\"\n  n == 1\nfirst : List (Option Int) -> Option (Option Int)\nlet first items = List.head (List.filter only_first items)\n",
        // Piped form with named predicate
        "only_first : Option Int -> Bool\nlet only_first item =\n  let assert Some n = item as \"missing\"\n  n == 1\nfirst : List (Option Int) -> Option (Option Int)\nlet first items = items |> List.filter only_first |> List.head\n",
        // Inline lambda containing `let assert`
        "first : List (Option Int) -> Option (Option Int)\nlet first items = List.head (List.filter (fun item ->\n  let assert Some n = item as \"missing\"\n  n == 1\n) items)\n",
        // Inline lambda containing `todo`
        "first : List Int -> Option Int\nlet first items = List.head (List.filter (fun _ -> todo) items)\n",
        // Inline lambda calling a partial function
        "first : List Int -> Option Int\nlet first items = List.head (List.filter (fun n -> Int.unsafe_div 10 n > 1) items)\n",
    ];
    for body in cases {
        let text = format!("{HEAD}{body}");
        let diagnostics = check(&text);
        let warning = diagnostics
            .iter()
            .find(|d| d.code == codes::T047)
            .unwrap_or_else(|| panic!("expected T047 warning on:\n{body}"));
        assert!(
            !warning.fixes.is_empty(),
            "T047 should still offer an opt-in suggestion on:\n{body}"
        );
        assert!(
            warning.fixes.iter().all(|f| !f.safe),
            "T047 fix must NOT be marked safe for non-total predicate:\n{body}\n{:?}",
            warning.fixes
        );
    }
}

#[test]
fn t047_keeps_safe_fix_for_provably_total_predicates() {
    for (body, want) in [
        (
            "first : List Int -> Option Int\nlet first xs = List.head (List.filter (fun x -> x > 1) xs)\n",
            "first : List Int -> Option Int\nlet first xs = List.find (fun x -> x > 1) xs\n",
        ),
        (
            "first : List { active : Bool } -> Option { active : Bool }\nlet first xs = List.head (List.filter .active xs)\n",
            "first : List { active : Bool } -> Option { active : Bool }\nlet first xs = List.find .active xs\n",
        ),
    ] {
        let text = format!("{HEAD}{body}");
        let diagnostics = check(&text);
        let warning = diagnostics
            .iter()
            .find(|d| d.code == codes::T047)
            .unwrap_or_else(|| panic!("expected T047 warning on:\n{body}"));
        assert!(
            warning.fixes.iter().any(|f| f.safe),
            "T047 fix should stay safe for provably total predicate:\n{body}"
        );
        assert_fix_allowing(body, "FLICK-T047", want, FUN_ARGUMENT);
    }
}

fn assert_clean_fix(body: &str, code: &str, want: &str) {
    assert_clean_fix_allowing(body, code, want, &[]);
}

/// [`assert_clean_fix`], allowing the diagnostics coded `allowed`.
fn assert_clean_fix_allowing(body: &str, code: &str, want: &str, allowed: &[Code]) {
    let text = format!("{HEAD}{body}");
    let out = fixed(&text, code).unwrap_or_else(|| panic!("no {code} fix for:\n{body}"));
    assert_eq!(out, format!("{HEAD}{want}"));
    let mut diagnostics = check(&out);
    diagnostics.retain(|d| !allowed.contains(&d.code));
    assert!(
        diagnostics.is_empty(),
        "expected zero diagnostics after {code} fix:\n{out}\ngot: {diagnostics:?}"
    );
}

#[test]
fn t051_parenthesizes_application_and_compound_scrutinees_only_when_needed() {
    // Issue #1223: application scrutinee `get_value n` must be parenthesized in argument position.
    assert_clean_fix(
        "get_value : Int -> Option Int\nlet get_value n = Some (n + 1)\n\npick : Int -> Int\nlet pick n =\n  match get_value n with\n  | Some x -> x\n  | None -> 0\n",
        "FLICK-T051",
        "get_value : Int -> Option Int\nlet get_value n = Some (n + 1)\n\npick : Int -> Int\nlet pick n =\n  Option.with_default 0 (get_value n)\n",
    );
    // Pipe and `if` scrutinees also need parentheses in argument position.
    assert_clean_fix(
        "get_value : Int -> Option Int\nlet get_value n = Some (n + 1)\n\npick : Int -> Int\nlet pick n =\n  match n |> get_value with\n  | Some x -> x\n  | None -> 0\n",
        "FLICK-T051",
        "get_value : Int -> Option Int\nlet get_value n = Some (n + 1)\n\npick : Int -> Int\nlet pick n =\n  Option.with_default 0 (n |> get_value)\n",
    );
    assert_clean_fix(
        "pick : Bool -> Int\nlet pick flag =\n  match if flag then Some 1 else None with\n  | Some x -> x\n  | None -> 0\n",
        "FLICK-T051",
        "pick : Bool -> Int\nlet pick flag =\n  Option.with_default 0 (if flag then Some 1 else None)\n",
    );
    // Already-parenthesized application does not gain double parentheses.
    assert_clean_fix(
        "get_value : Int -> Option Int\nlet get_value n = Some (n + 1)\n\npick : Int -> Int\nlet pick n =\n  match (get_value n) with\n  | Some x -> x\n  | None -> 0\n",
        "FLICK-T051",
        "get_value : Int -> Option Int\nlet get_value n = Some (n + 1)\n\npick : Int -> Int\nlet pick n =\n  Option.with_default 0 (get_value n)\n",
    );
    // Atomic scrutinees (`NameExpr`, `FieldExpr` with atomic receiver, `RecordExpr`, `AnnotExpr`)
    // must not get unnecessary parentheses.
    assert_clean_fix(
        "pick : { opt : Option Int } -> Int\nlet pick r =\n  match r.opt with\n  | Some x -> x\n  | None -> 0\n",
        "FLICK-T051",
        "pick : { opt : Option Int } -> Int\nlet pick r =\n  Option.with_default 0 r.opt\n",
    );
    assert_clean_fix(
        "pick : Option Int -> Int\nlet pick opt =\n  match { opt = opt }.opt with\n  | Some x -> x\n  | None -> 0\n",
        "FLICK-T051",
        "pick : Option Int -> Int\nlet pick opt =\n  Option.with_default 0 { opt = opt }.opt\n",
    );
    assert_clean_fix(
        "pick : { opt : Option Int } -> Int\nlet pick r =\n  match { ...r; opt = Some 1 }.opt with\n  | Some x -> x\n  | None -> 0\n",
        "FLICK-T051",
        "pick : { opt : Option Int } -> Int\nlet pick r =\n  Option.with_default 0 { ...r; opt = Some 1 }.opt\n",
    );
    assert_clean_fix(
        "pick : Option Int -> Int\nlet pick opt =\n  match (opt : Option Int) with\n  | Some x -> x\n  | None -> 0\n",
        "FLICK-T051",
        "pick : Option Int -> Int\nlet pick opt =\n  Option.with_default 0 (opt : Option Int)\n",
    );
    // Unary (`await`) and `FieldExpr` over a non-arg-starting receiver (`do { ... }.?value`)
    // must be parenthesized in argument position.
    assert_clean_fix(
        "pick : Int ->{} Int\nlet pick n =\n  let t = lazy { Some n }\n  match await t with\n  | Some x -> x\n  | None -> 0\n",
        "FLICK-T051",
        "pick : Int ->{} Int\nlet pick n =\n  let t = lazy { Some n }\n  Option.with_default 0 (await t)\n",
    );
    assert_clean_fix(
        "pick : Option { value : Int } -> Int\nlet pick m =\n  match do { r <- m; Some r }.?value with\n  | Some x -> x\n  | None -> 0\n",
        "FLICK-T051",
        "pick : Option { value : Int } -> Int\nlet pick m =\n  Option.with_default 0 (do { r <- m; Some r }.?value)\n",
    );
}

#[test]
fn list_lints_parenthesize_piped_application_arguments() {
    let head = "get_items : Int -> List Int\nlet get_items n = [n, n + 1]\n\n";
    assert_clean_fix_allowing(
        &format!(
            "{head}f : Int -> Option Int\nlet f n = get_items n |> List.filter (fun x -> x > 1) |> List.head\n"
        ),
        "FLICK-T047",
        &format!(
            "{head}f : Int -> Option Int\nlet f n = List.find (fun x -> x > 1) (get_items n)\n"
        ),
        FUN_ARGUMENT,
    );
    assert_clean_fix_allowing(
        &format!(
            "{head}f : Int -> Bool\nlet f n = List.length (get_items n |> List.filter (fun x -> x > 1)) > 0\n"
        ),
        "FLICK-T048",
        &format!("{head}f : Int -> Bool\nlet f n = List.any (fun x -> x > 1) (get_items n)\n"),
        FUN_ARGUMENT,
    );
    assert_clean_fix(
        &format!("{head}f : Int -> Bool\nlet f n = (get_items n |> List.length) == 0\n"),
        "FLICK-T049",
        &format!("{head}f : Int -> Bool\nlet f n = List.is_empty (get_items n)\n"),
    );
    assert_clean_fix(
        "f : List Int -> List Int -> Bool\nlet f xs ys = (xs ++ ys |> List.length) == 0\n",
        "FLICK-T049",
        "f : List Int -> List Int -> Bool\nlet f xs ys = List.is_empty (xs ++ ys)\n",
    );
    assert_clean_fix_allowing(
        &format!(
            "{head}f : Int -> List Int\nlet f n = get_items n |> List.map (fun x -> [x]) |> List.concat\n"
        ),
        "FLICK-T050",
        &format!(
            "{head}f : Int -> List Int\nlet f n = List.flat_map (fun x -> [x]) (get_items n)\n"
        ),
        FUN_ARGUMENT,
    );
    // Atomic list literal control does not gain unnecessary parens.
    assert_clean_fix(
        "f : Bool\nlet f = List.length [1, 2] == 0\n",
        "FLICK-T049",
        "f : Bool\nlet f = List.is_empty [1, 2]\n",
    );
}

#[test]
fn a_section_predicate_moves_without_more_parentheses() {
    assert_fix(
        &format!("{NUMS}let f xs = List.head (List.filter (> 1) xs)\n"),
        "FLICK-T047",
        &format!("{NUMS}let f xs = List.find (> 1) xs\n"),
    );
    assert_fix(
        &format!("{ANY}let f xs = List.length (List.filter (_ * 2 > 1) xs) > 0\n"),
        "FLICK-T048",
        &format!("{ANY}let f xs = List.any (_ * 2 > 1) xs\n"),
    );
    assert_fix(
        "f : List Float -> List Float\nlet f xs = List.concat (List.map ([_1, _1]) xs)\n",
        "FLICK-T050",
        "f : List Float -> List Float\nlet f xs = List.flat_map ([_1, _1]) xs\n",
    );
    // a total section predicate makes the `find` fix safe, as a total `fun` does
    let text = format!("{HEAD}{NUMS}let f xs = List.head (List.filter (> 1) xs)\n");
    let d = check(&text)
        .into_iter()
        .find(|d| d.code == codes::T047)
        .expect("T047");
    assert!(d.fixes.iter().all(|f| f.safe), "{d:?}");
}
