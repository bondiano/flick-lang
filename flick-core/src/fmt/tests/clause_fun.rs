use super::fmt;

#[test]
fn clause_rows_keep_their_arity_comments_and_nested_match() {
    let source = "let choose = fun
      | Some x , (true | false) when /* guard */ x>0 ->
         match x with
         | 1 -> x // inner
         | _ -> 0
      // fallback
      | _ ,_ -> 0
let tuple = fun | (Some x , y) -> y
";
    let want = "let choose = fun
  | Some x, (true | false) when /* guard */ x > 0 ->
    match x with
    | 1 -> x // inner
    | _ -> 0
  // fallback
  | _, _ -> 0
let tuple = fun
  | (Some x, y) -> y
";
    assert_eq!(fmt(source), want);
}

#[test]
fn a_parenthesized_clause_callback_closes_after_its_arms() {
    let source = "let f xs =
  xs |> List.filter_map (fun
      | Some x /* payload */ when x>0 ->Some x
      | _ ->None)
";
    let want = "let f xs =
  xs
  |> List.filter_map (fun
    | Some x /* payload */ when x > 0 -> Some x
    | _ -> None
  )
";
    assert_eq!(fmt(source), want);
}

#[test]
fn comments_before_a_guard_and_closing_paren_stay_with_their_row() {
    let source = "let f = map (fun // inspect
       | Some x // matching payload
           // only positive values
           when x>0 ->Some x
       | _ -> None // fallback
       // end of callback
  )
";
    let out = fmt(source);
    assert!(out.contains("Some x // matching payload\n"), "{out}");
    assert!(out.contains("// only positive values\n"), "{out}");
    assert!(out.contains("when x > 0 ->"), "{out}");
    assert!(out.contains("// fallback\n"), "{out}");
    assert!(out.contains("// end of callback\n"), "{out}");
}

#[test]
fn a_comment_between_columns_stays_after_the_comma() {
    let source = "let zip = fun
      | Some x , // left value
          Some y ->Some (x ,y)
      | _ ,_ -> None
";
    assert_eq!(
        fmt(source),
        "let zip = fun\n  | Some x, // left value\n    Some y -> Some (x, y)\n  | _, _ -> None\n"
    );
}

#[test]
fn inline_comments_at_row_and_body_boundaries_take_their_own_line() {
    let source = "let f = fun /* first */ | true -> /* body */ 0 /* next */ | _ -> 1\n";
    assert_eq!(
        fmt(source),
        "let f = fun\n  /* first */\n  | true ->\n    /* body */\n    0\n  /* next */\n  | _ -> 1\n"
    );
    let source = "let g x = match x with /* first */ | _ -> /* body */ 0\n";
    assert_eq!(
        fmt(source),
        "let g x =\n  match x with\n  /* first */\n  | _ ->\n    /* body */\n    0\n"
    );
}
