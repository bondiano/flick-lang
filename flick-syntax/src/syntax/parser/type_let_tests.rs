//! Kind signatures, `type let` and index expressions in types.

use super::tests::{errors, sexp};

#[test]
fn a_kind_signature_stands_apart_from_its_declaration() {
    assert_eq!(
        sexp("type Box : Type -> Type"),
        "(KindSignature type Box : (ArrowType (NameType Type) -> (NameType Type)))"
    );
    assert_eq!(
        sexp("type Map : forall k l. (k -> l) -> List k -> List l"),
        "(KindSignature type Map : (ForallType forall k l . (ArrowType (ParenType ( (ArrowType \
         (NameType k) -> (NameType l)) )) -> (ArrowType (AppType (NameType List) (NameType k)) \
         -> (AppType (NameType List) (NameType l))))))"
    );
    assert!(errors("type Box : Type -> Type\nlet x = 1\ntype Box a = Box a\n").is_empty());
}

#[test]
fn a_kind_signature_takes_no_modifier() {
    assert_eq!(errors("opaque type Box : Type -> Type"), ["FLICK-S007 :"]);
    assert_eq!(errors("type alias Box : Type -> Type"), ["FLICK-S007 :"]);
}

#[test]
fn a_type_let_binds_a_name_its_parameters_and_a_block() {
    assert_eq!(
        sexp("type let Not x = if x then No else Yes"),
        "(TypeLetDecl type let Not (Params (VarPat x)) = (TypeBlock (IfType if (NameType x) then \
         (TypeBlock (NameType No)) else (TypeBlock (NameType Yes)))))"
    );
    let src = "type let rec Map f xs =\n  match xs with\n  | [] -> []\n  | [x, ...rest] -> Cons (f x) (Map f rest)\n";
    assert!(errors(src).is_empty(), "{:?}", errors(src));
    assert_eq!(
        sexp(src),
        "(TypeLetDecl type let rec Map (Params (VarPat f) (VarPat xs)) = (TypeBlock (MatchType \
         match (NameType xs) with (TypeArm | (ListPat [ ]) -> (TypeBlock (ListType [ ]))) \
         (TypeArm | (ListPat [ (VarPat x) , (RestPat ... (VarPat rest)) ]) -> (TypeBlock \
         (AppType (NameType Cons) (ParenType ( (AppType (NameType f) (NameType x)) )) \
         (ParenType ( (AppType (NameType Map) (NameType f) (NameType rest)) ))))))))"
    );
}

#[test]
fn a_type_level_block_has_local_lets_before_its_result() {
    let src = "type let Lines chars =\n  let step = fun (line, done) c -> (Cons c line, done)\n  let (line, done) = FoldLeft step ([], []) chars\n  Reverse done\n";
    assert!(errors(src).is_empty(), "{:?}", errors(src));
    let tree = sexp(src);
    assert!(
        tree.contains("(TypeLet let (VarPat step) = (TypeBlock (FunType fun"),
        "{tree}"
    );
    assert!(tree.contains("(TypeLet let (TuplePat"), "{tree}");
}

#[test]
fn literals_lists_and_operators_are_types() {
    assert_eq!(
        sexp("f : Vec 3 Int -> Vec (n + 1) Int"),
        "(Signature f : (ArrowType (AppType (NameType Vec) (LitType 3) (NameType Int)) -> \
         (AppType (NameType Vec) (ParenType ( (UnionType (NameType n) + (LitType 1)) )) \
         (NameType Int))))"
    );
    assert_eq!(
        sexp("type let Digits = 10 * acc + d"),
        "(TypeLetDecl type let Digits = (TypeBlock (UnionType (BinaryType (LitType 10) * \
         (NameType acc)) + (NameType d))))"
    );
    assert_eq!(
        sexp("type let Chars = ['a', '\\n']"),
        "(TypeLetDecl type let Chars = (TypeBlock (ListType [ (LitType 'a') , (LitType '\\n') ])))"
    );
    assert_eq!(
        sexp("type let Low = -1"),
        "(TypeLetDecl type let Low = (TypeBlock (LitType - 1)))"
    );
    assert_eq!(
        sexp("type let P = Chars s |> Lines"),
        "(TypeLetDecl type let P = (TypeBlock (BinaryType (AppType (NameType Chars) (NameType s)) \
         |> (NameType Lines))))"
    );
}

#[test]
fn index_expressions_stand_in_any_type_position() {
    assert!(errors("f : Map (fun x -> List x) [Int, String] -> Int\n").is_empty());
    assert!(errors("f : (if b then Int else String) -> Int\n").is_empty());
    let src = "g : (match t with\n  | List a -> a\n  | other -> other) -> Int\n";
    assert!(errors(src).is_empty(), "{:?}", errors(src));
}

#[test]
fn rows_and_arrows_keep_their_reading() {
    assert_eq!(
        sexp("type let WithoutLog r = {-Log | r}"),
        "(TypeLetDecl type let WithoutLog (Params (VarPat r)) = (TypeBlock (RowType { (RowOmit - \
         (NameType Log)) (RowTail | (NameType r)) })))"
    );
    assert!(errors("f : a ->{r1 + r2; -Missing | e} b\n").is_empty());
}

#[test]
fn a_type_level_name_is_capitalized() {
    assert_eq!(errors("type let not x = x"), ["FLICK-S007 not"]);
}

#[test]
fn a_type_level_if_has_both_branches() {
    assert_eq!(errors("type let F x = if x then Yes"), ["FLICK-S007 "]);
}

#[test]
fn a_char_literal_is_one_scalar_and_a_label_stays_a_label() {
    assert_eq!(
        sexp("type let C = ['🦌', '\\u{1F98C}']"),
        "(TypeLetDecl type let C = (TypeBlock (ListType [ (LitType '🦌') , (LitType '\\u{1F98C}') ])))"
    );
    // a label is never closed by `'` right after its first character
    let labels = "let f () =\n  'outer: loop {\n    break 'outer 1\n  }\n  'w: while true do {\n    continue 'w\n  }\n";
    assert!(errors(labels).is_empty(), "{:?}", errors(labels));
}

#[test]
fn a_type_let_is_a_module_declaration() {
    assert_eq!(
        errors("class C a =\n  type let F = Int\n  f : a -> a\n"),
        ["FLICK-S007 type let"]
    );
}

#[test]
fn a_kind_takes_parameters_and_its_members_take_fields() {
    assert_eq!(
        sexp("kind Tree k = Leaf k | Fork (Tree k) (Tree k)"),
        "(KindDecl kind Tree (TypeParam k) = (Variant Leaf (NameType k)) | (Variant Fork \
         (ParenType ( (AppType (NameType Tree) (NameType k)) )) (ParenType ( (AppType (NameType \
         Tree) (NameType k)) ))))"
    );
    assert_eq!(
        sexp("kind Truth = Yes | No"),
        "(KindDecl kind Truth = (Variant Yes) | (Variant No))"
    );
    assert_eq!(errors("kind Pair a b = Pair a b"), Vec::<String>::new());
}
