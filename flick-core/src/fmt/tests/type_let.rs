//! Kind signatures, `type let` and index expressions keep their layout.

use super::fmt;

#[test]
fn a_kind_signature_and_its_declaration_stay_apart() {
    let src = "type Box : Type -> Type\n\n// between\nlet x = 1\n\ntype Box a = Box a\n";
    assert_eq!(fmt(src), src);
    assert_eq!(
        fmt("type   Map:forall k l. (k->l)->List k->List l\n"),
        "type Map : forall k l. (k -> l) -> List k -> List l\n"
    );
}

#[test]
fn a_type_let_keeps_its_arms_and_local_lets() {
    let src = "\
type Not : Truth -> Truth
type let Not x =
  match x with
  | Yes -> No
  | No -> Yes

type let rec Map f xs =
  match xs with
  | [] -> []
  | [x, ...rest] -> Cons (f x) (Map f rest)

type let Lines chars =
  // the step keeps its comment
  let step = fun (line, done) c ->
    match c with
    | '\\n' -> ([], Cons (Reverse line) done)
    | _ -> (Cons c line, done)
  let (line, done) = FoldLeft step ([], []) chars
  Reverse done
";
    assert_eq!(fmt(src), src);
}

#[test]
fn index_expressions_print_as_terms_do() {
    assert_eq!(
        fmt("type let And x y = if x then y else No\n"),
        "type let And x y = if x then y else No\n"
    );
    assert_eq!(
        fmt("type let D = 10*acc+d\ntype let L = [ 1,-1 , 'a' ]\n"),
        "type let D = 10 * acc + d\ntype let L = [1, -1, 'a']\n"
    );
    assert_eq!(
        fmt("type let P s = Chars s |> Lines |> TraverseResult ParseNat\n"),
        "type let P s = Chars s |> Lines |> TraverseResult ParseNat\n"
    );
    assert_eq!(
        fmt("f : Map (fun x -> List x) [Int, String] -> Vec 3 Int\n"),
        "f : Map (fun x -> List x) [Int, String] -> Vec 3 Int\n"
    );
}

#[test]
fn a_kind_keeps_its_parameters_and_the_fields_of_its_members() {
    let src = "kind Tree k = Leaf k | Fork (Tree k) (Tree k)\n\nkind Glyph = Glyph Symbol Symbol Symbol\n";
    assert_eq!(fmt(src), src);
    assert_eq!(
        fmt("kind  Choice k=NothingHere|Chosen k\n"),
        "kind Choice k = NothingHere | Chosen k\n"
    );
}
