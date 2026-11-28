use super::super::print;
use super::lower_text;

/// The operands of `==` in a local function keep one type, which its uses
/// settle, so it compares `String` and `Int` by identity as at the top level.
#[test]
fn equality_in_a_local_function_compares_by_identity() {
    let ir = lower_text(
        "App",
        "module App exposing (..)\n\
         compared : Int -> Int ->{} Bool\n\
         let compared x y =\n  let same a b = a == b\n  let other a b = a != b\n  \
         same \"a\" \"b\" && other x y\n",
    )
    .expect("lowers");
    let printed = print(&ir);
    assert!(printed.contains(" === "), "{printed}");
    assert!(printed.contains(" !== "), "{printed}");
    assert!(!printed.contains(" == "), "{printed}");
    assert!(!printed.contains(" != "), "{printed}");
}

/// `==` and `!=` on `HashMap`, `HashSet`, custom `Eq` types, containers holding
/// them, and `Eq`-constrained type variables dispatch through `Eq.eq`, while
/// plain structural types without custom `Eq` keep `==` / `!=`.
#[test]
fn equality_dispatches_through_eq_instance() {
    let ir = lower_text(
        "App",
        "module App exposing (..)\n\
         import EqHash\n\
         import HashMap\n\
         import HashSet\n\
         type Tag = Tag Int String\n\
         instance Eq Tag =\n  let eq (Tag a _) (Tag b _) = a == b\n\
         type Plain = Plain Int\n\
         same_map : HashMap.HashMap EqHash.Canonical Int Int -> HashMap.HashMap EqHash.Canonical Int Int -> Bool\n\
         let same_map a b = a == b\n\
         diff_map : HashMap.HashMap EqHash.Canonical Int Int -> HashMap.HashMap EqHash.Canonical Int Int -> Bool\n\
         let diff_map a b = a != b\n\
         same_set : HashSet.HashSet EqHash.Canonical Int -> HashSet.HashSet EqHash.Canonical Int -> Bool\n\
         let same_set a b = a == b\n\
         same_list_map : List (HashMap.HashMap EqHash.Canonical Int Int) -> List (HashMap.HashMap EqHash.Canonical Int Int) -> Bool\n\
         let same_list_map a b = a == b\n\
         same_tag : Tag -> Tag -> Bool\n\
         let same_tag a b = a == b\n\
         same_generic : Eq a => a -> a -> Bool\n\
         let same_generic a b = a == b\n\
         same_plain : Plain -> Plain -> Bool\n\
         let same_plain a b = a == b\n\
         same_ints : List Int -> List Int -> Bool\n\
         let same_ints a b = a == b\n",
    )
    .expect("lowers");
    let printed = print(&ir);
    assert!(
        printed.contains("let same_map = (fun a b -> ((<Eq (HashMap w k v)>(<Eq Int>).eq a) b))"),
        "{printed}"
    );
    assert!(
        printed.contains(
            "let diff_map = (fun a b -> (not ((<Eq (HashMap w k v)>(<Eq Int>).eq a) b)))"
        ),
        "{printed}"
    );
    assert!(
        printed.contains("let same_set = (fun a b -> ((<Eq (HashSet w a)>.eq a) b))"),
        "{printed}"
    );
    assert!(
        printed.contains(
            "let same_list_map = (fun a b -> ((<Eq (List a)>(<Eq (HashMap w k v)>(<Eq Int>)).eq a) b))"
        ),
        "{printed}"
    );
    assert!(
        printed.contains("let same_tag = (fun a b -> ((<Eq Tag>.eq a) b))"),
        "{printed}"
    );
    assert!(
        printed.contains("let same_generic [Eq a] = (fun a b -> ((?Eq a.eq a) b))"),
        "{printed}"
    );
    assert!(
        printed.contains("let same_plain = (fun a b -> (a == b))"),
        "{printed}"
    );
    assert!(
        printed.contains("let same_ints = (fun a b -> (a == b))"),
        "{printed}"
    );
}
