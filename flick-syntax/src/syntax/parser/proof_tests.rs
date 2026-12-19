use super::tests::{errors, sexp};

#[test]
fn a_proof_names_its_goal_after_where_and_its_proof_after_the_equals() {
    let src = "proof right_identity (v : Option a)\nwhere equal (flat_map pure v) v =\n  match v with\n  | None -> refl\n  | Some x -> refl\n";
    let tree = sexp(src);
    assert!(
        tree.starts_with("(ProofDecl proof (VarPat right_identity) (Params"),
        "{tree}"
    );
    assert!(
        tree.contains("where (Goal (AppExpr (NameExpr equal) (ParenExpr"),
        "{tree}"
    );
    assert!(
        tree.contains("= (Block (MatchExpr match (NameExpr v) with"),
        "{tree}"
    );
}

#[test]
fn a_goal_of_types_and_a_premise_parameter() {
    let tree = sexp("proof same where same_type a a = refl\n");
    assert!(
        tree.contains("(SameTypeGoal same_type (NameType a) (NameType a))"),
        "{tree}"
    );
    let tree = sexp("proof step (x : Bool) (h : equal x true) where holds x = h\n");
    assert!(
        tree.contains("(Premise ( (VarPat h) : (Goal (AppExpr (NameExpr equal)"),
        "{tree}"
    );
    for src in [
        "proof p (x : same_type) where equal x x = refl\n",
        "proof p (x : equal) where equal x x = refl\n",
        "proof p (x : holds) where equal x x = refl\n",
        "proof p (f : equal -> equal) where equal f f = refl\n",
        "proof p (f : equal a -> equal a) where equal f f = refl\n",
    ] {
        assert_eq!(errors(src), Vec::<String>::new(), "{src}");
        let tree = sexp(src);
        assert!(!tree.contains("Premise"), "{src}: {tree}");
        assert!(tree.contains("AnnotPat"), "{src}: {tree}");
    }
}

#[test]
fn the_word_proof_stays_a_name() {
    // a value, a parameter and a call named `proof`: no declaration starts
    let tree = sexp("let proof = 1\nlet use proof = proof + 1\n");
    assert!(!tree.contains("ProofDecl"), "{tree}");
    // `proof` alone at the start of a statement is a name too
    assert!(!sexp("let x =\n  proof\n").contains("ProofDecl"));
}

#[test]
fn a_proof_without_its_goal_or_its_proof_says_what_it_lacks() {
    let found = errors("proof p (x : Int) = refl\n");
    assert_eq!(found, ["FLICK-S007 ="], "{found:?}");
    let found = errors("proof p where equal 1 1\n");
    assert_eq!(found.len(), 1, "{found:?}");
}

#[test]
fn a_class_states_its_laws_and_a_bundle_names_the_dictionary() {
    let tree = sexp(
        "class Functor (f : Type -> Type) =\n  map : (a -> b) -> f a -> f b\n  law identity (v : f a) where equal (map identity v) v\n",
    );
    assert!(
        tree.contains("(LawDecl law (VarPat identity) (Params"),
        "{tree}"
    );
    let tree = sexp("proof option where lawful Monad Option = { right_identity = m2 }\n");
    assert!(
        tree.contains("(LawfulGoal lawful (AppType (NameType Monad) (NameType Option)))"),
        "{tree}"
    );
    let tree = sexp("proof local where lawful Monad Option from bad = { right_identity = m2 }\n");
    assert!(tree.contains("from (NameExpr bad)"), "{tree}");
}

#[test]
fn the_word_law_stays_a_name() {
    assert!(!sexp("let law = 1\nlet use law = law + 1\n").contains("LawDecl"));
    // in a class, a method named `law` is a signature
    let tree = sexp("class C a =\n  law : a -> a\n");
    assert!(
        !tree.contains("LawDecl") && tree.contains("Signature"),
        "{tree}"
    );
}

#[test]
fn a_module_contract_requires_a_proof_without_giving_one() {
    let src = "type module Keys =\n  type Key\n  hashing : KeyHash.Dict Key\n  proof hashing_laws where lawful KeyHash Key from hashing\n";
    let tree = sexp(src);
    assert!(
        tree.contains("(ProofDecl proof (VarPat hashing_laws) where (LawfulGoal lawful"),
        "{tree}"
    );
    assert!(tree.contains("from (NameExpr hashing))"), "{tree}");
    assert!(errors(src).is_empty());
    // the words stay names of value requirements, as at the freeze
    let tree = sexp("type module Words =\n  proof : Int\n  lawful : Bool\n");
    assert!(!tree.contains("ProofDecl"), "{tree}");
    assert_eq!(tree.matches("(Signature").count(), 2, "{tree}");
}
