//! Quantified constraints a GADT constructor holds, rank-2 premises, and the
//! flat form of a quantified constraint whose head is another one.

use super::{Dict, check_all};
use crate::diagnostics::{Code, Diagnostic, Severity, codes};
use crate::source::SourceMap;

const CARRIER: &str = r"
module App.Carrier exposing (Carrier(..), held)

type Carrier (f : Type -> Type) =
  | (forall a. Eq a => Eq (f a)) => Carrier (f Int) (f Int) : Carrier f

held : Carrier f -> Bool
let held c =
  match c with
  | Carrier x y -> x == y
";

fn errors(diagnostics: &[Diagnostic]) -> Vec<(Code, String)> {
    diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code, d.message.clone()))
        .collect()
}

fn mentions(dict: &Dict, found: &impl Fn(&Dict) -> bool) -> bool {
    found(dict)
        || match dict {
            Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => mentions(dict, found),
            Dict::Apply { func, args } => {
                mentions(func, found) || args.iter().any(|a| mentions(a, found))
            }
            Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
                args.iter().any(|a| mentions(a, found))
            }
            _ => false,
        }
}

#[test]
fn a_branch_uses_the_held_quantified_dictionary() {
    assert_eq!(
        errors(&check_all(&[("App.Carrier", CARRIER)]).0),
        Vec::new()
    );
}

#[test]
fn a_construction_in_another_module_builds_a_dictionary_lambda() {
    let user = r"
module App.Use exposing (..)

import App.Carrier exposing (..)

same : Bool
let same = held (Carrier [1, 2] [1, 2])
";
    let (diagnostics, dicts) = check_all(&[("App.Carrier", CARRIER), ("App.Use", user)]);
    assert_eq!(errors(&diagnostics), Vec::new());
    assert!(
        dicts.iter().any(|d| matches!(d,
            Dict::Lambda { params, body }
                if params.len() == 1 && matches!(**body, Dict::Instance { .. }))),
        "{dicts:?}"
    );
}

#[test]
fn held_evidence_is_not_merged_with_an_assumption() {
    let text = r"
module App.Both exposing (..)

type Carrier (f : Type -> Type) =
  | (forall a. Eq a => Eq (f a)) => Carrier (f Int) : Carrier f

both : (forall a. Eq a => Eq (f a)) => Carrier f -> f Int -> Bool
let both c y =
  match c with
  | Carrier x -> x == y
";
    let errs = errors(&check_all(&[("App.Both", text)]).0);
    assert!(
        matches!(&errs[..], [(code, message)]
            if *code == codes::T115 && message.contains("the matched value")),
        "{errs:?}"
    );
}

#[test]
fn held_evidence_overlapping_an_instance_is_t115() {
    let text = r"
module App.Overlap exposing (..)

type Lists =
  | (forall a. Eq a => Eq (List a)) => Lists (List Int) : Lists

same : Lists -> Bool
let same l =
  match l with
  | Lists x -> x == x
";
    let errs = errors(&check_all(&[("App.Overlap", text)]).0);
    assert!(
        matches!(&errs[..], [(code, _)] if *code == codes::T115),
        "{errs:?}"
    );
}

#[test]
fn a_held_plain_constraint_still_shadows_the_same_assumption() {
    let text = r"
module App.Shadow exposing (..)

type Showing a =
  | Show a => Showing a : Showing a

shown : Show a => Showing a -> String
let shown s =
  match s with
  | Showing x -> show x
";
    assert_eq!(errors(&check_all(&[("App.Shadow", text)]).0), Vec::new());
}

#[test]
fn quantified_held_constraints_are_validated_like_signatures() {
    let text = r"
module App.Bad exposing (..)

type Box (f : Type -> Type) =
  | (forall a. Eq a => Dup (f a)) => Sealed : Box f
  | (forall a. Ord (List a) => Eq (f a)) => Larger : Box f
";
    let codes_found: Vec<Code> = errors(&check_all(&[("App.Bad", text)]).0)
        .into_iter()
        .map(|(c, _)| c)
        .collect();
    assert_eq!(codes_found, vec![codes::C012, codes::C007]);
}

const RANK_TWO: &str = r"
module App.RankTwo exposing (..)

type Wrap (f : Type -> Type) a = Wrap (f a)

instance (forall b. Eq b => Eq (f b), Eq a) => Eq (Wrap f a) =
  let eq (Wrap x) (Wrap y) = x == y

same : (forall f a. (forall b. Eq b => Eq (f b), Eq a) => Eq (t f a)) => t List Int -> Bool
let same x = x == x

used : Bool
let used = same (Wrap [1])
";

#[test]
fn a_rank_two_premise_is_solved_by_a_dictionary_lambda() {
    let (diagnostics, dicts) = check_all(&[("App.RankTwo", RANK_TWO)]);
    assert_eq!(errors(&diagnostics), Vec::new());
    // the call builds the rank-2 evidence from the instance of `Wrap`
    assert!(
        dicts.iter().any(
            |d| matches!(d, Dict::Lambda { params, .. } if params.len() == 2)
                && mentions(
                    d,
                    &|d| matches!(d, Dict::Instance { name, .. } if name.contains("Wrap"))
                )
        ),
        "{dicts:?}"
    );
}

#[test]
fn a_premise_beyond_rank_two_is_t116() {
    let text = r"
module App.RankThree exposing (..)

deep : (forall f a. (forall b. (forall c. Eq c => Eq (f c)) => Eq (f b)) => Eq (t f a)) => t List Int -> Bool
let deep _ = true
";
    let found: Vec<Code> = errors(&check_all(&[("App.RankThree", text)]).0)
        .into_iter()
        .map(|(c, _)| c)
        .collect();
    assert_eq!(found, vec![codes::T116]);
}

/// `text` after the safe fixes of its `FLICK-T002`, and the errors left.
fn fix_nested(text: &str) -> (String, Vec<(Code, String)>) {
    let check = |text: &str| {
        let mut sources = SourceMap::default();
        let file = sources.add("App.Nest.fl", text.to_owned());
        crate::check(&sources, file)
    };
    let diagnostics = check(text);
    let mut edits: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.code == codes::T002)
        .flat_map(|d| &d.fixes)
        .filter(|f| f.safe)
        .flat_map(|f| f.edits.clone())
        .collect();
    assert!(!edits.is_empty(), "{diagnostics:?}");
    edits.sort_by_key(|e| e.span.start);
    let mut out = text.to_owned();
    for edit in edits.iter().rev() {
        out.replace_range(
            edit.span.start as usize..edit.span.end as usize,
            &edit.replacement,
        );
    }
    let left = errors(&check(&out));
    (out, left)
}

#[test]
fn a_nested_quantified_head_gets_the_flat_form_as_a_safe_fix() {
    let text = "module App.Nest exposing (..)\n\n\
        nested : (forall a. Eq a => forall (b : Type). Show b => Eq (f a b)) => f Int Int -> Bool\n\
        let nested _ = true\n";
    let (fixed, left) = fix_nested(text);
    assert!(
        fixed.contains("(forall a (b : Type). (Eq a, Show b) => Eq (f a b)) =>"),
        "{fixed}"
    );
    assert_eq!(left, Vec::new(), "{fixed}");
}

#[test]
fn a_nested_head_that_would_capture_a_name_has_no_fix() {
    let text = "module App.Nest exposing (..)\n\n\
        shadow : (forall a. Eq a => forall a. Show a => Eq (f a)) => f Int -> Bool\n\
        let shadow _ = true\n";
    let mut sources = SourceMap::default();
    let file = sources.add("App.Nest.fl", text.to_owned());
    let diagnostics = crate::check(&sources, file);
    let nested: Vec<&Diagnostic> = diagnostics
        .iter()
        .filter(|d| d.code == codes::T002)
        .collect();
    assert_eq!(nested.len(), 1, "{diagnostics:?}");
    assert!(nested[0].fixes.is_empty(), "{diagnostics:?}");
}

#[test]
fn the_flat_form_keeps_a_quantified_premise_in_parentheses() {
    let text = "module App.Nest exposing (..)\n\n\
        nested : (forall a. (forall c. Eq c => Eq (f c)) => forall b. Eq (t f a b)) => t List Int Int -> Bool\n\
        let nested _ = true\n";
    let (fixed, left) = fix_nested(text);
    assert_eq!(
        fixed,
        "module App.Nest exposing (..)\n\n\
        nested : (forall a b. (forall c. Eq c => Eq (f c)) => Eq (t f a b)) => t List Int Int -> Bool\n\
        let nested _ = true\n"
    );
    assert_eq!(left, Vec::new(), "{fixed}");
}

#[test]
fn consecutive_contexts_do_not_hide_a_nested_head() {
    let text = "module App.Nest exposing (..)\n\n\
        nested : (forall a. Eq a => Show a => forall b. Eq (f a b)) => f Int Int -> Bool\n\
        let nested _ = true\n";
    let (fixed, left) = fix_nested(text);
    assert_eq!(
        fixed,
        "module App.Nest exposing (..)\n\n\
        nested : (forall a b. (Eq a, Show a) => Eq (f a b)) => f Int Int -> Bool\n\
        let nested _ = true\n"
    );
    assert_eq!(left, Vec::new(), "{fixed}");
}

#[test]
fn a_rank_two_premise_counts_repeated_variables_in_its_head_only() {
    // `f` occurs twice in the premise, once in its assumed premise
    let text = r"
module App.Repeat exposing (..)

check : (forall a. (forall b. Eq (f b) => Eq (g (f b))) => Eq (t g f a)) => t g f Int -> Bool
let check _ = true
";
    assert_eq!(errors(&check_all(&[("App.Repeat", text)]).0), Vec::new());
}
