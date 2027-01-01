//! Regions that compute with numbers, and what may stand for them.

use std::sync::LazyLock;

use flick_ir::{Arith, BinOp, Expr, ExprKind, IrType, Lit, Module, Num, TypeRef};

use super::super::{Place, problems};
use super::book;
use crate::ir::region::tests::{Built, LIGHTS, build, local};
use crate::ir::region::{Kept, NotTaken, Offer, Stale};
use crate::logic::rewrite::numbers::{Folds, LITERALS};
use crate::logic::rewrite::{Basis, Evidence, NUMBERS, Rules, Undecided};
use crate::logic::{Literal, Term};

const PLACES: &str = "
by_zero : Light -> Int
let by_zero light = 7 / 0 + 7 % 0

least : Light -> Int
let least light = -2147483648 / -1

wraps : Light -> Int
let wraps light = 2147483647 + 1

narrow : Light -> Int8
let narrow light = 127i8 + 1i8

unordered : Light -> Bool
let unordered light = 0.0 / 0.0 == 0.0 / 0.0

signed_zero : Light -> Float
let signed_zero light = 0.0 * -1.0

zeros : Light -> Bool
let zeros light = 0.0 == -0.0

power : Light -> Int
let power light = 2 ** 3

big : Light -> BigInt
let big light = 2n + 3n

float_rest : Light -> Float
let float_rest light = 5.5 % 2.0

float_sum : Float -> Float
let float_sum x = x + 0.0

float_sum_after : Float -> Float
let float_sum_after x = x

plus : Int -> Int -> Int
let plus a b = a - b

called : Light -> Int
let called light = plus 1 2

class Plus t =
  sum : t -> t -> t

instance Plus Int =
  let sum a b = a - b

by_class : Light -> Int
let by_class light = sum 1 2

by_host : Light -> Int
let by_host light = Int.unsafe_div 7 0

same_light : Light -> Bool
let same_light light = light == light

up_and_down : Int -> Int
let up_and_down a = a + 1 - 1

argument : Int -> Int
let argument a = a

down_and_up : Int -> Int
let down_and_up a = if a > 0 then a - 1 + 1 else a

one_more : Int -> Int
let one_more a = if a < 10 then a + 1 else a

one_more_after : Int -> Int
let one_more_after a =
  let least = 10
  if a >= least then a else 1 + a

one_more_below : Int -> Int
let one_more_below a = if a <= 10 then a + 1 else a

double : Int -> Int
let double a = a * 2

double_after : Int -> Int
let double_after a = a + a

below : Int -> Int -> Bool
let below a b = not (a < b)

below_after : Int -> Int -> Bool
let below_after a b = b <= a

either : Bool -> Bool -> Bool
let either p q = not (p || q)

either_after : Bool -> Bool -> Bool
let either_after p q = not p && not q
";

static BUILT: LazyLock<Built> = LazyLock::new(|| build(&format!("{LIGHTS}{PLACES}")));

impl Place<'_> {
    fn numbers(function: &'static str) -> Place<'static> {
        let mut at = Place::of(&BUILT, (function, &[0]));
        at.task.profile = (NUMBERS.name.into(), NUMBERS.version);
        let rule = (LITERALS.name.to_owned(), LITERALS.version);
        at.task.rules = [rule].into();
        at
    }

    fn compute(&self, candidate: &Expr, evidence: Evidence) -> Result<(Module, Basis), Kept> {
        let offer = Offer {
            candidate,
            assumes: self.assumes,
            evidence,
        };
        let rules = Rules::new(self.taken.region().body.span);
        (self.source).replace(&self.taken, &self.task, &offer, book(&rules))
    }

    fn linear(&self, candidate: &Expr) -> Result<(Module, Basis), Kept> {
        self.compute(candidate, Evidence::Linear)
    }

    fn lit(&self, literal: Lit) -> Expr {
        Expr::new(ExprKind::Lit(literal), self.taken.region().body.span)
    }

    fn folds(&self) -> Result<(Folds, Lit), Undecided> {
        Folds::of(self.taken.region().body)
    }
}

/// What kept a region as it was, as a word.
fn kept<T>(found: &Result<T, Kept>) -> &'static str {
    match found {
        Ok(_) => "replaced",
        Err(Kept::Undecided(Undecided::Unsupported(_))) => "unsupported",
        Err(Kept::Undecided(Undecided::Numbers(_))) => "numbers",
        Err(Kept::Undecided(Undecided::Refused(_))) => "refused",
        Err(Kept::Stale(Stale::Candidate)) => "no address",
        Err(Kept::Different(_)) => "different",
        Err(_) => "other",
    }
}

#[test]
fn a_region_of_literals_is_the_literal_it_gives() {
    for (function, expected, other, steps) in [
        ("by_zero", Lit::Int(0), Lit::Int(7), 3),
        ("least", Lit::Int(i32::MIN), Lit::Int(i32::MAX), 1),
        ("wraps", Lit::Int(i32::MIN), Lit::Int(i32::MAX), 1),
        ("narrow", Lit::Int8(-128), Lit::Int(128), 1),
        ("unordered", Lit::Bool(true), Lit::Bool(false), 3),
        ("signed_zero", Lit::Float(-0.0), Lit::Float(0.0), 1),
        ("zeros", Lit::Bool(true), Lit::Bool(false), 1),
    ] {
        let at = Place::numbers(function);
        let (folds, result) = at.folds().expect("a certificate");
        assert_eq!(Literal(result.clone()), Literal(expected), "{function}");
        let accepted = at.compute(&at.lit(result), Evidence::Folds(&folds));
        let (module, basis) = accepted.unwrap_or_else(|why| panic!("{function}: {why:?}"));
        // a negative literal may be an operator of its own
        let Basis::Folds(found) = basis else {
            panic!("{basis:?}");
        };
        assert!(found >= steps, "{function}: {found}");
        assert_eq!(problems(&BUILT, module), Vec::<String>::new());
        let refused = at.compute(&at.lit(other), Evidence::Folds(&folds));
        assert_eq!(kept(&refused), "numbers", "{function}");
    }
}

/// Algebra that holds for no `NaN` or no `-0.0`, an operator that is not in the
/// list, and calls that look like one.
#[test]
fn nothing_else_is_computed() {
    let certificate = Folds {
        policy: 1,
        steps: Vec::new(),
    };
    for function in [
        "power",
        "big",
        "float_rest",
        "float_sum",
        "called",
        "by_class",
    ] {
        let at = Place::numbers(function);
        let found = at.folds();
        assert!(
            matches!(found, Err(Undecided::Unsupported(_))),
            "{function}: {found:?}"
        );
        let after = match function {
            "float_sum" => at.body_of("float_sum_after"),
            "big" => at.lit(Lit::BigInt("5".into())),
            "float_rest" => at.lit(Lit::Float(1.5)),
            "power" => at.lit(Lit::Int(8)),
            _ => at.lit(Lit::Int(3)),
        };
        let found = at.compute(&after, Evidence::Folds(&certificate));
        assert_eq!(kept(&found), "unsupported", "{function}");
        assert_eq!(kept(&at.linear(&after)), "refused", "{function}");
    }
    let host = BUILT.source().lights(("by_host", &[0]));
    assert!(matches!(host, Err(NotTaken::NoAddress)), "{host:?}");
}

#[test]
fn a_linear_region_is_replaced_where_each_step_is_in_range() {
    for (function, after) in [
        ("down_and_up", "argument"),
        ("one_more", "one_more_after"),
        ("below", "below_after"),
        ("either", "either_after"),
    ] {
        let at = Place::numbers(function);
        let accepted = at.linear(&at.body_of(after));
        let (module, basis) = accepted.unwrap_or_else(|why| panic!("{function}: {why:?}"));
        assert_eq!(basis, Basis::Linear);
        assert_eq!(problems(&BUILT, module), Vec::<String>::new());
    }
}

/// `a + 1 - 1` is `a` for every `Int`, and `a + 1` is not an integer sum for the
/// largest one. A proof about integers says nothing there.
#[test]
fn a_step_out_of_range_leaves_the_region_as_it_is() {
    let at = Place::numbers("up_and_down");
    assert_eq!(kept(&at.linear(&at.body_of("argument"))), "numbers");
    let at = Place::numbers("argument");
    assert_eq!(kept(&at.linear(&at.body_of("up_and_down"))), "numbers");
}

#[test]
fn a_difference_has_a_witness() {
    let at = Place::numbers("one_more");
    let Err(Kept::Different(witness)) = at.linear(&at.body_of("one_more_below")) else {
        panic!("they differ for 10");
    };
    let ten = Term::Lit(Literal(Lit::Int(10)));
    assert_eq!(witness.locals, [("a".into(), ten)]);
    assert_ne!(witness.region, witness.candidate);
}

#[test]
fn an_operator_that_is_not_linear_or_not_typed_is_refused() {
    let at = Place::numbers("double");
    assert_eq!(kept(&at.linear(&at.body_of("double_after"))), "refused");
    let at = Place::numbers("same_light");
    assert_eq!(kept(&at.linear(&at.lit(Lit::Bool(true)))), "refused");

    let at = Place::numbers("argument");
    let span = at.taken.region().body.span;
    let sum = |num, a: Expr, b: Expr| {
        let op = BinOp::Arith(Arith::Add, num);
        Expr::new(ExprKind::Binary(op, Box::new(a), Box::new(b)), span)
    };
    let zero = || at.lit(Lit::Int(0));
    let a = || local(&at.taken, "a");
    assert_eq!(kept(&at.linear(&sum(Num::Int, a(), zero()))), "replaced");
    let mut wide = a();
    let int64 = IrType::Named {
        module: "Prelude".into(),
        name: "Int64".into(),
        args: Vec::new(),
    };
    wide.ty = Some(TypeRef::new(int64));
    for other in [
        sum(Num::Int64, a(), zero()),
        sum(Num::Float, a(), zero()),
        sum(Num::Int, a(), at.lit(Lit::Bool(false))),
        sum(Num::Int, a(), at.lit(Lit::Int64(0))),
        sum(Num::Int, local(&at.taken, "b"), zero()),
        sum(Num::Int, wide, zero()),
        at.lit(Lit::Bool(true)),
    ] {
        assert_ne!(kept(&at.linear(&other)), "replaced", "{other:?}");
    }
}

#[test]
fn the_profile_the_rule_and_the_registry_decide_what_is_evidence() {
    let at = Place::numbers("wraps");
    let (folds, result) = at.folds().expect("a certificate");
    let result = at.lit(result);
    let offer = Evidence::Folds(&folds);
    assert_eq!(kept(&at.compute(&result, offer)), "replaced");
    for evidence in [Evidence::EveryCase, Evidence::Samples(&[])] {
        assert_eq!(kept(&at.compute(&result, evidence)), "unsupported");
    }

    let mut no_rule = Place::numbers("wraps");
    no_rule.task.rules.clear();
    let mut before = Place::numbers("wraps");
    before.task.registry = 25;
    let mut assuming = Place::numbers("wraps");
    assuming.assumes = &["branch 1"];
    for at in [no_rule, before, assuming] {
        assert_eq!(kept(&at.compute(&result, offer)), "unsupported");
    }
    // the kernel has no arithmetic, and says so before it looks at the evidence
    let pure = Place::of(&BUILT, ("wraps", &[0]));
    assert_eq!(kept(&pure.compute(&result, offer)), "refused");
    let pure = Place::of(&BUILT, ("argument", &[0]));
    assert_eq!(kept(&pure.linear(&local(&pure.taken, "a"))), "unsupported");
}
