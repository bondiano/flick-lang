//! What a plugin gives back with evidence is taken as a whole or not at all.

use std::sync::LazyLock;

use flick_ir::{Expr, ExprKind, IrType, Lit, Program, TypeRef};

use super::{Built, LIGHTS, build};
use crate::ir::identity::ArtifactHash;
use crate::ir::region::certified::{Certified, Change, Claim, Denied, Offered, Terms, digest};
use crate::ir::region::chain::{Chain, Step};
use crate::ir::region::{Kept, NotTaken, Stale, part_mut};
use crate::logic::rewrite::numbers::Folds;
use crate::logic::rewrite::{Basis, NUMBERS, PURE_VALUE, Rules, Undecided};
use crate::source::{FileId, Span};

#[path = "region_run_tests.rs"]
mod run;
#[path = "region_strict_tests.rs"]
mod strict;

const PLACES: &str = "
called : Light -> Light
let called light = (fun it -> back (next it)) light

called_after : Light -> Light
let called_after light = back (next light)

wraps : Light -> Int
let wraps light = 2147483647 + 1

pair : Light -> (Int, Int)
let pair light = (2147483647 + 1, 1 + 1)

one_more : Int -> Int
let one_more a = if a < 10 then a + 1 else a

one_more_after : Int -> Int
let one_more_after a =
  let least = 10
  if a >= least then a else 1 + a

one_more_below : Int -> Int
let one_more_below a = if a <= 10 then a + 1 else a

flip : Bool -> Bool
let flip b = if b then false else true

flop : Bool -> Bool
let flop b = if b then false else true

calls_flip : Bool -> Bool
let calls_flip b = flip b

calls_flop : Bool -> Bool
let calls_flop b = flop b

calls_twice : Bool -> Bool
let calls_twice b = calls_flip b

repeated : Int -> Light -> Light
let rec repeated n light = if n < 1 then turn light else repeated (n - 1) light
";

static BUILT: LazyLock<Built> = LazyLock::new(|| build(&format!("{LIGHTS}{PLACES}")));

/// A plugin that replaces parts of `Lights`.
struct Plugin {
    input: Vec<u8>,
    program: Program,
    changes: Vec<Change>,
}

fn rules() -> Rules {
    Rules::new(Span::new(FileId::new(0), 0, 0))
}

fn body_of(built: &Built, function: &str) -> ExprKind {
    let taken = built.source().lights((function, &[0])).expect("a region");
    taken.region().body.kind.clone()
}

/// The certificate of the region, and the literal that it is.
fn fold_of(at: (&str, &[u32])) -> (Folds, Lit) {
    let taken = BUILT.source().lights(at).expect("a region");
    Folds::of(taken.region().body).expect("literals")
}

impl Plugin {
    fn new() -> Self {
        Self::of(BUILT.program.clone())
    }

    fn of(program: Program) -> Self {
        Self {
            input: program.to_cbor(),
            program,
            changes: Vec::new(),
        }
    }

    fn part(&mut self, function: &str, path: &[u32]) -> &mut Expr {
        let mut modules = self.program.modules.iter_mut();
        let module = modules.find(|ir| ir.name == "Lights");
        part_mut(module.expect("the module"), function, path).expect("a part")
    }

    /// The literal that the part is, with the steps to it.
    fn fold(self, function: &str, path: &[u32]) -> Self {
        let (folds, literal) = fold_of((function, path));
        self.change(
            (function, path),
            ExprKind::Lit(literal),
            Offered::Folds(folds),
        )
    }

    fn linear(self, after: &str) -> Self {
        let body = body_of(&BUILT, after);
        self.change(("one_more", &[0]), body, Offered::Linear)
    }

    /// The call with the argument in its place, with the proof of it.
    fn inline(self) -> Self {
        let (source, rules) = (BUILT.source(), rules());
        let taken = source.lights(("called", &[0])).expect("a region");
        let terms = Terms::of_build(&rules, "flick");
        let after = source.lights(("called_after", &[0])).expect("a region");
        let after = after.region().body;
        let proof = source.certify(&taken, &terms.task(&taken, &PURE_VALUE), after, terms.book);
        let proof = Offered::Proof(proof.expect("a proof"));
        self.change(("called", &[0]), after.kind.clone(), proof)
    }

    /// The body of `after` in the place of that of `function`.
    fn body(self, function: &str, after: &str) -> Self {
        let body = body_of(&BUILT, after);
        self.change((function, &[0]), body, Offered::EveryCase)
    }

    fn change(mut self, at: (&str, &[u32]), after: ExprKind, evidence: Offered) -> Self {
        let (function, path) = at;
        self.part(function, path).kind = after;
        self.changes.push(Change {
            module: "Lights".into(),
            function: function.into(),
            path: path.to_vec(),
            assumes: Vec::new(),
            evidence,
        });
        self
    }

    fn result(self) -> Certified {
        Certified {
            input: digest(&self.input),
            program: self.program.to_cbor(),
            changes: self.changes,
        }
    }
}

/// What a host that has `given` says to the bytes of a result.
fn accept(given: &Program, result: &Certified, terms: &Terms) -> Result<Vec<Claim>, Denied> {
    let bytes = result.encode().expect("bytes");
    let result = Certified::read(&bytes).expect("a result with evidence");
    let result = result.expect("the form of one");
    let written = Program::from_cbor(&result.program).expect("a program");
    let source = BUILT.source();
    let input = given.to_cbor();
    let accepted = source.accept((&given.modules, &input), (&result, &written.modules), terms)?;
    let claims = accepted.claims().to_vec();
    assert_eq!(accepted.modules(&input), Some(written.modules));
    Ok(claims)
}

fn taken(plugin: Plugin) -> Result<Vec<Claim>, Denied> {
    let rules = rules();
    let terms = Terms::of_build(&rules, "flick");
    accept(&BUILT.program, &plugin.result(), &terms)
}

/// What the evidence of a refused result says.
fn evidence(found: Result<Vec<Claim>, Denied>) -> Kept {
    match found {
        Err(Denied::Evidence { why, .. }) => *why,
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_result_is_taken_with_a_claim_for_each_part() {
    let plugin = Plugin::new()
        .inline()
        .fold("pair", &[0, 0])
        .fold("pair", &[0, 1])
        .linear("one_more_after");
    let claims = taken(plugin).expect("all of them hold");
    let found: Vec<_> = (claims.iter())
        .map(|claim| (claim.function.as_str(), claim.profile.name, claim.basis))
        .collect();
    let numbers = NUMBERS.name;
    assert_eq!(
        found,
        [
            ("called", PURE_VALUE.name, Basis::Kernel),
            ("pair", numbers, Basis::Folds(1)),
            ("pair", numbers, Basis::Folds(1)),
            ("one_more", numbers, Basis::Linear),
        ]
    );
    assert_ne!(claims[1].key, claims[2].key);
    assert_eq!(taken(Plugin::new()), Ok(Vec::new()));
}

#[test]
fn a_result_is_about_one_program_and_is_applied_once() {
    let rules = rules();
    let terms = Terms::of_build(&rules, "flick");
    let result = Plugin::new().fold("wraps", &[0]).result();
    assert!(accept(&BUILT.program, &result, &terms).is_ok());
    let after = Program::from_cbor(&result.program).expect("a program");
    assert_eq!(accept(&after, &result, &terms), Err(Denied::Input));
}

#[test]
fn one_change_without_evidence_that_holds_refuses_all_of_them() {
    let wrong = ExprKind::Lit(Lit::Int(7));
    let steps = Offered::Folds(fold_of(("wraps", &[0])).0);
    let forged = Plugin::new()
        .inline()
        .change(("wraps", &[0]), wrong, steps.clone());
    assert!(matches!(
        evidence(taken(forged)),
        Kept::Undecided(Undecided::Numbers(_))
    ));

    // the proof of one pair of parts says nothing about another pair
    let inlined = Plugin::new().inline();
    let proof = inlined.changes[0].evidence.clone();
    let next = body_of(&BUILT, "one_more_after");
    let moved = Plugin::new().change(("one_more", &[0]), next, proof);
    assert!(matches!(evidence(taken(moved)), Kept::Undecided(_)));

    let different = Plugin::new().fold("wraps", &[0]).linear("one_more_below");
    assert!(matches!(evidence(taken(different)), Kept::Different(_)));

    let mut assuming = Plugin::new().fold("wraps", &[0]);
    assuming.changes[0].assumes.push("branch 1".into());
    assert!(matches!(evidence(taken(assuming)), Kept::Undecided(_)));
}

/// In the old program `flip b` has the value of the whole body of `flip`. The
/// new one would never end.
#[test]
fn the_new_program_ends_where_the_old_one_did() {
    let endless = |function: &str| {
        Err(Denied::Evidence {
            function: format!("Lights.{function}"),
            why: Box::new(Kept::Stale(Stale::Recursive)),
        })
    };
    assert_eq!(
        taken(Plugin::new().body("flip", "calls_flip")),
        endless("flip")
    );

    // each of the two is right alone
    let (one, other) = (("flip", "calls_flop"), ("flop", "calls_flip"));
    for (function, after) in [one, other] {
        let claims = taken(Plugin::new().body(function, after)).expect("equal");
        assert_eq!(claims[0].basis, Basis::Cases(2));
    }
    let both = Plugin::new().body(one.0, one.1).body(other.0, other.1);
    assert_eq!(taken(both), endless("flip"));

    // and here one is right only with the other
    let calls = || Plugin::new().body("flip", "calls_twice");
    assert_eq!(taken(calls()), endless("flip"));
    let both = calls().body("calls_flip", "calls_flop");
    assert_eq!(taken(both).map(|claims| claims.len()), Ok(2));

    // a recursive function may have a new part that does not call it
    let light = BUILT.source().lights(("turn", &[0, 1, 1]));
    let light = light.expect("a region").region().body.kind.clone();
    let inner = Plugin::new().change(("repeated", &[0, 1]), light, Offered::EveryCase);
    let claims = taken(inner).expect("equal");
    assert_eq!(claims[0].basis, Basis::Cases(3));
}

#[test]
fn a_part_that_no_change_names_is_as_it_was() {
    let unclaimed = || {
        Err(Denied::Unclaimed {
            module: "Lights".into(),
        })
    };
    let mut silent = Plugin::new().fold("wraps", &[0]);
    silent.changes.clear();
    assert_eq!(taken(silent), unclaimed());

    let mut more = Plugin::new().fold("wraps", &[0]);
    more.part("pair", &[0, 1]).kind = ExprKind::Lit(Lit::Int(2));
    assert_eq!(taken(more), unclaimed());

    // the evidence is about the value, and the type is no longer that of it
    let mut retyped = Plugin::new().fold("wraps", &[0]);
    retyped.part("wraps", &[0]).ty = Some(TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Bool".into(),
        args: Vec::new(),
    }));
    let found = taken(retyped);
    let wrong = matches!(&found, Err(Denied::Evidence { why, .. })
        if matches!(**why, Kept::Stale(Stale::Form(_))));
    assert!(wrong, "{found:?}");

    let mut exports = Plugin::new();
    for ir in &mut exports.program.modules {
        ir.exports.values.clear();
    }
    assert_eq!(taken(exports), unclaimed());

    let mut fewer = Plugin::new();
    fewer.program.modules.clear();
    assert_eq!(
        taken(fewer),
        Err(Denied::Unclaimed {
            module: String::new()
        })
    );
}

#[test]
fn each_change_has_a_place_of_its_own() {
    let twice = Plugin::new().fold("wraps", &[0]).fold("wraps", &[0]);
    assert!(matches!(taken(twice), Err(Denied::Overlap { .. })));

    let mut inside = Plugin::new().fold("pair", &[0, 0]);
    let mut outer = inside.changes[0].clone();
    outer.path = vec![0];
    outer.evidence = Offered::Linear;
    inside.changes.push(outer);
    assert!(matches!(taken(inside), Err(Denied::Overlap { .. })));

    let mut nowhere = Plugin::new().fold("wraps", &[0]);
    nowhere.changes[0].path = vec![0, 9];
    let place = Denied::Place {
        function: "Lights.wraps".into(),
        why: NotTaken::Nowhere,
    };
    assert_eq!(taken(nowhere), Err(place));
}

/// A result has no field for a profile, a rule or a registry. What the evidence
/// is about decides the profile, and the host says which ones it takes.
#[test]
fn the_host_names_the_profiles_and_the_rules() {
    let rules = rules();
    let terms = Terms::of_build(&rules, "flick");
    let pure = Terms {
        profiles: &[PURE_VALUE],
        ..terms.clone()
    };
    let folded = Plugin::new().inline().fold("wraps", &[0]).result();
    let refused = Denied::Profile {
        function: "Lights.wraps".into(),
        name: NUMBERS.name,
    };
    assert_eq!(accept(&BUILT.program, &folded, &pure), Err(refused));

    let inlined = Plugin::new().inline().result();
    assert!(accept(&BUILT.program, &inlined, &pure).is_ok());
    let mut without = terms.clone();
    without.rules.clear();
    let found = accept(&BUILT.program, &inlined, &without);
    assert!(matches!(evidence(found), Kept::Undecided(_)));
    let mut other = terms;
    other.target.component = ArtifactHash::from_payload(b"another compiler");
    let found = accept(&BUILT.program, &inlined, &other);
    assert!(matches!(evidence(found), Kept::Undecided(_)));
}

#[test]
fn bytes_of_a_program_are_no_result_with_evidence() {
    assert_eq!(Certified::read(&BUILT.program.to_cbor()), None);
    assert_eq!(Certified::read(b""), None);
    let bytes = Plugin::new()
        .fold("wraps", &[0])
        .result()
        .encode()
        .expect("bytes");
    for end in [bytes.len() - 1, bytes.len() / 2, 40] {
        assert!(matches!(Certified::read(&bytes[..end]), Some(Err(_))));
    }
}

#[test]
fn the_chain_says_who_changed_what_in_which_order() {
    let step = |plugin: &str, parts: Option<Plugin>| Step {
        plugin: plugin.into(),
        component: ArtifactHash::from_payload(plugin.as_bytes()),
        output: ArtifactHash::from_payload(b"output"),
        claims: parts.map(|plugin| taken(plugin).expect("evidence")),
    };
    let one = step("one", Some(Plugin::new().fold("wraps", &[0])));
    let two = step("two", Some(Plugin::new().linear("one_more_after")));
    let legacy = step("legacy", None);
    let chain = |steps: &[&Step]| {
        let mut chain = Chain::new(ArtifactHash::from_payload(b"input"));
        for step in steps {
            chain.push((*step).clone());
        }
        chain
    };
    let chains = [
        chain(&[&one, &two]),
        chain(&[&two, &one]),
        chain(&[&one, &legacy, &two]),
        chain(&[&one]),
        chain(&[&one, &legacy]),
    ];
    let digests: Vec<_> = chains.iter().map(Chain::digest).collect();
    for (at, digest) in digests.iter().enumerate() {
        assert!(!digests[..at].contains(digest), "{at}");
    }
    let certified = chains.each_ref().map(|chain| chain.certified().len());
    assert_eq!(certified, [2, 2, 1, 1, 1]);

    let mut claimed = one.clone();
    claimed.claims = two.claims.clone();
    assert_ne!(chain(&[&one]).digest(), chain(&[&claimed]).digest());
}
