//! Parts that a term reads as something else than a backend does. Each is
//! refused, whatever the evidence says of the term.

use std::rc::Rc;
use std::sync::LazyLock;

use flick_ir::{
    Arm, Constructor, EnumLit, Expr, ExprKind, ItemKind, Lit, Param, Pat, Program, Rep, Stage,
    Stmt, TypeRef, is_name,
};

use super::super::{Built, LIGHTS, build_all};
use super::{Terms, rules};
use crate::ir::builtins::builtin_modules;
use crate::ir::region::certified::{Certified, Change, Claim, Denied, Offered, digest};
use crate::ir::region::{Kept, Source, Stale, part_mut};
use crate::logic::rewrite::proof::{Graph, Node, Proof, Scope, Step};
use crate::logic::rewrite::{Basis, PURE_VALUE, Undecided};
use crate::logic::{Equation, term};

const PLACES: &str = "
same : Light -> Light
let same light = back (next light)

falls : Light -> Light
let falls light = Red

least : Int -> Int
let least a = if a < 1 then 1 else a

zero : Float -> Float
let zero x = match x with
  | 0.0 -> x
  | _ -> 1.0

signed : Light -> Light
let signed light = match 0.0 with
  | -0.0 -> Green
  | _ -> Red

spelled : Light -> Light
let spelled light = match 16n with
  | 0x10n -> Green
  | _ -> Red

other : Light -> Light
let other light = match 16n with
  | 0x11n -> Green
  | _ -> Red

nothing : Light -> Light
let nothing light = match 0n with
  | -0b0n -> Green
  | _ -> Red

inner : Light -> Light
let inner light =
  let seen = next light
  let kept = back seen
  next kept

said : Bool -> Bool
let said go = if go then true else false
";

const CLOCKS: &str = "
module Clocks exposing (shown)

kept : Bool -> Bool
let kept go = go

shown : Bool -> Bool
let shown go = kept go
";

static BUILT: LazyLock<Built> = LazyLock::new(|| {
    let lights = format!("{LIGHTS}{PLACES}").replacen("import Int", "import Clocks\nimport Int", 1);
    build_all(
        &[("src/Clocks.fl", CLOCKS), ("src/Lights.fl", &lights)],
        &[],
    )
});

/// What the host says to `after` at a place of `Lights`.
fn offered(
    (function, path): (&str, &[u32]),
    after: Expr,
    evidence: Offered,
) -> Result<Vec<Claim>, Denied> {
    all_offered(vec![((function, path), after, &[], evidence)])
}

type Part<'a> = ((&'a str, &'a [u32]), Expr, &'a [&'a str], Offered);

fn all_offered(parts: Vec<Part>) -> Result<Vec<Claim>, Denied> {
    sent(parts, &Terms::of_build(&rules(), "flick"))
}

fn sent(parts: Vec<Part>, terms: &Terms) -> Result<Vec<Claim>, Denied> {
    let mut program = BUILT.program.clone();
    let mut changes = Vec::new();
    for ((function, path), after, assumes, evidence) in parts {
        let module = (program.modules.iter_mut()).find(|ir| ir.name == "Lights");
        let part = part_mut(module.expect("the module"), function, path).expect("a part");
        part.kind = after.into_kind();
        changes.push(Change {
            module: "Lights".into(),
            function: function.into(),
            path: path.to_vec(),
            assumes: assumes.iter().map(|&name| name.to_owned()).collect(),
            evidence,
        });
    }
    let input = BUILT.program.to_cbor();
    let sent = Certified {
        input: digest(&input),
        program: program.to_cbor(),
        changes,
    };
    let read = Certified::read(&sent.encode().expect("bytes")).expect("a result");
    let read = read.expect("the form of one");
    let written = Program::from_cbor(&read.program).expect("a program");
    let given = (&BUILT.program.modules[..], &input[..]);
    let accepted = (BUILT.source()).accept(given, (&read, &written.modules), terms)?;
    Ok(accepted.claims().to_vec())
}

/// A result with many changes may not take the time of each of them.
#[test]
fn the_changes_of_one_result_share_their_work() {
    let rules = rules();
    let same = || {
        let after = part("same", &[0]);
        (("same", &[0][..]), after, &[][..], Offered::EveryCase)
    };
    let inner = || {
        let after = part("inner", &[0]);
        (("inner", &[0][..]), after, &[][..], Offered::EveryCase)
    };
    let least = |work| {
        let mut terms = Terms::of_build(&rules, "flick");
        terms.work = work;
        terms
    };
    let one = (1..100)
        .map(|n| n * 100)
        .find(|&work| sent(vec![same()], &least(work)).is_ok());
    let one = one.expect("enough");
    assert!((1_000..5_000).contains(&one), "{one}");
    let both = || vec![same(), inner()];
    let work = Denied::Work {
        function: "Lights.inner".into(),
    };
    for left in [0, 500, 1_010] {
        assert_eq!(sent(both(), &least(one + left)), Err(work.clone()));
    }
    assert_eq!(
        sent(both(), &least(3 * one)).map(|claims| claims.len()),
        Ok(2)
    );
}

/// That a part is refused before its evidence is looked at, and what is said.
fn refused(found: Result<Vec<Claim>, Denied>) -> String {
    match found {
        Err(Denied::Evidence { why, .. }) => match *why {
            Kept::Stale(Stale::Form(why)) => why,
            other => panic!("{other:?}"),
        },
        other => panic!("{other:?}"),
    }
}

/// The part that stands at a place.
fn part(function: &str, path: &[u32]) -> Expr {
    let mut program = BUILT.program.clone();
    let module = (program.modules.iter_mut()).find(|ir| ir.name == "Lights");
    let part = part_mut(module.expect("the module"), function, path);
    part.expect("a part").clone()
}

fn typed(kind: ExprKind) -> Expr {
    let falls = part("falls", &[0]);
    Expr::with_ty(kind, falls.span, falls.ty.clone())
}

fn colour(name: &str) -> Constructor {
    let items = BUILT.program.modules.iter().flat_map(|ir| &ir.items);
    let mut constructors = items.filter_map(|item| match &item.kind {
        ItemKind::Constructor(found) if found.name == name => Some(found.clone()),
        _ => None,
    });
    constructors.next().expect("a colour")
}

fn light(name: &str) -> Expr {
    typed(ExprKind::Con(colour(name)))
}

fn local(name: &str) -> Expr {
    typed(ExprKind::Local(name.into()))
}

fn number(n: i32) -> Expr {
    let one = part("least", &[0, 1]);
    Expr::with_ty(ExprKind::Lit(Lit::Int(n)), one.span, one.ty.clone())
}

fn light_type() -> TypeRef {
    light("Red").ty.clone().expect("a type")
}

fn bind(name: &str) -> Pat {
    Pat::Bind(name.into())
}

fn block(names: &[(&str, Expr)], result: Expr) -> Expr {
    let lets = (names.iter()).map(|(name, value)| Stmt::let_bind(bind(name), value.clone()));
    let (span, ty) = (result.span, result.ty.clone());
    Expr::with_ty(ExprKind::Block(lets.collect(), Box::new(result)), span, ty)
}

/// `(fun … -> body) …` with the arguments.
fn applied(params: Vec<Pat>, body: Expr, args: Vec<Expr>) -> Expr {
    let arrow = |result: TypeRef| {
        TypeRef::new(flick_ir::IrType::Fun {
            param: light_type(),
            stage: Stage::Pure,
            result,
        })
    };
    let span = body.span;
    let mut ty = params.iter().fold(light_type(), |ty, _| arrow(ty));
    let params = (params.into_iter())
        .map(|pat| Param {
            pat,
            stage: Stage::Pure,
            ty: Some(light_type()),
            binder_types: Vec::new(),
        })
        .collect();
    let body = Box::new(body);
    let mut call = Expr::with_ty(ExprKind::Lambda { params, body }, span, Some(ty.clone()));
    for arg in args {
        if let flick_ir::IrType::Fun { result, .. } = &*ty.clone() {
            ty = result.clone();
        }
        let app = ExprKind::App {
            func: Box::new(call),
            arg: Box::new(arg),
            stage: Stage::Pure,
            arg_first: false,
        };
        call = Expr::with_ty(app, span, Some(ty.clone()));
    }
    call
}

fn arm(pat: Pat, body: Expr) -> Arm {
    Arm {
        pat,
        binder_types: Vec::new(),
        guard: None,
        body,
    }
}

const FALLS: (&str, &[u32]) = ("falls", &[0]);

#[test]
fn a_part_as_the_compiler_writes_it_is_taken() {
    // the same names again, and new ones that a source program may have
    let same = part("inner", &[0]);
    assert!(offered(("inner", &[0]), same, Offered::EveryCase).is_ok());
    let names = [("seen", light("Green")), ("fused_2", local("seen"))];
    let plain = block(&names, light("Red"));
    let claims = offered(FALLS, plain, Offered::EveryCase).expect("equal");
    assert_eq!(claims[0].basis, Basis::Cases(1));
    let call = applied(vec![bind("seen")], local("seen"), vec![light("Red")]);
    assert!(offered(FALLS, call, Offered::EveryCase).is_ok());
}

/// The optimizer moves a part over others, and `a` is then the other `a`.
#[test]
fn a_name_is_bound_once_in_a_function() {
    let every = || Offered::EveryCase;
    let twice = applied(
        vec![bind("seen"), bind("seen")],
        local("seen"),
        vec![light("Green"), light("Red")],
    );
    let why = refused(offered(FALLS, twice, every()));
    assert_eq!(why, "`seen` is bound twice in the function");

    let nested = block(
        &[("seen", light("Green"))],
        block(&[("seen", light("Red"))], local("seen")),
    );
    refused(offered(FALLS, nested, every()));

    let either = Pat::Or(vec![Pat::Wild, bind("seen")]);
    let kind = ExprKind::Match(Box::new(light("Red")), vec![arm(either, light("Red"))]);
    let why = refused(offered(FALLS, typed(kind), every()));
    assert_eq!(why, "the alternatives of a pattern bind different names");

    // a name of the function around the part
    let around = block(&[("light", light("Red"))], local("light"));
    refused(offered(FALLS, around, every()));
    let around = block(&[("kept", light("Red"))], part("inner", &[0, 0]));
    refused(offered(("inner", &[0, 0]), around, every()));

    // and each of the two parts is right alone
    let one = |colour| block(&[("seen", light(colour))], light("Green"));
    let arms: [&[u32]; 2] = [&[0, 1], &[0, 2]];
    let first = ("next", arms[0]);
    assert!(offered(first, one("Red"), every()).is_ok());
    let second = block(&[("seen", light("Red"))], light("Blue"));
    let both = vec![
        (first, one("Red"), &[][..], every()),
        (("next", arms[1]), second, &[][..], every()),
    ];
    refused(all_offered(both));
}

/// A backend writes the name of a local as it is.
#[test]
fn a_new_name_is_one_of_a_source_program() {
    let code = "x = (console.log(\"owned\"), 1), y";
    let names = [
        code,
        "",
        "_",
        "1st",
        "a b",
        "Red",
        "$L_Lights",
        "$unused0",
        "seen$1",
        "é",
    ];
    for name in names {
        let after = block(&[(name, light("Green"))], light("Red"));
        let why = refused(offered(FALLS, after, Offered::EveryCase));
        assert_eq!(why, format!("`{name}` is no name for a new local"));

        let one = number(1);
        let after = block(&[(name, one.clone())], one);
        refused(offered(("least", &[0, 1]), after, Offered::Linear));
    }
    // it would hide the function from the code beside it
    let hides = block(&[("next", light("Green"))], light("Red"));
    let why = refused(offered(FALLS, hides, Offered::EveryCase));
    assert_eq!(why, "`next` is a name of the module");
}

#[test]
fn an_ignored_argument_hides_no_local() {
    let ignores = applied(vec![Pat::Wild], local("$unused0"), vec![light("Red")]);
    let read = term(&block(&[("$unused0", light("Green"))], ignores)).expect("a term");
    let shown = format!("{read:?}");
    assert_eq!(shown.matches("$unused0").count(), 2, "{shown}");
}

/// What a constructor is at run time is in each use of it.
#[test]
fn a_constructor_is_the_declared_one() {
    let red = || colour("Red");
    let blue = Rep::Literal(EnumLit::String("Blue".into()));
    let changed = [
        Constructor { rep: blue, ..red() },
        Constructor { dicts: 1, ..red() },
        Constructor {
            rep: Rep::Unboxed,
            ..red()
        },
    ];
    for constructor in changed {
        let after = typed(ExprKind::Con(constructor.clone()));
        let why = refused(offered(FALLS, after, Offered::EveryCase));
        assert_eq!(why, "`Lights.Red` is not as the program declares it");

        let arms = vec![
            arm(Pat::Con(constructor, Vec::new()), light("Red")),
            arm(Pat::Wild, light("Red")),
        ];
        let after = typed(ExprKind::Match(Box::new(local("light")), arms));
        refused(offered(FALLS, after, Offered::EveryCase));
    }
    let unknown = Constructor {
        ty: "Dark".into(),
        ..red()
    };
    let after = typed(ExprKind::Con(unknown));
    refused(offered(FALLS, after, Offered::EveryCase));
}

#[test]
fn a_function_takes_an_argument_and_a_tuple_has_two_parts() {
    let after = applied(Vec::new(), light("Red"), Vec::new());
    let why = refused(offered(FALLS, after, Offered::EveryCase));
    assert_eq!(why, "a function takes no argument");

    let single = typed(ExprKind::Tuple(vec![light("Green")]));
    let after = typed(ExprKind::Match(
        Box::new(single),
        vec![arm(Pat::Tuple(vec![Pat::Wild]), light("Red"))],
    ));
    let why = refused(offered(FALLS, after, Offered::EveryCase));
    assert_eq!(why, "a tuple has fewer than two parts");
}

/// What a backend reads of a type is compared only where both sides have one.
#[test]
fn each_expression_of_a_new_part_has_its_type() {
    let mut untyped = applied(vec![bind("seen")], local("seen"), vec![light("Red")]);
    if let ExprKind::App { arg, .. } = &mut untyped.kind {
        arg.ty = None;
    }
    let after = untyped;
    let why = refused(offered(FALLS, after, Offered::EveryCase));
    assert_eq!(why, "an expression has no type");

    let mut call = applied(vec![bind("seen")], local("seen"), vec![light("Red")]);
    if let ExprKind::App { func, .. } = &mut call.kind
        && let ExprKind::Lambda { params, .. } = &mut func.kind
    {
        params[0].ty = None;
    }
    let why = refused(offered(FALLS, call, Offered::EveryCase));
    assert_eq!(why, "`seen` has no type");
}

#[test]
fn a_big_integer_is_its_digits() {
    let digits = |n: &str| typed(ExprKind::Lit(Lit::BigInt(n.into())));
    for n in [
        "", "-", "1n, 2", "0x", "0xg", "1_000", "+1", "0b2", "0o8", "--1",
    ] {
        let after = block(&[("seen", digits(n))], light("Red"));
        let why = refused(offered(FALLS, after, Offered::EveryCase));
        assert_eq!(why, format!("`{n}` is no integer"));
    }
}

/// `0.0` matches `-0.0` in a program, and the two are not equal: `1.0 / x` tells
/// them apart.
#[test]
fn a_literal_matches_as_in_a_program() {
    let red = || light("Red");
    let wrong = |function| match offered((function, &[0]), red(), Offered::EveryCase) {
        Err(Denied::Evidence { why, .. }) => assert!(matches!(*why, Kept::Different(_)), "{why:?}"),
        other => panic!("{function}: {other:?}"),
    };
    wrong("signed");
    wrong("spelled");
    wrong("nothing");
    let green = |function| offered((function, &[0]), light("Green"), Offered::EveryCase);
    for function in ["signed", "spelled", "nothing"] {
        assert!(green(function).is_ok(), "{function}");
    }
    assert!(offered(("other", &[0]), red(), Offered::EveryCase).is_ok());

    let nan = |sign: f64| Lit::Float(f64::NAN.copysign(sign));
    let float = part("zero", &[0, 2]);
    let scrutinee = Expr::with_ty(ExprKind::Lit(nan(1.0)), float.span, float.ty.clone());
    let arms = |first, rest| vec![arm(Pat::Lit(nan(-1.0)), first), arm(Pat::Wild, rest)];
    let matched = |first, rest| {
        let arms = arms(light(first), light(rest));
        typed(ExprKind::Match(Box::new(scrutinee.clone()), arms))
    };
    assert!(offered(FALLS, matched("Red", "Green"), Offered::EveryCase).is_ok());
    assert!(offered(FALLS, matched("Green", "Red"), Offered::EveryCase).is_err());
}

/// The branch of `0.0` is also the one of `-0.0`.
#[test]
fn a_branch_of_zero_says_nothing_of_the_sign() {
    let place = ("zero", &[0, 1][..]);
    let source = BUILT.source();
    let taken = source.lights(place).expect("a region");
    let kind = ExprKind::Lit(Lit::Float(0.0));
    let after = Expr::with_ty(
        kind,
        taken.region().body.span,
        taken.region().body.ty.clone(),
    );
    let rules = rules();
    let task = Terms::of_build(&rules, "flick").task(&taken, &PURE_VALUE);
    let checked = source.candidate(&taken, &after).expect("an address");
    let equation = Equation {
        ty: taken.region().ty.clone(),
        left: term(taken.region().body).expect("a term"),
        right: term(&after).expect("a term"),
    };
    let fact = (Rc::from("branch 1"), equation.clone());
    let graph = Graph {
        claim: super::super::super::replace::claim(&task, &checked).expect("a key"),
        registry: task.registry,
        scopes: vec![Scope::Given {
            locals: vec![("x".into(), taken.region().ty.clone())],
            facts: vec![fact],
        }],
        nodes: vec![Node {
            scope: 0,
            profile: (PURE_VALUE.name.into(), PURE_VALUE.version),
            equation,
            step: Step::Given("branch 1".into()),
        }],
    };
    let proof = Proof::decode(&graph.encode().expect("a graph")).expect("a proof");
    let found = all_offered(vec![(place, after, &["branch 1"], Offered::Proof(proof))]);
    let Err(Denied::Evidence { why, .. }) = found else {
        panic!("{found:?}");
    };
    assert!(
        matches!(*why, Kept::Undecided(Undecided::Refused(_))),
        "{why:?}"
    );
    assert!(
        taken.region().facts.is_empty(),
        "{:?}",
        taken.region().facts
    );
}

/// The release build of a module writes no other names for its importers.
#[test]
fn a_value_that_its_module_keeps_to_itself_is_not_named() {
    let call = |name: &str| {
        let mut call = part("said", &[0]);
        let global = ExprKind::Global {
            module: "Clocks".into(),
            name: name.into(),
            type_args: Vec::new(),
        };
        let clocks = BUILT.program.modules.iter().find(|ir| ir.name == "Clocks");
        let ty = (clocks.expect("the module").items.iter()).find_map(|item| match &item.kind {
            ItemKind::Value { name, body, .. } if name == "shown" => body.ty.clone(),
            _ => None,
        });
        let arg = Expr::with_ty(ExprKind::Local("go".into()), call.span, call.ty.clone());
        call.kind = ExprKind::App {
            func: Box::new(Expr::with_ty(global, call.span, ty)),
            arg: Box::new(arg),
            stage: Stage::Pure,
            arg_first: false,
        };
        offered(("said", &[0]), call, Offered::EveryCase)
    };
    assert_eq!(call("shown").map(|claims| claims.len()), Ok(1));
    assert_eq!(refused(call("kept")), "`Clocks` does not export `kept`");
}

/// Else a plugin could not move what the compiler wrote.
#[test]
fn the_expressions_of_the_library_are_as_a_new_part_has_to_be() {
    let modules = builtin_modules();
    let source = Source {
        modules,
        ..BUILT.source()
    };
    for ir in modules {
        let mut check = |body: &Expr| {
            body.walk_preorder(&mut |e| {
                let why = source.expression(&ir.name, e).err();
                // the compiler leaves a type out of code that it makes up itself
                let why = why.filter(|why| !why.ends_with("has no type"));
                assert_eq!(why, None, "{}", ir.name);
            });
            body.each_binder(&mut |name| assert!(is_name(name), "{}: {name}", ir.name));
        };
        ir.items.iter().for_each(|item| item.each_body(&mut check));
    }
}
