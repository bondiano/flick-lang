//! Regions taken out of a compiled program, and replacements put back.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::rc::Rc;

use flick_ir::{
    Arm, Expr, ExprKind, ItemKind, Lit, Module, Pat as IrPat, Program as IrProgram, Stmt, validate,
};

use super::{NotTaken, Scope, Source, Stale, Taken, truth};
use crate::ir::builtins::builtin_module_of;
use crate::ir::identity::closed_tests::materialize_fixture;
use crate::ir::identity::{
    ClosedCode, FactHash, ModuleIdentity, builtin_provenance, close_modules, interfaces_hash,
};
use crate::ir::lower::contracts::lang_types;
use crate::logic::contract::LangTypes;
use crate::logic::rewrite::{PURE_VALUE, Plan, Refusal};
use crate::logic::{Cert, Ctor, Def, Pat, Rule, Term, prove, show_equation, term};

#[path = "region_certified_tests.rs"]
mod certified;
#[path = "region_replace_tests.rs"]
mod replace;

const LIGHTS: &str = "\
module Lights exposing (..)

import Int

type Light = | Red | Green | Blue

next : Light -> Light
let next light = match light with
  | Red -> Green
  | Green -> Blue
  | Blue -> Red

back : Light -> Light
let back light = match light with
  | Red -> Blue
  | Green -> Red
  | Blue -> Green

turn : Light -> Light
let turn light = back (next light)

choose : Bool -> Light -> Light
let choose go light =
  if go then (match light with
    | Red -> next light
    | other -> back other)
  else back light

hidden : Light -> Light
let hidden light = match light with
  | Red ->
    let light = Blue
    next light
  | other -> next other

spin : Light -> Light
let rec spin light = spin light

measure : Light -> Light
foreign pure measure from global \"Math.sin\"

looped : Light -> Light
let looped light = back (spin light)

asked : Light -> Light
let asked light = back (measure light)

divided : Int -> Int -> Int
let divided a b = Int.unsafe_div a b

counted : Light -> Light
let counted light =
  let mut seen = light
  seen = next light
  back seen

local_call : (Light -> Light) -> Light -> Light
let local_call f light = back (f light)

first : (Light, Light) -> Light
let first both = match both with | (light, _) -> light

last : (Light, Light) -> Light
let last both = match both with | (_, light) -> light

copied : (Light, Light) -> (Light, Light)
let copied both = (first both, last both)

effect Ask =
  ask : Unit -> Light

paired : Light ->{Ask} (Light, Light)
let paired light = (light, Ask.ask ())
";

struct Built {
    program: IrProgram,
    provenance: BTreeMap<String, ModuleIdentity>,
    closed: ClosedCode,
    interfaces: FactHash,
    lang: LangTypes,
}

fn build(source: &str) -> Built {
    build_with(source, &[])
}

/// The program with the code of these modules of the standard library.
fn build_with(source: &str, library: &[&str]) -> Built {
    build_all(&[("src/Lights.fl", source)], library)
}

/// The last file is the entry.
fn build_all(files: &[(&str, &str)], library: &[&str]) -> Built {
    let entry = files.last().expect("a file").0;
    let (_, _, mut program, sidecar) =
        materialize_fixture(Path::new("/region"), "ex/app", files, &[entry]);
    let mut provenance = sidecar.provenance;
    if !library.is_empty() {
        let modules = library.iter().map(|name| {
            let found = builtin_module_of(name, false).expect("a built-in module");
            found.module.clone()
        });
        program.modules.splice(0..0, modules);
        provenance.extend(builtin_provenance());
    }
    let closed = close_modules(&program.modules, &provenance);
    Built {
        program,
        provenance,
        closed,
        interfaces: interfaces_hash(&sidecar.contracts.modules).expect("a digest"),
        lang: lang_types(),
    }
}

impl Built {
    fn source(&self) -> Source<'_> {
        Source {
            modules: &self.program.modules,
            provenance: &self.provenance,
            closed: &self.closed,
            interfaces: self.interfaces,
            lang: &self.lang,
        }
    }
}

const TURN: (&str, &[u32]) = ("turn", &[0]);

impl<'a> Source<'a> {
    fn lights(&self, (function, path): (&'a str, &[u32])) -> Result<Taken<'a>, NotTaken> {
        self.take("Lights", function, path)
    }
}

fn plan<'a>(assumes: &'a [&'a str]) -> Plan<'a> {
    Plan {
        profile: (PURE_VALUE.name, PURE_VALUE.version),
        laws: &[],
        assumes,
    }
}

/// The part of `taken` that is its local `name`.
fn local(taken: &Taken, name: &str) -> Expr {
    Expr::new(ExprKind::Local(name.into()), taken.region().body.span)
}

fn light(taken: &Taken, built: &Built, name: &str) -> Expr {
    let mut items = (built.program.modules.iter()).flat_map(|ir| &ir.items);
    let constructor = items.find_map(|item| match &item.kind {
        ItemKind::Constructor(constructor) if constructor.name == name => Some(constructor),
        _ => None,
    });
    let constructor = constructor.expect("a colour").clone();
    Expr::new(ExprKind::Con(constructor), taken.region().body.span)
}

/// One case for each colour, and nothing more in any.
fn by_colour(taken: &Taken, local: &str) -> Cert {
    let span = taken.region().body.span;
    let refl = || Cert {
        kind: Rule::Refl,
        span,
    };
    let case = |name: &str| {
        let constructor = Ctor {
            module: "Lights".into(),
            ty: "Light".into(),
            name: name.into(),
            arity: 0,
        };
        (Pat::Con(Rc::new(constructor), Vec::new()), refl())
    };
    let cases = ["Red", "Green", "Blue"].map(case).into();
    Cert {
        kind: Rule::Case(local.into(), cases),
        span,
    }
}

/// What the whole program says about `module` in it.
fn problems(built: &Built, module: Module) -> Vec<String> {
    let mut program = built.program.clone();
    let files: BTreeSet<_> = (program.modules.iter())
        .flat_map(|ir| &ir.items)
        .map(|item| item.span.file)
        .collect();
    let old = program.modules.iter_mut().find(|ir| ir.name == module.name);
    *old.expect("the module") = module;
    validate(
        &program,
        &|name| matches!(name, "Int" | "List.Core"),
        &files,
    )
}

#[test]
fn a_proved_replacement_goes_back_to_where_the_region_stood() {
    let built = build(LIGHTS);
    let source = built.source();
    let taken = source.lights(TURN).expect("a region");
    let candidate = local(&taken, "light");

    let admitted = source.admit(&taken, plan(&[])).expect("admitted");
    let names = (&source as &_, &built.lang);
    let (statement, data) = admitted
        .statement(term(&candidate).expect("a term"), names)
        .expect("total");
    let by_case = by_colour(&taken, "light");
    assert_eq!(prove(&statement, &by_case, &data, &source, &[]), Ok(()));

    let checked = source.candidate(&taken, &candidate).expect("an address");
    let module = source.put(&taken, &checked, &candidate).expect("the same");
    assert_eq!(problems(&built, module.clone()), Vec::<String>::new());

    // what now stands there is the candidate, under the address it was checked by
    let mut after = build(LIGHTS);
    *(after.program.modules.iter_mut())
        .find(|ir| ir.name == "Lights")
        .expect("the module") = module;
    after.closed = close_modules(&after.program.modules, &after.provenance);
    let again = after
        .source()
        .lights(TURN)
        .expect("a region")
        .term()
        .clone();
    assert_eq!(again, checked);
    assert_ne!(&again, taken.term());
}

#[test]
fn a_region_put_back_as_it_was_changes_nothing() {
    let built = build(LIGHTS);
    let source = built.source();
    let places: [(&str, &[u32]); 4] = [
        TURN,
        ("turn", &[0, 1]),
        ("choose", &[0, 1, 2]),
        ("hidden", &[0, 1]),
    ];
    for place in places {
        let taken = source.lights(place).expect("a region");
        let body = taken.region().body.clone();
        let module = source.put(&taken, taken.term(), &body).expect("the same");
        let old = built.program.modules.iter().find(|ir| ir.name == "Lights");
        assert_eq!(Some(&module), old, "{place:?}");
    }
}

#[test]
fn a_region_is_bound_to_the_source_it_was_taken_from() {
    let built = build(LIGHTS);
    let source = built.source();
    let taken = source.lights(TURN).expect("a region");
    let candidate = local(&taken, "light");
    let checked = source.candidate(&taken, &candidate).expect("an address");
    let put = |text: String| {
        let edited = build(&text);
        let put = edited.source().put(&taken, &checked, &candidate);
        put.map(|_| ())
    };
    assert_eq!(put(LIGHTS.into()), Ok(()));
    // neither the lines nor another function are a part of what was checked
    assert_eq!(
        put(LIGHTS.replace(
            "light = back (next light)",
            "light =\n  // now\n  back (next light)"
        )),
        Ok(())
    );
    assert_eq!(
        put(LIGHTS.replace("let light = Blue", "let light = Green")),
        Ok(())
    );
    // the region, what it calls, and the type it is of are
    for (from, to) in [
        ("back (next light)", "next (back light)"),
        ("| Blue -> Red", "| Blue -> Blue"),
    ] {
        assert_eq!(
            put(LIGHTS.replacen(from, to, 1)),
            Err(Stale::Region),
            "{to}"
        );
    }
    let other = light(&taken, &built, "Red");
    assert_eq!(
        source.put(&taken, &checked, &other).err(),
        Some(Stale::Candidate)
    );
}

/// The two functions differ only for a colour that is not there yet, and the
/// body of neither would name it.
#[test]
fn a_region_is_bound_to_the_types_of_its_program() {
    let old = "\
module Lights exposing (main)

type Light = | Red | Green | Blue

warm : Light -> Bool
let warm light = match light with
  | Blue -> false
  | other -> true

lit : Light -> Bool
let lit light = match light with
  | Red -> true
  | Green -> true
  | other -> false

main : Light -> Bool
let main light = warm light
";
    let new = build(&old.replace("| Blue\n\n", "| Blue | White\n\n"));
    let old = build(old);
    let source = old.source();
    let taken = source.lights(("main", &[0])).expect("a region");
    let other = new.source();
    let other = other.lights(("main", &[0])).expect("a region");
    assert_eq!(taken.term(), other.term());
    let body = taken.region().body;
    let put = |built: &Built| built.source().put(&taken, other.term(), body).map(|_| ());
    assert_eq!(put(&old), Ok(()));
    assert_eq!(put(&new), Err(Stale::Region));
}

/// The facts of a place, each as the kernel shows it.
fn facts(taken: &Taken) -> Vec<(String, String)> {
    (taken.region().facts.iter())
        .map(|(name, fact)| (name.to_string(), show_equation(fact)))
        .collect()
}

#[test]
fn a_fact_holds_in_its_branch() {
    let built = build(LIGHTS);
    let source = built.source();
    let found = |function, path: &[u32]| facts(&source.lights((function, path)).expect("a region"));
    let fact = |name: &str, text: &str| (name.to_owned(), text.to_owned());
    let yes = || fact("branch 1", "go = true");
    let no = || fact("branch 1", "go = false");

    assert_eq!(found("choose", &[0]), []);
    assert_eq!(found("choose", &[0, 0]), []);
    assert_eq!(found("choose", &[0, 1]), [yes()]);
    assert_eq!(found("choose", &[0, 2]), [no()]);
    assert_eq!(
        found("choose", &[0, 1, 1]),
        [yes(), fact("branch 2", "light = Red")]
    );
    assert_eq!(
        found("choose", &[0, 1, 2]),
        [yes(), fact("branch 2", "light = other")]
    );

    // `next light` is `Green` where `light` is `Red`, and only there
    let proved = |path: &[u32], assumes: &[&str]| {
        let taken = source.lights(("choose", path)).expect("a region");
        let admitted = source.admit(&taken, plan(assumes))?;
        let candidate = term(&light(&taken, &built, "Green")).expect("a term");
        let (statement, data) = admitted.statement(candidate, (&source, &built.lang))?;
        let span = taken.region().body.span;
        let cert = |kind| Cert { kind, span };
        let fact = Rule::Fact("branch 2".into());
        let next = Term::Def(Rc::new(Def::Value {
            module: "Lights".into(),
            name: "next".into(),
        }));
        let at = Term::App(Rc::new(next), Rc::new(Term::Var("x".into())));
        let by_fact = cert(Rule::Cong("x".into(), at, Box::new(cert(fact))));
        Ok::<_, Refusal>(prove(&statement, &by_fact, &data, &source, &[]).is_ok())
    };
    assert_eq!(proved(&[0, 1, 1], &["branch 2"]), Ok(true));
    assert_eq!(proved(&[0, 1, 1], &[]), Ok(false));
    assert_eq!(
        proved(&[0, 2], &["branch 2"]),
        Err(Refusal::Assumption {
            name: "branch 2".into()
        })
    );
}

/// Lowering gives a local that hides another a name of its own. A pass may not.
#[test]
fn a_fact_is_about_the_names_in_force() {
    let span = build(LIGHTS).program.modules[0].items[0].span;
    let expr = |kind| Expr::new(kind, span);
    let read = |name: &str| expr(ExprKind::Local(name.into()));
    let bind = |name: &str, value: Expr| Stmt::Let {
        pat: IrPat::Bind(name.into()),
        binder_types: Vec::new(),
        value,
    };
    let mut scope = Scope::default();
    let after = |scope: &mut Scope, stmts: &[Stmt]| {
        for stmt in stmts {
            scope.after(stmt);
        }
        let facts = scope.facts.iter().map(|(name, _)| name.to_string());
        facts.collect::<Vec<_>>()
    };
    scope.branch(&read("x"), Some(truth(true)), &[]);
    let both = [bind("y", read("x")), bind("z", read("y"))];
    assert_eq!(after(&mut scope, &both), ["branch 1", "let y", "let z"]);
    assert_eq!(
        after(&mut scope, &[bind("x", read("w"))]),
        ["let z", "let x"]
    );
    // the `z` that is read is not the one that is bound
    assert_eq!(after(&mut scope, &[bind("z", read("z"))]), ["let x"]);

    let arm = Arm {
        pat: IrPat::Bind("x".into()),
        guard: None,
        body: read("x"),
        binder_types: Vec::new(),
    };
    let inner = expr(ExprKind::Match(Box::new(read("x")), vec![arm]));
    scope.enter(&inner, 1).expect("the arm");
    assert_eq!(after(&mut scope, &[]), [] as [&str; 0]);
}

/// A proof of a program may be about a list. What a rule or a case split says
/// of one is not checked, so the two stay apart.
const LISTS: &str = "
many : Light -> List Light
let many light = [next light]

single : Light -> Light
let single light = match [light] with
  | [one] -> one
  | _ -> Red

latest_of : List Light -> Light
let rec latest_of lights = match lights with
  | [] -> Red
  | [_, ...rest] -> latest_of rest

recent : Light -> Light
let recent light = latest_of [light]
";

#[test]
fn what_may_not_end_with_a_value_is_no_region() {
    let built = build(&format!("{LIGHTS}{LISTS}"));
    let source = built.source();
    let why = |function: &str, path: &[u32]| {
        let taken = built.source().take("Lights", function, path);
        let taken = taken.map_err(|why| format!("{why:?}"));
        match taken.map(|taken| source.admit(&taken, plan(&[])).err()) {
            Ok(None) => "admitted".to_owned(),
            Ok(Some(refused)) => refused.to_string(),
            Err(why) => why,
        }
    };
    assert_eq!(why("turn", &[0]), "admitted");
    for (function, refused) in [
        ("looped", "`Lights.spin` names itself"),
        // code of the host has no address, whatever its type says
        ("asked", "NoAddress"),
        ("divided", "NoAddress"),
        ("counted", "a mutable variable"),
        ("local_call", "`f` may hold a function"),
        // the pair is a value, and one part of it asks
        ("paired", "a call with effects"),
        ("many", "`List` is outside the domain"),
        ("single", "`List` is outside the domain"),
        ("recent", "`List` is outside the domain"),
    ] {
        let why = why(function, &[0]);
        assert!(why.contains(refused), "{function}: {why}");
    }
    assert_eq!(why("paired", &[0, 0]), "admitted");
    assert_eq!(why("turn", &[0, 7]), "Nowhere");
    assert_eq!(why("elsewhere", &[]), "Nowhere");
}

#[test]
fn a_region_may_be_the_whole_function() {
    let built = build(LIGHTS);
    let taken = built
        .source()
        .take("Lights", "turn", &[])
        .expect("a region");
    let whole = taken.region();
    assert_eq!(whole.ty.to_string(), "Light -> Light");
    assert_eq!((whole.locals.len(), whole.facts.len()), (0, 0));
}

/// A program may give `local_call` a function that never ends. The kernel
/// speaks only of those that do, so it finds a body that calls `f` and drops
/// what it gives equal to one that does not.
#[test]
fn a_region_that_takes_a_function_is_left_as_it_is() {
    let built = build(LIGHTS);
    let source = built.source();
    let admit = |function| {
        let taken = source.take("Lights", function, &[]).expect("a region");
        source.admit(&taken, plan(&[])).err()
    };
    let ty = "(Light -> Light) -> Light -> Light".to_owned();
    assert_eq!(admit("local_call"), Some(Refusal::Takes { ty }));
    assert_eq!(admit("choose"), None);
}

/// `copied` gives a new pair, and a caller that holds the only one may write to
/// it. `both` has the same value and is the pair of the caller.
#[test]
fn what_a_function_says_of_its_owners_stays_true() {
    let built = build(LIGHTS);
    let source = built.source();
    let put = |function, candidate| {
        let taken = source.take("Lights", function, &[0]).expect("a region");
        let candidate = local(&taken, candidate);
        let checked = source.candidate(&taken, &candidate).expect("an address");
        source.put(&taken, &checked, &candidate).err()
    };
    assert_eq!(put("copied", "both"), Some(Stale::Ownership));
    assert_eq!(put("turn", "light"), None);
}

/// The proposer names what it likes: the place decides what there is.
#[test]
fn a_replacement_names_only_what_its_place_binds() {
    let built = build(LIGHTS);
    let source = built.source();
    let taken = source.lights(TURN).expect("a region");
    let admitted = source.admit(&taken, plan(&[])).expect("admitted");
    let refused = |candidate: &Expr| {
        let candidate = term(candidate).expect("a term");
        admitted.statement(candidate, (&source, &built.lang)).err()
    };
    assert_eq!(refused(&local(&taken, "light")), None);
    let other = local(&taken, "other");
    assert!(matches!(refused(&other), Some(Refusal::Unbound { .. })));
    assert_eq!(source.candidate(&taken, &other), None);
    let number = Expr::new(ExprKind::Lit(Lit::Int(1)), other.span);
    assert!(matches!(refused(&number), Some(Refusal::Outside(_))));
}
