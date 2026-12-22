//! flick-core against the model on regions by use
//! (`src/check/regions/live.rs`): the leaks of the generator,
//! the programs that only hold a region past its `scope`, generated
//! programs, and cases by hand. The machine judges what is accepted: a
//! leak must be rejected because it reaches a use after close.
//! `cargo test -p flick-model --test model live_core:: -- --nocapture` prints the
//! counts; `LIVE_CORE_ROUNDS` sets how many programs are generated.

use crate::live_support;

use std::env;
use std::rc::Rc;

use flick_model::eval::Outcome;
use flick_model::generate;
use flick_model::syntax::{Arm, Const, Pat, Term};
use flick_model::types::{Caps, Kind, Row, Scheme, Stage, Type, Var};

use live_support::{core, g, open_in, probe, run, thunk_program, v, verdict};

/// xorshift: choices without a dependency.
struct Seeds(u64);

impl Seeds {
    fn next(&mut self) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        u32::try_from(self.0 >> 32).expect("32 bits")
    }

    fn choices(&mut self, most: u32) -> Vec<u32> {
        let n = self.next() % most;
        (0..n).map(|_| self.next()).collect()
    }
}

fn rounds() -> u32 {
    env::var("LIVE_CORE_ROUNDS")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(300)
}

/// The callback writes an outer cell inside a scope. Its written `^{s}`
/// admits owner-local storage as well as the region (B′).
#[test]
fn generated_region_callback_can_capture_a_cell() {
    let p = generate::program(&[3, 0, 0, 0, 0, 0, 0, 0, 1, 6, 3, 3, 0, 0, 0, 9, 10, 1, 0, 11]);
    let source = generate::source(&p);
    assert!(
        source.contains("^{s") && source.contains("Ref.set cell"),
        "{source}"
    );
    let errors = core(&p);
    assert!(errors.is_empty(), "{errors:?}\n{source}");
    verdict(&p).expect("a region-qualified callback can write an owner-local cell");
}

/// Every leak of the generator reaches a use after close, so flick-core
/// rejects each, as the model does.
#[test]
fn live_core_rejects_every_leak() {
    let mut seen = 0;
    let mut accepted = Vec::new();
    for path in 0..13 {
        let Some(p) = generate::leak_used(path) else {
            continue;
        };
        seen += 1;
        assert!(verdict(&p).is_err(), "path {path}: the model accepts");
        let errors = core(&p);
        println!("path {path}: {errors:?}");
        if errors.is_empty() {
            accepted.push(format!("path {path}:\n{}", generate::source(&p)));
        }
    }
    assert_eq!(seen, 11);
    assert!(
        accepted.is_empty(),
        "flick-core accepts leaks:\n{}",
        accepted.join("\n")
    );
}

/// `generate::holding`: what only holds a region past its `scope` is
/// accepted by flick-core and the model; with a use of it, rejected by both.
#[test]
fn live_core_on_holding() {
    let mut seeds = Seeds(0x2545_f491_4f6c_dd1d);
    let mut failures = Vec::new();
    let (mut held, mut used_rejected) = (0, 0);
    for _ in 0..rounds() {
        let c = seeds.choices(256);
        for used in [false, true] {
            let p = generate::holding(&c, used);
            let (model, errors) = (verdict(&p), core(&p));
            let agree = if used {
                used_rejected += usize::from(!errors.is_empty());
                model.is_err() && !errors.is_empty()
            } else {
                held += usize::from(errors.is_empty());
                model.is_ok() && errors.is_empty()
            };
            if !agree && failures.len() < 8 {
                failures.push(format!(
                    "used {used}: model {model:?}; flick-core {errors:?}\n{}",
                    generate::source(&p)
                ));
            }
        }
    }
    println!(
        "holding: {} shapes; flick-core accepts {held} held, rejects {used_rejected} used",
        rounds()
    );
    assert!(failures.is_empty(), "{}", failures.join("\n---\n"));
}

/// Generated programs, and changes of them: flick-core under the live
/// discipline gives the model's verdict, and a change it accepts runs
/// without a use after close.
#[test]
fn live_core_agrees_on_generated() {
    let mut seeds = Seeds(0x9e37_79b9_7f4a_7c15);
    let mut failures = Vec::new();
    let (mut programs, mut accepted, mut rejected) = (0, 0, 0);
    for _ in 0..rounds() {
        let choices = seeds.choices(512);
        let original = generate::program(&choices);
        let change = seeds.choices(8);
        let changed = generate::mutate(&original, &change);
        for prog in [&original, &changed] {
            programs += 1;
            let (model, errors) = (verdict(prog), core(prog));
            let core_ok = errors.is_empty() || generate::by_design(&errors);
            if core_ok {
                accepted += 1;
            } else {
                rejected += 1;
            }
            let stuck = core_ok
                && errors.is_empty()
                && generate::runs(prog)
                && matches!(run(prog), Outcome::Stuck(w) if w.starts_with("use after"));
            if (model.is_ok() != core_ok || stuck) && failures.len() < 8 {
                failures.push(format!(
                    "model {model:?}; flick-core {errors:?}; stuck {stuck}\n{}",
                    generate::source(prog)
                ));
            }
        }
    }
    println!(
        "generated: {programs} programs and changes; flick-core accepts {accepted}, rejects {rejected}"
    );
    assert!(failures.is_empty(), "{}", failures.join("\n---\n"));
}

/// A task that uses a region, stored in a cell made outside its `scope`
/// and awaited after it: a use after close. The cell's content and the cell
/// each bound what it may hold, and the task is within both, so the region
/// would leave its `scope` in the cell's type; flick-core bounds it by the
/// capacity of the cell, which lacks the region.
#[test]
fn live_core_rejects_a_task_in_an_outer_cell() {
    let task = |e: Term| Term::Task(Rc::new(e));
    let in_cell = |stored: Term| {
        let body = Term::Let(
            "cell".into(),
            None,
            Rc::new(Term::app(Term::konst(Const::RefMake), task(Term::unit()))),
            Rc::new(Term::Let(
                "_".into(),
                None,
                Rc::new(open_in("s", stored)),
                Rc::new(Term::Await(Rc::new(Term::app(
                    Term::konst(Const::RefGet),
                    v("cell"),
                )))),
            )),
        );
        thunk_program(body)
    };
    let set = |x: Term| Term::apps(Term::konst(Const::RefSet), [v("cell"), x]);
    let using = || task(Term::app(g("use"), v("h")));
    let direct = in_cell(set(using()));
    let named = in_cell(Term::Let(
        "t".into(),
        None,
        Rc::new(using()),
        Rc::new(set(v("t"))),
    ));
    for (name, p) in [
        ("task in an outer cell", direct),
        ("named task in an outer cell", named),
    ] {
        let (live, outcome) = probe(name, &p);
        assert!(matches!(outcome, Outcome::Stuck(w) if w.starts_with("use after")));
        assert!(live.is_err(), "{name}: the model accepts a use after close");
        let errors = core(&p);
        assert!(
            errors.iter().any(|e| e.starts_with("FLICK-G002")),
            "{name}: {errors:?}"
        );
        assert!(
            !errors.iter().any(|e| e.starts_with("FLICK-T003")),
            "{name}: {errors:?}"
        );
    }
}

/// A function or a task that uses a region, stored in a cell whose written
/// type keeps nothing live and read after the region's `scope`: a use after
/// close. `Ref.set` bounds its argument by `^c`, which nothing bounds; that
/// value bound says what the value reaches, not what using it needs, so
/// the stored value may use only what the cell's arrow or `Eff` keeps live.
#[test]
fn live_core_rejects_a_use_in_a_typed_cell() {
    let unit = || Type::con("Prelude", "Unit");
    let runtime = || Stage::Runtime(Row::none(), Row::none());
    let thunk = Type::fun(unit(), runtime(), unit());
    let typed = |name: &str, ty: Type, value: Term, rest: Term| {
        Term::Let(
            name.into(),
            Some(Rc::new(Scheme::new(Vec::new(), ty))),
            Rc::new(value),
            Rc::new(rest),
        )
    };
    let in_cell = |content: Type, init: Term, stored: Term, read: Term| {
        let cell = typed(
            "cell",
            Type::Ref(Rc::new(content.clone())),
            Term::app(Term::konst(Const::RefMake), v("init")),
            Term::Let(
                "_".into(),
                None,
                Rc::new(open_in(
                    "s",
                    Term::apps(Term::konst(Const::RefSet), [v("cell"), stored]),
                )),
                Rc::new(read),
            ),
        );
        thunk_program(typed("init", content, init, cell))
    };
    let get = || Term::app(Term::konst(Const::RefGet), v("cell"));
    let use_h = || Term::app(g("use"), v("h"));
    let task = |e: Term| Term::Task(Rc::new(e));
    let closure = in_cell(
        thunk.clone(),
        Term::lam("u", Term::unit()),
        Term::lam("u", use_h()),
        Term::app(get(), Term::unit()),
    );
    let deferred = in_cell(
        Type::Eff(Row::none(), Row::none(), Rc::new(unit())),
        task(Term::unit()),
        task(use_h()),
        Term::Await(Rc::new(get())),
    );
    for (name, p) in [
        ("closure in a typed cell", closure),
        ("task in a typed cell", deferred),
    ] {
        let (live, outcome) = probe(name, &p);
        assert!(matches!(outcome, Outcome::Stuck(w) if w.starts_with("use after")));
        assert!(live.is_err(), "{name}: the model accepts a use after close");
        let errors = core(&p);
        assert!(
            errors.iter().any(|e| e.starts_with("FLICK-G002")),
            "{name}: {errors:?}"
        );
    }
}

/// `keep2 : ∀a c. List (a^c) → a^c →{} List (a^c)` given `k`, a function
/// that uses nothing, and a closure that uses `s`, in either order.
/// Whichever fixes `a` first, `a` is a function type that keeps `c` live,
/// so the closure fits and the verdict does not depend on the order of the
/// arguments. The list kept past the `scope` is a use after close.
#[test]
fn live_core_keeps_bounded_functions_in_either_order() {
    let unit = || Type::con("Prelude", "Unit");
    let none = || Stage::Runtime(Row::none(), Row::none());
    let named = |x: &str| Var::Named(x.into());
    let bounded = || Type::Bounded(Rc::new(Type::Var(named("a"))), Caps::var(named("c")));
    let list = |t: Type| Type::app(Type::con("Prelude", "List"), t);
    let keep2 = Scheme::new(
        vec![("a".into(), Kind::Type), ("c".into(), Kind::Captures)],
        Type::fun(
            list(bounded()),
            Stage::Pure,
            Type::fun(bounded(), none(), list(bounded())),
        ),
    );
    let k = Scheme::new(Vec::new(), Type::fun(unit(), none(), unit()));
    let program = |body: Term| {
        let returns_x = Term::lam("xs", Term::lam("x", Term::List(Rc::from([v("x")]))));
        let k_body = Term::Let(
            "k".into(),
            Some(Rc::new(k.clone())),
            Rc::new(Term::lam("u", Term::unit())),
            Rc::new(body),
        );
        thunk_program(Term::Let(
            "keep2".into(),
            Some(Rc::new(keep2.clone())),
            Rc::new(returns_x),
            Rc::new(k_body),
        ))
    };
    let call_head = |xs: Term| {
        let arms = [
            Arm {
                pat: Pat::List(Rc::from([Pat::Var("f".into())]), Some(Rc::new(Pat::Wild))),
                guard: None,
                body: Term::app(v("f"), Term::unit()),
            },
            Arm {
                pat: Pat::Wild,
                guard: None,
                body: Term::unit(),
            },
        ];
        Term::Match(Rc::new(xs), Rc::from(arms))
    };
    let using = || Term::lam("u", Term::app(g("use"), v("h")));
    let keep = |first: Term, second: Term| Term::apps(v("keep2"), [first, second]);
    let one = |t: Term| Term::List(Rc::from([t]));
    let value_first = program(open_in("s", call_head(keep(one(v("k")), using()))));
    let closure_first = program(open_in("s", call_head(keep(one(using()), v("k")))));
    let escapes = program(call_head(open_in("s", keep(one(v("k")), using()))));
    for (name, p) in [
        ("value first", &value_first),
        ("closure first", &closure_first),
    ] {
        let (live, outcome) = probe(name, p);
        assert!(
            !matches!(&outcome, Outcome::Stuck(_)),
            "{name}: {outcome:?}"
        );
        assert!(live.is_ok(), "{name}: the model rejects: {live:?}");
        let errors = core(p);
        assert!(errors.is_empty(), "{name}: {errors:?}");
    }
    let (live, outcome) = probe("escapes", &escapes);
    assert!(matches!(outcome, Outcome::Stuck(w) if w.starts_with("use after")));
    assert!(
        live.is_err(),
        "escapes: the model accepts a use after close"
    );
    let errors = core(&escapes);
    assert!(
        errors.iter().any(|e| e.starts_with("FLICK-G002")),
        "escapes: {errors:?}"
    );
}
