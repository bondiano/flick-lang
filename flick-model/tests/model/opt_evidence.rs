//! What the release optimizer reports of a guarded read passes the check of
//! `flick_model::opt_evidence`, also in a process that only has the report,
//! and evidence with one premise broken does not.

use std::env;
use std::io;
use std::process::{Command, Stdio};

use flick_backend_support::opt::NoInlineCost;
use flick_backend_support::opt::eval::{EvalConfig, NoPrimitives};
use flick_core::build::builtin_modules;
use flick_core::ir::{Arm, BinOp, Expr, ExprKind, ItemKind, Lit, Pat, Stmt, lang_items};
use flick_core::opt::optimize_with_telemetry;
use flick_core::types::lang::Lang;
use flick_ir::{Arith, Num};
use flick_model::opt_evidence::{Rewrite, Verdict, verify};
use flick_model::run::compile_source;

/// Set where the test replays the report on its standard input.
const REPLAY: &str = "FLICK_REPLAY_OPT_EVIDENCE";

const SOURCE: &str = "module Main exposing (..)\n\nimport List\n\n\
    read : Int -> List Int -> Int\n\
    let read i xs = if i >= 0 && i < List.length xs then List.get_proven i xs else -1\n\n\
    turned : Int -> List a -> a -> (a, a)\n\
    let turned i xs other =\n\
    \x20 if List.length xs > i && i >= 0 then\n\
    \x20   let first = List.get_proven i xs\n\
    \x20   (first, List.get_proven i xs)\n\
    \x20 else\n\
    \x20   (other, other)\n\n\
    named : Int -> List Int -> Int -> Int\n\
    let named i xs other =\n\
    \x20 let n = List.length xs\n\
    \x20 if other > 0 && other < n then\n\
    \x20   other\n\
    \x20 else if i >= 0 && i < n then\n\
    \x20   if n > other then List.get_proven i xs else n\n\
    \x20 else\n\
    \x20   other\n\n\
    wider : Int -> List Int -> Int\n\
    let wider i xs = if i >= 0 && i < List.length xs && i < 9 then List.get_proven i xs else -1\n";

fn captured() -> Vec<Rewrite> {
    let compiled = compile_source(SOURCE).expect("compiles");
    let mut module = (*compiled[0].ir).clone();
    let report = optimize_with_telemetry(
        &mut module,
        &["Main"],
        &|_| true,
        &|_, _| None,
        &|_, _| None,
        &|_, _| None,
        &EvalConfig::default(),
        &NoPrimitives,
        &NoInlineCost,
    );
    (report.telemetry.bounds.into_iter())
        .map(|r| Rewrite {
            module: r.module,
            before: r.before,
            after: r.after,
        })
        .collect()
}

/// The body of `List.get_proven` in the standard library of this compiler.
fn definition() -> Expr {
    let items = lang_items();
    let entity = (items.iter())
        .find(|item| item.lang == Lang::ListGetProven.name())
        .expect("a lang item");
    let module = (builtin_modules().iter())
        .find(|m| m.name == entity.module)
        .expect("its module");
    (module.items.iter())
        .find_map(|item| match &item.kind {
            ItemKind::Value { name, body, .. } if *name == entity.name => Some(body.clone()),
            _ => None,
        })
        .expect("its definition")
}

fn verdict(rewrite: &Rewrite) -> Verdict {
    verify(rewrite, &lang_items(), &definition())
}

#[test]
fn what_the_optimizer_reports_is_verified() {
    let rewrites = captured();
    // `wider` asks for more than the bounds, so it keeps its own read
    assert_eq!(rewrites.len(), 3, "{rewrites:#?}");
    for rewrite in &rewrites {
        assert_eq!(rewrite.module, "Main");
        assert_eq!(verdict(rewrite), Verdict::Verified, "{rewrite:#?}");
    }
}

#[test]
fn a_fresh_process_verifies_the_report_alone() {
    if env::var_os(REPLAY).is_some() {
        let rewrites: Vec<Rewrite> = serde_json::from_reader(io::stdin()).expect("the report");
        assert_eq!(rewrites.len(), 3);
        for rewrite in &rewrites {
            assert_eq!(verdict(rewrite), Verdict::Verified);
        }
        return;
    }
    let mut replay = Command::new(env::current_exe().expect("this test"))
        .args([
            "--exact",
            "opt_evidence::a_fresh_process_verifies_the_report_alone",
        ])
        .env(REPLAY, "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("starts");
    let stdin = replay.stdin.take().expect("its input");
    serde_json::to_writer(stdin, &captured()).expect("sent");
    let replay = replay.wait_with_output().expect("runs");
    let out = String::from_utf8_lossy(&replay.stdout);
    assert!(replay.status.success(), "{out}");
    assert!(out.contains("1 passed"), "{out}");
}

/// The body of a function.
fn body(function: &mut Expr) -> &mut ExprKind {
    match &mut function.kind {
        ExprKind::Lambda { body, .. } => &mut body.kind,
        other => panic!("{other:?}"),
    }
}

fn guard(r: &mut Rewrite) -> &mut Expr {
    match body(&mut r.before) {
        ExprKind::If(guard, ..) => guard,
        other => panic!("{other:?}"),
    }
}

fn comparison(r: &mut Rewrite, wanted: BinOp) -> &mut ExprKind {
    let ExprKind::Binary(BinOp::And, a, b) = &mut guard(r).kind else {
        panic!("a conjunction");
    };
    [a, b]
        .into_iter()
        .map(|side| &mut side.kind)
        .find(|kind| matches!(kind, ExprKind::Binary(op, ..) if *op == wanted))
        .expect("the comparison")
}

fn rename(e: &mut Expr, from: &str, to: &str) {
    e.walk_postorder_mut(&mut |e| {
        if let ExprKind::Local(name) = &mut e.kind
            && name == from
        {
            to.clone_into(name);
        }
    });
}

fn arms(r: &mut Rewrite) -> (&mut Expr, &mut Vec<Arm>) {
    match body(&mut r.after) {
        ExprKind::Match(read, arms) => (read, arms),
        other => panic!("{other:?}"),
    }
}

#[test]
fn evidence_with_one_premise_broken_is_rejected() {
    type Break = fn(&mut Rewrite);
    let broken: [(&str, &str, Break); 12] = [
        ("another list is read", "no read of that index", |r| {
            rename(arms(r).0, "xs", "ys");
            // the guard speaks of the list that is read
            rename(guard(r), "xs", "ys");
        }),
        ("the guard measures another list", "another value", |r| {
            rename(guard(r), "xs", "ys");
        }),
        ("the end is within the bounds", "does not prove", |r| {
            let ExprKind::Binary(op, ..) = comparison(r, BinOp::Lt) else {
                unreachable!()
            };
            *op = BinOp::Le;
        }),
        ("no lower bound", "does not prove", |r| {
            let upper = Expr::new(comparison(r, BinOp::Lt).clone(), r.before.span);
            *guard(r) = upper;
        }),
        ("a higher lower bound", "refuses an index", |r| {
            let ExprKind::Binary(_, _, low) = comparison(r, BinOp::Ge) else {
                unreachable!()
            };
            low.kind = ExprKind::Lit(Lit::Int(1));
        }),
        ("an index that may wrap", "arithmetic", |r| {
            let ExprKind::Binary(_, index, _) = comparison(r, BinOp::Lt) else {
                unreachable!()
            };
            let one = Expr::new(ExprKind::Lit(Lit::Int(1)), index.span);
            let add = BinOp::Arith(Arith::Add, Num::Int);
            index.kind = ExprKind::Binary(add, index.clone(), Box::new(one));
        }),
        ("a choice instead of both", "not a conjunction", |r| {
            let ExprKind::Binary(op, ..) = &mut guard(r).kind else {
                unreachable!()
            };
            *op = BinOp::Or;
        }),
        ("the arm binds another name", "reads replaced", |r| {
            let Pat::Con(_, fields) = &mut arms(r).1[0].pat else {
                unreachable!()
            };
            fields[0] = Pat::Bind("$other".to_owned());
        }),
        ("the arm binds the index", "a name of the function", |r| {
            let Pat::Con(_, fields) = &mut arms(r).1[0].pat else {
                unreachable!()
            };
            fields[0] = Pat::Bind("i".to_owned());
        }),
        ("the arm gives something else", "reads replaced", |r| {
            arms(r).1[0].body.kind = ExprKind::Lit(Lit::Int(0));
        }),
        ("the other branch changed", "not the other branch", |r| {
            arms(r).1[1].body.kind = ExprKind::Lit(Lit::Int(0));
        }),
        ("a read stays outside the match", "reads replaced", |r| {
            let ExprKind::If(_, yes, _) = body(&mut r.before) else {
                unreachable!()
            };
            let yes = (**yes).clone();
            arms(r).1[0].body = yes;
        }),
    ];
    let whole = captured().swap_remove(0);
    assert_eq!(verdict(&whole), Verdict::Verified);
    for (what, why, change) in broken {
        let mut rewrite = whole.clone();
        change(&mut rewrite);
        match verdict(&rewrite) {
            Verdict::Rejected(reason) => assert!(reason.contains(why), "{what}: {reason}"),
            other => panic!("{what}: {other:?}"),
        }
    }
}

/// A guard may name the length: then the name must hold the length of the list
/// that is read.
#[test]
fn a_named_length_is_looked_up_in_the_function() {
    let named = captured().swap_remove(2);
    let mut other = named.clone();
    for function in [&mut other.before, &mut other.after] {
        let ExprKind::Block(stmts, _) = body(function) else {
            panic!("a block");
        };
        let Stmt::Let { value, .. } = &mut stmts[0] else {
            panic!("the length");
        };
        rename(value, "xs", "ys");
    }
    let verdict = verdict(&other);
    assert!(matches!(verdict, Verdict::Rejected(why) if why.contains("another value")));
}

#[test]
fn only_the_checked_read_defines_the_proven_one() {
    let rewrite = captured().swap_remove(0);
    let mut unchecked = definition();
    let ExprKind::Lambda { body, .. } = &mut unchecked.kind else {
        panic!("a function");
    };
    let ExprKind::Match(_, arms) = &mut body.kind else {
        panic!("a match");
    };
    arms[0].body.kind = ExprKind::Lit(Lit::Int(0));
    let verdict = verify(&rewrite, &lang_items(), &unchecked);
    assert!(matches!(verdict, Verdict::Rejected(why) if why.contains("List.get_proven")));
}

#[test]
fn code_outside_the_rule_gets_no_verdict_of_safety() {
    let whole = captured().swap_remove(0);
    let same = Rewrite {
        after: whole.before.clone(),
        ..whole.clone()
    };
    assert_eq!(verdict(&same), Verdict::Unchanged);
    let mut elsewhere = whole;
    *body(&mut elsewhere.before) = ExprKind::Lit(Lit::Int(1));
    *body(&mut elsewhere.after) = ExprKind::Lit(Lit::Int(2));
    assert!(matches!(verdict(&elsewhere), Verdict::Unsupported(_)));
}
