//! A run comes back from its bytes, and counts only for the program, the code
//! and the rules that it was made for.

use std::sync::LazyLock;

use flick_ir::Program;

use super::super::{Built, LIGHTS, build};
use super::{BUILT, body_of, fold_of, rules};
use crate::ir::identity::ArtifactHash;
use crate::ir::region::certified::{Accepted, Certified, Change, Claim, Offered, Terms, digest};
use crate::ir::region::part_mut;
use crate::ir::region::run::{
    Coverage, Estimate, Feasibility, Measurement, Outcome, Outdated, Report, Request, Run,
};
use crate::logic::rewrite::Basis;

const PLACES: &str = "
class Turns t =
  go : t -> t

instance Turns Light =
  let go light = next light

by_name : Light -> Light
let by_name light = (fun it -> back (back it)) light

by_name_after : Light -> Light
let by_name_after light = back (back light)

by_class : Light -> Light
let by_class light = (fun it -> go (go it)) light

by_class_after : Light -> Light
let by_class_after light = go (go light)

alone : Light -> Light
let alone light = light
";

static BUILT_PLACES: LazyLock<Built> = LazyLock::new(|| places(("", "")));

fn places(edit: (&str, &str)) -> Built {
    let source = format!("{LIGHTS}{PLACES}");
    assert!(source.contains(edit.0), "{}", edit.0);
    build(&source.replacen(edit.0, edit.1, 1))
}

/// The program of `built` with both calls replaced, with evidence.
fn result(built: &Built) -> Certified {
    let mut program = built.program.clone();
    let mut changes = Vec::new();
    for (function, after) in [("by_name", "by_name_after"), ("by_class", "by_class_after")] {
        let mut modules = program.modules.iter_mut();
        let module = modules.find(|ir| ir.name == "Lights").expect("the module");
        part_mut(module, function, &[0]).expect("a part").kind = body_of(built, after);
        changes.push(Change {
            module: "Lights".into(),
            function: function.into(),
            path: vec![0],
            assumes: Vec::new(),
            evidence: Offered::EveryCase,
        });
    }
    Certified {
        input: digest(&built.program.to_cbor()),
        program: program.to_cbor(),
        changes,
    }
}

fn check(built: &Built, result: &Certified, terms: &Terms) -> Result<Accepted, String> {
    let written = Program::from_cbor(&result.program).map_err(|why| why.to_string())?;
    let input = built.program.to_cbor();
    let given = (&built.program.modules[..], &input[..]);
    let accepted = (built.source()).accept(given, (result, &written.modules), terms);
    accepted.map_err(|why| why.to_string())
}

fn report() -> Report {
    Report {
        estimates: vec![Estimate {
            metric: "nodes".into(),
            before: 9,
            after: 7,
        }],
        measurements: vec![Measurement {
            metric: "time, ns".into(),
            environment: "js/node".into(),
            before: vec![410, 400, 420],
            after: vec![390, 400, 380],
        }],
        feasibility: Some(Feasibility {
            policy: "smaller".into(),
            version: 1,
            met: true,
        }),
        coverage: Some(Coverage {
            grammar: "calls".into(),
            version: 2,
            tried: 12,
            whole: false,
        }),
        unresolved: vec!["Lights.looped".into()],
    }
}

/// What a build of the program would ask the plugin for.
fn request(built: &Built) -> Request {
    Request {
        plugin: "calls".into(),
        component: ArtifactHash::from_payload(b"component"),
        input: ArtifactHash::from_payload(&built.program.to_cbor()),
    }
}

fn run(built: &Built) -> Run {
    let rules = rules();
    let result = result(built);
    let accepted = check(built, &result, &Terms::of_build(&rules, "flick"));
    Run {
        request: request(built),
        outcome: Outcome::Program {
            claims: accepted.expect("evidence").claims().to_vec(),
            result,
        },
        report: report(),
    }
}

/// What another process says to the bytes of `run` for the program of `built`.
fn replay(built: &Built, run: &Run) -> Result<Option<Accepted>, Outdated> {
    let bytes = run.encode().expect("bytes");
    let read = Run::decode(&bytes).expect("a run");
    assert_eq!(&read, run);
    let rules = rules();
    let terms = Terms::of_build(&rules, "flick");
    read.replay(&request(built), |result| check(built, result, &terms))
}

fn why(found: Result<Option<Accepted>, Outdated>) -> Outdated {
    found.expect_err("the run is no answer")
}

#[test]
fn a_run_is_replayed_from_its_bytes() {
    let found = run(&BUILT_PLACES);
    let accepted = replay(&BUILT_PLACES, &found);
    let accepted = accepted.expect("it holds").expect("a program");
    let basis = accepted.claims().iter().map(|claim| claim.basis);
    assert_eq!(basis.collect::<Vec<_>>(), [Basis::Cases(3); 2]);

    let nothing = Run {
        outcome: Outcome::Nothing("no candidate was smaller".into()),
        ..found
    };
    let answer = replay(&BUILT_PLACES, &nothing).expect("an answer");
    assert!(answer.is_none());
    let other = places(("let alone light = light", "let alone light = next light"));
    assert_eq!(why(replay(&other, &nothing)), Outdated::Input);
}

/// Also a run that found nothing: there is no evidence in it that would say more.
#[test]
fn a_run_is_an_answer_of_one_plugin_in_one_version() {
    let found = run(&BUILT_PLACES);
    let outcomes = [
        Outcome::Nothing("nothing is smaller".into()),
        found.outcome.clone(),
    ];
    for outcome in outcomes {
        let of = |request| {
            let (outcome, report) = (outcome.clone(), found.report.clone());
            why(replay(
                &BUILT_PLACES,
                &Run {
                    request,
                    outcome,
                    report,
                },
            ))
        };
        let own = request(&BUILT_PLACES);
        let plugin = "others".into();
        assert_eq!(
            of(Request {
                plugin,
                ..own.clone()
            }),
            Outdated::Plugin
        );
        let component = ArtifactHash::from_payload(b"an older component");
        assert_eq!(of(Request { component, ..own }), Outdated::Component);
    }
}

/// An estimate and a measurement are kept apart from each other and from the
/// claims, and the checker reads neither.
#[test]
fn a_report_is_no_evidence() {
    let found = run(&BUILT_PLACES);
    let claims = |run: &Run| {
        let accepted = replay(&BUILT_PLACES, run).expect("it holds");
        accepted.expect("a program").claims().to_vec()
    };
    let mut boasting = found.clone();
    boasting.report.estimates[0].after = 0;
    boasting.report.measurements.clear();
    assert_ne!(found.encode(), boasting.encode());
    assert_eq!(claims(&found), claims(&boasting));
}

/// The bytes of a run say which program it is for. When somebody writes another
/// program there, the keys of the claims still name the code they are about.
#[test]
fn an_edit_behind_the_same_interface_makes_a_run_old() {
    let found = run(&BUILT_PLACES);
    let edits = [
        // the body of a function that `by_name` calls
        (("| Red -> Blue", "| Red -> Red"), Some(Outdated::Claims)),
        // the dictionary that `by_class` uses
        (
            ("let go light = next light", "let go light = light"),
            Some(Outdated::Claims),
        ),
        // a function that neither of them reaches
        (
            ("let alone light = light", "let alone light = next light"),
            None,
        ),
    ];
    for (edit, restamped) in edits {
        let other = places(edit);
        assert_eq!(other.interfaces, BUILT_PLACES.interfaces, "{edit:?}");
        assert_eq!(why(replay(&other, &found)), Outdated::Input, "{edit:?}");
        let Outcome::Program { claims, .. } = &found.outcome else {
            panic!("a program");
        };
        let moved = Run {
            outcome: Outcome::Program {
                result: result(&other),
                claims: claims.clone(),
            },
            ..run(&other)
        };
        assert_eq!(replay(&other, &moved).err(), restamped, "{edit:?}");
    }
}

#[test]
fn a_changed_part_of_a_run_is_refused() {
    let found = run(&BUILT_PLACES);
    let with = |edit: &dyn Fn(&mut Certified, &mut Vec<Claim>)| {
        let mut run = found.clone();
        let Outcome::Program { result, claims } = &mut run.outcome else {
            panic!("a program");
        };
        edit(result, claims);
        why(replay(&BUILT_PLACES, &run))
    };
    assert_eq!(with(&|_, claims| claims.truncate(1)), Outdated::Claims);
    assert_eq!(with(&|_, claims| claims.swap(0, 1)), Outdated::Claims);
    assert_eq!(
        with(&|_, claims| claims[0].key = claims[1].key),
        Outdated::Claims
    );
    let refused = |found| matches!(found, Outdated::Refused(_));
    assert!(refused(with(&|result, _| result.input[0] ^= 1)));
    assert!(refused(with(&|result, _| {
        result.changes.truncate(1);
    })));
    let folds = Offered::Folds(fold_of(("wraps", &[0])).0);
    assert!(refused(with(&|result, _| {
        result.changes[0].evidence = folds.clone();
    })));

    let bytes = found.encode().expect("bytes");
    for end in [0, 1, bytes.len() / 2, bytes.len() - 1] {
        assert!(Run::decode(&bytes[..end]).is_err(), "{end}");
    }
    let version = bytes.iter().position(|byte| *byte == b'v').expect("v1") + 2;
    let mut next = bytes;
    next[version] = 2;
    assert!(Run::decode(&next).is_err());
}

/// A change of any byte gives no answer or the same one. What the file says in
/// other places, as in the report, stands for nothing.
#[test]
fn no_byte_of_a_file_makes_another_program() {
    let found = run(&BUILT_PLACES);
    let accepted = replay(&BUILT_PLACES, &found).expect("it holds");
    let expected = accepted.expect("a program").program().to_vec();
    let bytes = found.encode().expect("bytes");
    let rules = rules();
    let terms = Terms::of_build(&rules, "flick");
    let wanted = request(&BUILT_PLACES);
    let mut refused = 0;
    for at in (0..bytes.len()).step_by(71) {
        let mut changed = bytes.clone();
        changed[at] ^= 1;
        let answer = Run::decode(&changed).ok().and_then(|run| {
            let check = |result: &_| check(&BUILT_PLACES, result, &terms);
            run.replay(&wanted, check).ok()?
        });
        match answer {
            Some(accepted) => assert_eq!(accepted.program(), expected, "{at}"),
            None => refused += 1,
        }
    }
    assert!(refused > bytes.len() / 71 / 2, "{refused}");
}

#[test]
fn a_program_of_this_process_is_for_one_input() {
    let rules = rules();
    let terms = Terms::of_build(&rules, "flick");
    let accepted = || check(&BUILT_PLACES, &result(&BUILT_PLACES), &terms).expect("evidence");
    let input = BUILT_PLACES.program.to_cbor();
    assert!(accepted().modules(&input).is_some());
    assert!(accepted().modules(&BUILT.program.to_cbor()).is_none());
}
