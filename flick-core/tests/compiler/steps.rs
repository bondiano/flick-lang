//! That what the release optimizer makes of a step with a known event may stand
//! for it, and every way in which another step may not.

use std::sync::LazyLock;

use flick_backend_support::opt::NoInlineCost;
use flick_backend_support::opt::eval::{EvalConfig, NoPrimitives};
use flick_core::build::builtin_modules;
use flick_core::ir::lang_items_of;
use flick_core::ir::region::certified::{
    Accepted, Certified, Change, Claim, Offered, Terms, digest,
};
use flick_core::logic::rewrite::{Basis, Reach, Rules};
use flick_core::opt::replay::{ReplayPolicy, ReplayProgram};
use flick_core::project::Compilation;
use flick_core::source::{FileId, SourceMap, Span};
use flick_explore::Explored;
use flick_explore::sim::states;
use flick_ir::{Expr, ExprKind, ItemKind, Lit, Module, Program, VERSION};
use flick_spec::{Reader, machine};

use crate::machines::compiled;
use crate::simulations::UPLOAD;

mod charts;
mod frozen;
mod hostile;
mod mutants;

/// Steps with an event that the code names, and what may not stand for them.
const KNOWN: &str = "
reported : State -> Machine.Decision State Command Reason
let reported state = step state Report

report_refused : State -> Machine.Decision State Command Reason
let report_refused state = match step state Report with
  | Machine.Accepted _ _ -> Machine.Rejected Machine.Unhandled
  | refused -> refused

report_forgets : State -> Machine.Decision State Command Reason
let report_forgets state = match step state Report with
  | Machine.Accepted next _ -> Machine.Accepted next [Progress 0]
  | refused -> refused

sealed : State -> Machine.Decision State Command Reason
let sealed state = step state Seal

seal_renames : State -> Machine.Decision State Command Reason
let seal_renames state = match step state Seal with
  | Machine.Rejected Machine.GuardFailed -> Machine.Rejected Machine.Unhandled
  | other -> other

seal_starts_again : State -> Machine.Decision State Command Reason
let seal_starts_again state = match step state Seal with
  | Machine.Accepted _ commands -> Machine.Accepted initial commands
  | refused -> refused

published : State -> Machine.Decision State Command Reason
let published state = step state Publish

publish_reorders : State -> Machine.Decision State Command Reason
let publish_reorders state = match step state Publish with
  | Machine.Accepted next [first, second] -> Machine.Accepted next [second, first]
  | other -> other

publish_repeats : State -> Machine.Decision State Command Reason
let publish_repeats state = match step state Publish with
  | Machine.Accepted next [first, second] -> Machine.Accepted next [first, second, second]
  | other -> other

after_seal : State -> State
let after_seal state = match step state Seal with
  | Machine.Accepted next _ -> next
  | Machine.Rejected _ -> state

after_seal_lost : State -> State
let after_seal_lost state = match step state Seal with
  | Machine.Accepted next _ -> next
  | Machine.Rejected _ -> initial

asked : State -> Event -> Machine.Decision State Command Reason
let asked state event = step state event

asked_again : State -> Event -> Machine.Decision State Command Reason
let asked_again state event = match event with
  | Report -> step state Report
  | other -> step state other

counted : State -> Int -> Machine.Decision State Command Reason
let counted state left = if left > 0 then step state Report else step state Seal
";

/// The state is in a cell that other code may write to.
const ACTED: &str = "
acted : Ref State -> Event ->{Prelude.State} Unit
let acted cell event = match step (Ref.get cell) event with
  | Machine.Accepted next _ -> Ref.set cell next
  | Machine.Rejected _ -> ()
";

const MACHINE: (&str, &str) = ("App.Upload", "State$machine");

/// A machine that waits for the answer to its last question. An answer to an
/// earlier one comes too late.
const ASKING: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

type Turn = First | Second

machine Asking {
  data { turn : Turn }
  initial Idle { turn = First }
  state Idle | Waiting
  terminal Done
  event Ask | Again
  command Fetch Turn
  completion Fetch = Fetched Turn
  on Idle + Ask -> Waiting emit Fetch data.turn
  on Waiting + Again -> stay { turn = Second } emit Fetch Second
  on Waiting + Fetched turn when turn == data.turn -> Done
  otherwise reject
}

fetched : State -> Turn -> Machine.Decision State Command Reason
let fetched state turn = complete state (Fetched turn)

fetched_late : State -> Turn -> Machine.Decision State Command Reason
let fetched_late state turn =
  match (complete state (Fetched First), complete state (Fetched Second)) with
  | (Machine.Accepted next commands, _) -> Machine.Accepted next commands
  | (_, other) -> other
";

struct Built {
    sources: SourceMap,
    compilation: Compilation,
    program: Program,
}

impl Built {
    fn new(text: &str) -> Self {
        Self::of(&[("Upload", text)])
    }

    fn of(files: &[(&str, &str)]) -> Self {
        let mut sources = SourceMap::default();
        let compilation = compiled(files, &mut sources);
        let modules = || compilation.modules.iter();
        let program = Program {
            ir_version: VERSION.into(),
            compiler: "flick".into(),
            files: Vec::new(),
            modules: modules().map(|m| (*m.ir).clone()).collect(),
            lang: lang_items_of(modules().map(|m| m.name.as_str())),
        };
        Self {
            sources,
            compilation,
            program,
        }
    }

    fn reach(&self) -> Result<Reach, String> {
        let found = self
            .compilation
            .with_source(&self.program, |source| Reach::of(source, MACHINE));
        found.expect("the program has addresses")
    }

    /// The body that the release optimizer gives a function, with the constants
    /// that it keeps beside the function back in their places. The names that it
    /// made up are names of a source now, as a plugin has to write them.
    fn optimized(&self, function: &str) -> Expr {
        let builtin = builtin_modules().iter().cloned();
        let all: Vec<Module> = self
            .program
            .modules
            .iter()
            .cloned()
            .chain(builtin)
            .collect();
        let policy = ReplayPolicy {
            name: "test",
            eval: EvalConfig::default(),
            primitives: &NoPrimitives,
            cost: &NoInlineCost,
        };
        let (module, _) = ReplayProgram::new(&all).optimize("App.Upload", &policy);
        let constant = |global: &str| {
            module.items.iter().find_map(|item| match &item.kind {
                ItemKind::Value { name, body, .. } if name == global => Some(body),
                _ => None,
            })
        };
        let mut body = body(&module, function).clone();
        body.walk_postorder_mut(&mut |e| {
            if let ExprKind::Global { name, .. } = &e.kind
                && name.starts_with("$c_")
            {
                *e = constant(name).expect("the constant").clone();
            }
        });
        let mut names = Vec::new();
        body.each_binder(&mut |name| names.push(name.to_owned()));
        let mut program = self.program.clone();
        set(&mut program, function, &body);
        let mut bytes = program.to_cbor();
        for name in names.iter().filter(|name| name.contains('$')) {
            // of one length, so the bytes around it stay as they are
            let plain = name.replace('$', "_").to_ascii_lowercase();
            for at in 0..=bytes.len() - name.len() {
                if bytes[at..].starts_with(name.as_bytes()) {
                    bytes[at..at + name.len()].copy_from_slice(plain.as_bytes());
                }
            }
        }
        let program = Program::from_cbor(&bytes).expect("a program");
        let mut modules = program.modules.iter();
        let module = modules.find(|ir| ir.name == MACHINE.0);
        self::body(module.expect("the module"), function).clone()
    }
}

fn body<'m>(module: &'m Module, function: &str) -> &'m Expr {
    let found = module.items.iter().find_map(|item| match &item.kind {
        ItemKind::Value { name, body, .. } if name == function => match &body.kind {
            ExprKind::Lambda { body, .. } => Some(&**body),
            _ => None,
        },
        _ => None,
    });
    found.expect("the function")
}

impl Built {
    /// The program with each candidate for the body of its function, and the
    /// evidence for it, as the bytes that a plugin sends.
    fn offer_all(&self, changes: &[(&str, &Expr)], reach: &Reach) -> Vec<u8> {
        let mut program = self.program.clone();
        for (function, candidate) in changes {
            set(&mut program, function, candidate);
        }
        let changes = changes.iter().map(|(function, _)| Change {
            module: MACHINE.0.into(),
            function: (*function).into(),
            path: vec![0],
            assumes: Vec::new(),
            evidence: Offered::Steps(reach.clone()),
        });
        let result = Certified {
            input: digest(&self.program.to_cbor()),
            program: program.to_cbor(),
            changes: changes.collect(),
        };
        result.encode().expect("bytes")
    }

    fn offer(&self, function: &str, candidate: &Expr, reach: &Reach) -> Vec<u8> {
        self.offer_all(&[(function, candidate)], reach)
    }

    fn check(&self, offered: &[u8]) -> Result<Accepted, String> {
        let rules = Rules::new(Span::new(FileId::new(0), 0, 0));
        self.check_for(offered, &Terms::of_build(&rules, "flick"))
    }

    fn check_for(&self, offered: &[u8], terms: &Terms<'_>) -> Result<Accepted, String> {
        let result = Certified::read(offered).expect("a result with evidence")?;
        let written = Program::from_cbor(&result.program).expect("a program");
        let given = (&self.program, &*self.program.to_cbor());
        let accepted = (self.compilation).accept(given, (&result, &written.modules), terms);
        accepted.map_err(|why| why.to_string())
    }

    /// What the checker says when `candidate` is to stand for `function`.
    fn ask(&self, function: &str, candidate: &Expr) -> Result<Vec<Claim>, String> {
        let reach = self.reach()?;
        let accepted = self.check(&self.offer(function, candidate, &reach))?;
        Ok(accepted.claims().to_vec())
    }

    fn body(&self, function: &str) -> &Expr {
        let mut modules = self.program.modules.iter();
        body(
            modules.find(|ir| ir.name == MACHINE.0).expect("the module"),
            function,
        )
    }

    /// The same, for a candidate that the program has as another function.
    fn stands(&self, function: &str, candidate: &str) -> String {
        match self.ask(function, self.body(candidate)) {
            Ok(claims) => format!("{:?}", claims[0].basis),
            Err(why) => why,
        }
    }
}

static BUILT: LazyLock<Built> = LazyLock::new(|| Built::new(&format!("{UPLOAD}{KNOWN}")));

/// Writes another body of a function into a program.
fn set(program: &mut Program, function: &str, candidate: &Expr) {
    let module = program.modules.iter_mut().find(|ir| ir.name == MACHINE.0);
    for item in &mut module.expect("the module").items {
        if let ItemKind::Value { name, body, .. } = &mut item.kind
            && name == function
            && let ExprKind::Lambda { body, .. } = &mut body.kind
        {
            let ty = body.ty.clone();
            **body = candidate.clone();
            body.ty = ty;
        }
    }
}

#[test]
fn what_the_optimizer_makes_of_a_step_is_checked_in_each_state() {
    for function in ["reported", "sealed", "published", "after_seal"] {
        let optimized = BUILT.optimized(function);
        assert_ne!(optimized, *BUILT.body(function));
        let claims = BUILT.ask(function, &optimized);
        let claims = claims.unwrap_or_else(|why| panic!("{function}: {why}"));
        assert_eq!(claims[0].basis, Basis::Steps(18), "{function}");
    }
    // each of the six events in each state
    assert_eq!(BUILT.stands("asked", "asked_again"), "Steps(108)");
}

#[test]
fn another_step_is_refused_with_the_state_where_it_differs() {
    let wrong = [
        ("reported", "report_refused"),
        ("reported", "report_forgets"),
        ("sealed", "seal_renames"),
        ("sealed", "seal_starts_again"),
        ("published", "publish_reorders"),
        ("published", "publish_repeats"),
        ("after_seal", "after_seal_lost"),
    ];
    let said: Vec<_> = (wrong.iter())
        .map(|(function, candidate)| format!("{candidate}: {}", BUILT.stands(function, candidate)))
        .collect();
    let asking = Built::new(ASKING);
    let late = asking.stands("fetched", "fetched_late");
    insta::assert_snapshot!(format!("{}\nfetched_late: {late}", said.join("\n")));
    let optimized = asking.optimized("fetched");
    let claims = asking.ask("fetched", &optimized).expect("the same");
    // five states, and two answers in each
    assert_eq!(claims[0].basis, Basis::Steps(10));
}

/// What the block says, written again by hand: the bytes and the phase after a
/// step, or that it is refused.
fn by_hand(phase: &str, bytes: i32, event: &str) -> String {
    let next = |phase: &str, bytes: i32, commands: String| {
        format!("Accepted (State$Make {phase} {{ bytes = {bytes} }}) [{commands}]")
    };
    match (phase, event) {
        ("Published" | "Aborted", _) => "Rejected Terminal".into(),
        ("Writing", "Report") => next(phase, bytes, format!("Progress {bytes}")),
        ("Writing", "Seal") if bytes > 0 => next("Sealed", bytes, String::new()),
        ("Writing", "Seal") => "Rejected GuardFailed".into(),
        ("Sealed", "Publish") => next("Published", bytes, format!("Audit, Commit {bytes}")),
        _ => "Rejected Unhandled".into(),
    }
}

/// The checker runs code to compare it, so its runs are compared with a table
/// that no code of the compiler had a part in.
#[test]
fn the_runs_of_the_checker_are_those_of_the_rules() {
    let modules = &BUILT.program.modules;
    let builtin = builtin_modules();
    let mut reader = Reader::new(|name| modules.iter().chain(builtin).find(|ir| ir.name == name));
    let machine = machine(&mut reader, MACHINE, None).expect("a machine");
    let states = states(&mut reader, Explored::Machine(&machine)).expect("its states");
    let mut seen = Vec::new();
    for (function, event) in [
        ("reported", "Report"),
        ("sealed", "Seal"),
        ("published", "Publish"),
    ] {
        let optimized = BUILT.optimized(function);
        let mut reader =
            Reader::new(|name| modules.iter().chain(builtin).find(|ir| ir.name == name));
        for state in &states {
            let written = state.to_string();
            let words: Vec<_> = written.split(' ').collect();
            let (phase, bytes) = (words[1], words[5].parse().expect("a number"));
            let given = reader.given(&optimized, &[("state".into(), state.clone())]);
            assert_eq!(
                given.to_string(),
                by_hand(phase, bytes, event),
                "{function}, {written}"
            );
            seen.push((phase.to_owned(), bytes));
        }
    }
    seen.truncate(states.len());
    seen.sort();
    let all = [
        ("Aborted", 0..5),
        ("Published", 1..5),
        ("Sealed", 1..5),
        ("Writing", 0..5),
    ];
    let all = all
        .into_iter()
        .flat_map(|(phase, n)| n.map(|n| (phase.to_owned(), n)));
    assert_eq!(seen, all.collect::<Vec<_>>());
}

/// What the code of a program says of its machine, with a part of it changed.
fn reach_of(from: &str, to: &str) -> String {
    let text = format!("{UPLOAD}{KNOWN}");
    let changed = text.replace(from, to);
    assert_ne!(changed, text, "{from}");
    match Built::new(&changed).reach() {
        Ok(reach) => format!("{} states", reach.states),
        Err(why) => why,
    }
}

#[test]
fn the_states_are_found_again() {
    let reach = BUILT.reach().expect("the states");
    assert_eq!(reach.states, 18);
    let body = BUILT.body("asked_again");
    let refused = |reach: &Reach| {
        let refused = BUILT.check(&BUILT.offer("asked", body, reach));
        refused.expect_err("another claim")
    };
    let less = Reach {
        states: 17,
        ..reach.clone()
    };
    let mut other = reach.clone();
    other.digest[0] ^= 1;
    for claim in [less, other] {
        assert!(refused(&claim).contains("has other states than"));
    }
    // a model carries no label, and a function is none
    for name in ["model", "step", "missing"] {
        let machine = (MACHINE.0.to_owned(), name.to_owned());
        let said = refused(&Reach {
            machine,
            ..reach.clone()
        });
        assert!(said.contains("is no machine"), "{said}");
    }
    // one phase more, and a count without an end
    assert_eq!(
        reach_of("when bytes_of size <= 4", "when bytes_of size <= 3"),
        "14 states"
    );
    insta::assert_snapshot!(reach_of(
        "Append { size : Size }",
        "Append { size : Size; at : Int }"
    ));
}

/// A count has no end, and what other code does to a state that it shares is no
/// step: an actor and a journal keep theirs so.
#[test]
fn what_is_more_than_a_finite_step_has_no_answer() {
    let counted = BUILT.stands("counted", "counted");
    let upload = UPLOAD.replace("import Machine ", "import Ref\nimport Machine ");
    let acted = Built::new(&format!("{upload}{ACTED}")).stands("acted", "acted");
    insta::assert_snapshot!(format!("{counted}\n{acted}"));
}

/// The argument for a whole region is that no other state can be in its local.
#[test]
fn a_state_from_elsewhere_ends_the_argument() {
    let mut built = Built::new(&format!("{UPLOAD}{KNOWN}"));
    let sealed = built.optimized("sealed");
    let states = |built: &Built| built.reach().map(|reach| reach.states);
    // another function that builds states is fine as long as they are of the machine
    set(&mut built.program, "sealed", &sealed);
    assert_eq!(states(&built), Ok(18));

    // this one seals an upload without a byte
    let mut ahead = sealed;
    ahead.walk_postorder_mut(&mut |e| {
        if matches!(&e.kind, ExprKind::Field(..)) {
            e.kind = ExprKind::Lit(Lit::Int(5));
        }
    });
    set(&mut built.program, "sealed", &ahead);
    let why = states(&built).expect_err("a state that is not reached");
    assert_eq!(why, "`App.Upload.sealed` may make another state");
}
