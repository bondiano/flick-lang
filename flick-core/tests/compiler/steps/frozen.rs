//! The file of a checked rewrite: another process checks it again, and takes
//! nothing that is not about its own program.

use std::path::Path;
use std::process::Command;
use std::{env, fs};

use flick_core::ir::identity::ArtifactHash;
use flick_core::ir::region::certified::{Certified, Claim, Offered, Terms};
use flick_core::ir::region::run::{Outcome, Outdated, Report, Request, Run};
use flick_core::logic::rewrite::{Basis, PURE_VALUE, Rules};
use flick_core::source::{FileId, Span};

use super::{BUILT, Built, KNOWN};
use crate::simulations::UPLOAD;

/// Names the file for the process that reads it.
const FILE: &str = "FLICK_TEST_FROZEN_STEP";

impl Built {
    /// The checked rewrite of `reported`, as `flick build --freeze` keeps one.
    fn frozen(&self) -> Run {
        let reach = self.reach().expect("the states");
        let offered = self.offer("reported", &self.optimized("reported"), &reach);
        let claims = self
            .check(&offered)
            .expect("the same step")
            .claims()
            .to_vec();
        let result = Certified::read(&offered)
            .expect("evidence")
            .expect("its form");
        Run {
            request: Request {
                plugin: "fusion".into(),
                component: ArtifactHash::from_payload(b"fusion"),
                input: self.input(),
            },
            outcome: Outcome::Program { result, claims },
            report: Report::default(),
        }
    }

    fn input(&self) -> ArtifactHash {
        ArtifactHash::from_payload(&self.program.to_cbor())
    }

    fn replay(&self, run: &Run) -> Result<Vec<Claim>, Outdated> {
        let check = |result: &Certified| self.check(&result.encode().expect("bytes"));
        let accepted = run.replay(&self.program.to_cbor(), check)?;
        Ok(accepted.expect("a program").claims().to_vec())
    }
}

fn claims(run: &mut Run) -> &mut Vec<Claim> {
    match &mut run.outcome {
        Outcome::Program { claims, .. } => claims,
        Outcome::Nothing(why) => panic!("{why}"),
    }
}

#[test]
fn another_process_checks_a_file_again() {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join("machine-step.run");
    let read = |run: &Run| {
        fs::write(&path, run.encode().expect("bytes")).expect("write");
        let me = env::current_exe().expect("this program");
        let args = [
            "--exact",
            "steps::frozen::a_file_of_another_process",
            "--ignored",
            "--nocapture",
        ];
        let done = Command::new(me).args(args).env(FILE, &path).output();
        String::from_utf8(done.expect("the process").stdout).expect("text")
    };
    let mut run = BUILT.frozen();
    let said = read(&run);
    assert!(said.contains("replayed: Steps(18)"), "{said}");
    claims(&mut run)[0].basis = Basis::Steps(17);
    let said = read(&run);
    assert!(
        said.contains("the code or the rules that it relies on changed"),
        "{said}"
    );
}

#[test]
#[ignore = "runs in a process that another test starts"]
fn a_file_of_another_process() {
    let Some(path) = env::var_os(FILE) else {
        return;
    };
    let run = Run::decode(&fs::read(path).expect("the file")).expect("a run");
    match BUILT.replay(&run) {
        Ok(claims) => println!("replayed: {:?}", claims[0].basis),
        Err(why) => println!("not replayed: {why}"),
    }
}

/// The program of `from` with a change of its text, and what a run for the
/// first one says to it.
fn edited(run: &Run, from: &str, to: &str) -> (Built, Outdated) {
    let text = format!("{UPLOAD}{KNOWN}");
    assert!(text.contains(from), "{from}");
    let built = Built::new(&text.replacen(from, to, 1));
    let why = built.replay(run).expect_err("another program");
    (built, why)
}

#[test]
fn a_file_is_for_one_program() {
    let run = BUILT.frozen();
    // only the places of the code: the file is made again, and says the same
    let (moved, why) = edited(&run, "machine Upload {", "// the rules\n\nmachine Upload {");
    assert_eq!(why, Outdated::Input);
    assert_eq!(claims(&mut moved.frozen()), claims(&mut run.clone()));
    // another step over the same states, and other states
    for (from, to) in [
        ("emit Progress data.bytes", "emit Progress 0"),
        ("| Two -> 2", "| Two -> 3"),
        ("when bytes_of size <= 4", "when bytes_of size <= 3"),
    ] {
        let (other, why) = edited(&run, from, to);
        assert_eq!(why, Outdated::Input, "{to}");
        assert_ne!(
            claims(&mut other.frozen()),
            claims(&mut run.clone()),
            "{to}"
        );
        // a file that lies about its program is checked all the same
        let mut forged = run.clone();
        forged.request.input = other.input();
        let why = other.replay(&forged).expect_err("another program");
        assert!(matches!(why, Outdated::Refused(_)), "{to}: {why}");
    }
}

#[test]
fn evidence_counts_for_its_own_profile() {
    let run = BUILT.frozen();
    let Outcome::Program { result, .. } = &run.outcome else {
        panic!("no program");
    };
    // the kernel has no numbers, and no proof of its own profile is there
    let mut pure = result.clone();
    pure.changes[0].evidence = Offered::EveryCase;
    let why = BUILT
        .check(&pure.encode().expect("bytes"))
        .expect_err("no kernel term");
    assert!(why.contains("does not hold"), "{why}");
    // a host that does not take the profile
    let rules = Rules::new(Span::new(FileId::new(0), 0, 0));
    let terms = Terms {
        profiles: &[PURE_VALUE],
        ..Terms::of_build(&rules, "flick")
    };
    let why = BUILT
        .check_for(&result.encode().expect("bytes"), &terms)
        .expect_err("no profile");
    assert!(
        why.contains("about `machine-step`, which this build does not take"),
        "{why}"
    );
}
