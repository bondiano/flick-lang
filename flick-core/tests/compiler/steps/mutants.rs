//! Random changes of right code, offered as candidates. Each one that the checker
//! takes is run in JavaScript beside the function that it stands for, on more
//! values than any evidence names.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{LazyLock, Mutex};
use std::{env, fs, thread};

use flick_core::build::{Backend, Extras, Settings, emit};
use flick_core::codegen::EffectBridge;
use flick_core::ir::region::certified::{Certified, Change, Offered, digest};
use flick_core::logic::rewrite::Reach;
use flick_core::project::Compiled;
use flick_core::source::FileId;
use flick_ir::Expr;

use super::{Built, KNOWN, MACHINE, set};
use crate::simulations::UPLOAD;
use change::{Parts, Random, change};
use subjects::SUBJECTS;

mod change;
mod subjects;

/// What the parameters of a function are, and its evidence.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Steps,
    Cases,
    Numbers,
}

const ALL: [(&str, Kind, &str); 14] = [
    ("reported", Kind::Steps, "states"),
    ("sealed", Kind::Steps, "states"),
    ("published", Kind::Steps, "states"),
    ("after_seal", Kind::Steps, "states"),
    ("shown", Kind::Steps, "states"),
    ("sized", Kind::Steps, "states"),
    ("listed", Kind::Steps, "states"),
    ("wide", Kind::Steps, "states"),
    ("held", Kind::Steps, "states"),
    ("boxed", Kind::Steps, "states"),
    ("turned", Kind::Cases, "lights, bools"),
    ("agreed", Kind::Cases, "lights, bools"),
    ("between", Kind::Numbers, "ints, ints"),
    ("nearer", Kind::Numbers, "ints, ints"),
];

const DRIVER: &str = include_str!("mutants/driver.mjs");

static BUILT: LazyLock<Built> = LazyLock::new(|| Built::new(&format!("{UPLOAD}{KNOWN}{SUBJECTS}")));

/// The candidate `seed` for the body of one of the functions.
fn mutant(seed: usize, parts: &Parts) -> (usize, Expr) {
    let mut random =
        Random(0x9E37_79B9_7F4A_7C15 ^ (seed as u64 + 1).wrapping_mul(0xBF58_476D_1CE4_E5B9));
    random.below(2);
    let at = random.below(ALL.len());
    let mut e = BUILT.body(ALL[at].0).clone();
    for _ in 0..=random.below(3) {
        let mut nodes = 0;
        e.walk_preorder(&mut |_| nodes += 1);
        let mut left = random.below(nodes);
        let mut found = false;
        e.walk_postorder_mut(&mut |e| {
            if !found && left == 0 {
                found = true;
                change(e, &mut random, parts);
            } else {
                left = left.saturating_sub(1);
            }
        });
    }
    (at, e)
}

/// Whether the checker takes `candidate` for the body of the function `at`.
fn accepted(at: usize, candidate: &Expr, reach: &Reach) -> bool {
    let (function, kind, _) = ALL[at];
    let mut program = BUILT.program.clone();
    set(&mut program, function, candidate);
    let evidence = match kind {
        Kind::Steps => Offered::Steps(reach.clone()),
        Kind::Cases => Offered::EveryCase,
        Kind::Numbers => Offered::Linear,
    };
    let change = Change {
        module: MACHINE.0.into(),
        function: function.into(),
        path: vec![0],
        assumes: Vec::new(),
        evidence,
    };
    let result = Certified {
        input: digest(&BUILT.program.to_cbor()),
        program: program.to_cbor(),
        changes: vec![change],
    };
    BUILT.check(&result.encode().expect("bytes")).is_ok()
}

/// The module with `candidate` as JavaScript, all other modules beside it.
fn emitted(change: Option<(usize, &Expr)>, release: bool) -> Vec<(String, String)> {
    let mut compilation = BUILT.compilation.clone();
    if let Some((at, candidate)) = change {
        let mut program = BUILT.program.clone();
        set(&mut program, ALL[at].0, candidate);
        let own = |m: &&mut Compiled| m.name == MACHINE.0;
        let module = compilation.modules.iter_mut().find(own).expect("it");
        let mut modules = program.modules.into_iter();
        module.ir = modules.find(|ir| ir.name == MACHINE.0).expect("it").into();
    }
    let source_path = |_: FileId| String::from("source.fl");
    let settings = Settings {
        package: None,
        entries: &[],
        typescript: false,
        release,
        extras: Extras::default(),
        source_path: &source_path,
        source_dir: &|_| None,
        out_dir: Path::new("/out"),
        root: None,
        backend: Backend::Rt,
        effect_bridge: EffectBridge::default(),
        runners: &[],
        environment: None,
    };
    let (files, found) = emit(&compilation, &BUILT.sources, &settings);
    let errors: Vec<_> = found.iter().map(|d| &d.message).collect();
    assert!(change.is_some() || errors.is_empty(), "{errors:?}");
    files.into_iter().map(|f| (f.path, f.contents)).collect()
}

/// What `node` says of the candidates of `dir`, a hanging one among them too.
fn run(dir: &Path, count: usize) -> Vec<String> {
    let (mut said, mut from) = (Vec::new(), 0);
    while from < count {
        let to = count.to_string();
        let mut node = Command::new("timeout");
        node.args(["20", "node"])
            .arg(dir.join("driver.mjs"))
            .arg(dir);
        let out = node
            .args([from.to_string(), to])
            .stdin(Stdio::null())
            .output();
        let text = String::from_utf8(out.expect("node").stdout).expect("text");
        said.extend(
            text.lines()
                .filter(|l| l.starts_with("bad"))
                .map(String::from),
        );
        if text.contains("\nstates ") {
            assert!(text.contains("\nstates 18\n"), "{text}");
            return said;
        }
        let last = text
            .lines()
            .filter_map(|l| l.strip_prefix("run ")?.parse().ok())
            .next_back();
        let last: usize = last.unwrap_or_else(|| panic!("the driver does not start: {text}"));
        said.push(format!("bad {last} does not end"));
        from = last + 1;
    }
    said
}

#[test]
#[ignore = "needs Node"]
fn a_mutant_that_the_checker_takes_runs_as_the_function() {
    let setting =
        |name: &str, other: usize| env::var(name).map_or(other, |n| n.parse().expect("a number"));
    let (first, count) = (
        setting("FLICK_MUTANTS_FROM", 0),
        setting("FLICK_MUTANTS", 400),
    );
    let parts = Parts::new();
    let reach = BUILT.reach().expect("the states");
    let (next, taken) = (AtomicUsize::new(first), Mutex::new(Vec::new()));
    let threads = thread::available_parallelism().map_or(4, |n| n.get().div_ceil(2));
    thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                loop {
                    let seed = next.fetch_add(1, Ordering::Relaxed);
                    if seed >= first + count {
                        break;
                    }
                    let (at, candidate) = mutant(seed, &parts);
                    if candidate != *BUILT.body(ALL[at].0) && accepted(at, &candidate, &reach) {
                        taken.lock().expect("a list").push((seed, at, candidate));
                    }
                }
            });
        }
    });
    let mut taken = taken.into_inner().expect("a list");
    taken.sort_by_key(|(seed, ..)| *seed);
    let mut report = String::new();
    for release in [false, true] {
        let name = format!("mutants-{release}");
        let dir: PathBuf = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
        let _ = fs::remove_dir_all(&dir);
        let write = |path: &str, text: &str| {
            let path = dir.join(path);
            fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
            fs::write(path, text).expect("a file");
        };
        for (path, text) in emitted(None, release) {
            write(&path, &text);
        }
        write("driver.mjs", DRIVER);
        write("package.json", r#"{"type":"module"}"#);
        let next = AtomicUsize::new(0);
        thread::scope(|scope| {
            for _ in 0..threads {
                scope.spawn(|| {
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some((_, at, candidate)) = taken.get(i) else {
                            break;
                        };
                        let files = emitted(Some((*at, candidate)), release);
                        let own = (files.iter()).find(|(path, _)| path.ends_with("App/Upload.js"));
                        let text = own.map_or("the backend refuses it;;(", |(_, text)| text);
                        write(&format!("App/Upload_{i}.js"), text);
                    }
                });
            }
        });
        let list: Vec<_> = taken
            .iter()
            .map(|(_, at, _)| format!("[\"{}\",\"{}\"]", ALL[*at].0, ALL[*at].2))
            .collect();
        write("list.json", &format!("[{}]", list.join(",")));
        for line in run(&dir, taken.len()) {
            let i: usize = line
                .split(' ')
                .nth(1)
                .expect("a number")
                .parse()
                .expect("a number");
            let (seed, at, _) = &taken[i];
            let _ = writeln!(
                report,
                "release {release}, seed {seed}, `{}`: {line}",
                ALL[*at].0
            );
        }
    }
    eprintln!("{} of {count} candidates are taken", taken.len());
    assert!(report.is_empty(), "{report}");
}
